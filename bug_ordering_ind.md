# ThmSetData records a theorem-set delta before validating it

Upstream bug in `src/1/ThmSetData.sml`, present on `develop` and
independent of HolRefute.  Written up here so it can be fixed in its own
branch; the HolRefute branch carries no fix for it.

## Summary

`ThmSetData.export_with_ancestry`'s stored-attribute path records the
`ADD` delta into the current theory segment *before* applying it to the
global value.  When the set type's `apply_to_global` rejects the theorem,
the exception escapes with the delta already recorded.  The bad delta is
then written into the `.dat`/theory file, and every descendant theory
re-applies it on load — where it raises again, and where the user has no
way to remove it.  One malformed `Theorem`/`store_thm` attribute in one
theory makes every theory below it unloadable.

## Location

`src/1/ThmSetData.sml`, `export_with_ancestry`, `store_attrfun`:

```sml
fun store_attrfun {thy,name,attrname,args} =
    if null args then
      let val d = rADD(lift name)
      in
        #record_delta fullresult d;
        #update_global_value fullresult (raw_apply_global d)
      end
    else raise ERR "store_attrfun" ...
```

The same order appears in the exporters built on top of it, e.g.
`export_simple_dictionary`:

```sml
export = (fn s => (temp_export s; #record_delta res (mk_add s)))
```

Those are less dangerous: they publish before recording, so a failure in
`apply_delta` leaves nothing recorded.  Only the `store_attrfun` order is
the wrong way round.

## Which set types are affected

Any set type whose `apply_to_global` can raise.  On `develop` this
includes `rule_induction` (`src/IndDef/IndDefLib.sml`), whose
`ind_thm_to_consts` uses `dest_imp`/`dest_thy_const` without a handler:
a theorem that is not of the shape `!vs. premises ==> clauses`, or a
clause whose hypothesis is not headed by a constant, raises `HOL_ERR`.

## Reproduction

In a scratch theory:

```sml
(* the clause hypothesis P x is headed by a variable, so rule_induction's
   key extraction rejects it *)
val bad = ASSUME “!P : num -> bool. T ==> (!x. P x ==> T)”
val _ = save_thm ("bad", bad)
val _ = ThmAttribute.store_at_attribute
          {name = "bad", attrname = "rule_induction", args = [], thm = bad}
(* raises HOL_ERR, as it should *)

val _ = length (IndDefLib.thy_rule_inductions (current_theory ()))
(* is 1, not 0: the rejected theorem was recorded anyway *)
```

Equivalently, and closer to how a user hits it, in a theory script:

```sml
Theorem bad[rule_induction]:
  !P : num -> bool. T ==> (!x. P x ==> T)
Proof cheat QED
```

The script fails, but if the segment is exported anyway (or the same
mistake is made in a script whose earlier failure is ignored), the
recorded delta ships in the theory, and every descendant load raises
inside `apply_delta`.

## Fix

Apply first, record only on success:

```sml
let val d = rADD(lift name)
in
  #update_global_value fullresult (raw_apply_global d);
  #record_delta fullresult d
end
```

`Sref.update`/`Context.Data.modify` leave the global value untouched when
the callback raises, so nothing is half-applied on the failure path
either.  This matches what `new_exporter`'s `export` and the
`export_simple_dictionary`-style exporters already do.

Optional hardening, worth considering separately: publication and
recording are still two steps, so an asynchronous `Interrupt` landing
between them leaves the live value and the theory delta out of step (a
session-only theorem-set entry, or a recorded delta that is not live).
Closing that window needs an interrupt-masked critical section around
both, which means a new portable primitive (`Portable.uninterruptible`)
since `ThmSetData`/`AncestryData` are also compiled by Moscow ML.  It is
independent of the ordering fix and has no test today; the ordering fix
is the part that fixes reachable breakage.

## Suggested test

`src/IndDef/selftest.sml` already has the surrounding fixtures.  Add,
next to the existing `[coinduction]`/`[rule_induction]` diagnostic tests:

```sml
val _ = tprint "Malformed stored [coinduction] attribute is not persisted"
val _ = if keyed_set_error
    {origin = "apply_delta", settype = "coinduction",
     expected = ["conclusion headed by a constant"]}
    (fn () => ThmAttribute.store_at_attribute
       {name = malformed_coinduction_name, attrname = "coinduction",
        args = [], thm = malformed_coinduction})
    andalso coinduction_count () = coinductions_before_failure then OK ()
  else die "malformed stored coinduction attribute changed persistent data"
```

`coinduction_count ()` reads the recorded deltas
(`KeyedThmSet.thy_thms` = `ThmSetData.added_thms o get_deltas`), so it
fails before the fix and passes after it.  The same test can be written
against `rule_induction` on stock `develop`.
