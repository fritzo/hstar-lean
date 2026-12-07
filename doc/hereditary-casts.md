# Hereditary A closure and typed readback

For every finite simple arrow code over bound type atoms and optional `any`
payload slots, the raw A-cast `A (generator code)` is a join-preserving
closure whose fixed points are characterized by finite typed observation
covers.

## One-atom simple arrow codes

For `t : Hereditary.TypeCode` (simple arrows over one atom `α`), positive
and negative actions are:

```text
(positive α, negative α) = (r, s)
positive (a → b) = negative a → positive b
negative (a → b) = positive a → negative b
```

- **Soundness (`Hstar/Hereditary/Casts.lean`):** `Hereditary.raw t = A (Hereditary.generator t)`
  is extensive (`raw_extensive`) and fixes every finite simply typed
  lambda-join term (`raw_fixes_typed`).
- **Church numerals (`Hstar/Church/NumeralCast.lean`, `Hstar/Church/TreeRepair.lean`):**
  At `(α → α) → α → α`, `ChurchNumeral.raw` fixes finite and infinite Church
  values, rejects ill-typed inputs, and `ChurchNumeral.raw_fixed_iff_treeCover`
  classifies its fixed points as behaviors observationally covered by finite
  partial Church trees (including joins inside successors; top-level joins of
  join-free trees alone do not suffice, `Church/NumeralJoins.lean`).
- **Raw closure (`Hstar/Hereditary/Closure.lean`):** `Hereditary.closure_raw`
  proves `IsClosure (raw t)` for every one-atom code, using exact ranked
  probe pairs (`Probes`, `ProbeStacks`, `ProbeFrames`, `Forwarding`,
  `TypedSpines`, `HeadComparison`).
- **Typed eta-long readback (`Hstar/Archive/HereditaryRepair.lean`):**
  `Hereditary.raw_finite_eq_repair` equates `raw t` on any finite Böhm tree
  with a finite typed eta-long repair, and `Hereditary.raw_fixed_iff_typedCover`
  classifies all fixed points by finite typed observation covers.

## Prenex binding and payload codes

- **Prenex casts (`Hstar/Hereditary/Prenex*.lean`):** Binding any finite
  number of independent atoms via nested `A` binders yields a join-preserving
  closure (`prenexRaw_isClosure`, `prenexRaw_preservesJoin`) with exact
  finite typed readback and fixed-point coverage
  (`prenexRaw_fixed_iff_typedCover`).
- **Payload atom `any` (`Hstar/Hereditary/Codes.lean`, `CodeClosure.lean`,
  `CodeGenericApplication.lean`):** Adding `any` (with the identity pair)
  unifies prenex and polynomial casts. `Hereditary.codeRaw_isClosure_all`
  and `codeRaw_preservesJoin_all` prove closure and join preservation for
  all such codes; fixed-point application holds at `a → b` with unrestricted
  occurrences of `any`.
- **Combinator form, erasure, and rejection (`Hstar/Hereditary/CodeCasts.lean`,
  `CodeErasure.lean`, `CodeRejection.lean`):** `CAST c = A (codeGen c)`
  identifies DIV, SEMI, BOOOL, BOOX, MAAYBE, SUUM, and PROOD as code casts,
  commutes with `A` and natural erasure handlers, and yields envelope
  rejection via lower adjoints. Reverse naturality fails in general
  (`Counterexamples/CodeNaturality.lean`).
