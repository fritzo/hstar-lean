# Which forward shortcuts already have proofs?

Ordinary substitution, the split classical rules, equality exchange and
the two guarded equality rules are admissible in annihilator arithmetic.
They recover proofs even if their premises were produced by some other
extension. This applies to both versions of the [two-variable list](two-variables.md).

## The guarantee

[Work.Admits](../Hstar/Oracle/WorkAdmit.lean) quantifies over every
extension containing the core. Given deductions of a shortcut's inputs,
it supplies a deduction of its output in the same extension.
[WorkAvailable](../Hstar/Oracle/WorkAvailable.lean) constructs a predicate on
the quotient by the original conversion laws. It includes every current
proof, even one created after an extra program merge. That predicate
is closed under the original logical rules.

The stronger property implies model validity. Add each true input as
a temporary ground fact and invoke the shortcut. The extended system is
sound, so its conclusion is true. This argument uses no assumption of
completeness. Admissibility here concerns forward steps. Automatically
generated contrapositives have the separate [soundness guarantee](signed-extension.md). See also the
[exact criterion for signed shortcuts](conservative-learning.md).

## Equality on data

The [orbit rules](../Hstar/Oracle/WorkOrbit.lean) reuse the generated
data guard `D` and the callback program `R` from the [stream construction](loop-streams.md).
The current instance uses the Scott representation. Write `⊢` for the
sequent, `Bad` for its negative partner and `eq,ord` for pointwise
equality and order as in [the working logic](working-logic.md).

```text
orbitEquality   D ⊢ eq(f,g)     ↔ R f = R g
orbitOrder      D ⊢ ord(f,g)    ↔ R f ≤ R g
orbitNegative   Bad(D,ord(f,g)) ↔ R f ≰ R g
```

`orbit_admissible` recovers the equality exchange using comparison of
callbacks, substitution and the arithmetic core. This needs no new data
axiom. The other two rows use the semantic restriction property of
`R`. They do not assume that `R` preserves joins. Each side of an
inequality represents the same function on all data as its original.
Comparison on those data reflects order of the two results.

## Checks

The relevant theorem names are relative to
`Hstar.Observation.Completion.Reflection.Work`. See also
`direct_admissible`, `classical_admissible`, `equality_admissible`
and `Admits.certified`.

```sh
lake build Hstar.Oracle.WorkOrbit
lake env leanchecker Hstar.Oracle.WorkAvailable Hstar.Oracle.WorkAdmit Hstar.Oracle.WorkOrbit
```
