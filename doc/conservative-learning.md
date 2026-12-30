# Conservative learning in annihilator arithmetic

A shortcut can shorten proofs without changing the set of theorems.
[Signed.iff_local](../Hstar/Oracle/WorkConservation.lean) characterizes
this property for the signed program calculus. It allows adding other
rules before using the shortcut, even rules that were unknown when
the shortcut was proved.

## Exact criterion

Check a rule by temporarily adding its own premises as facts.
For every substitution of finite terms, prove the output. Then repeat
for each available contrapositive. For example, if the rule is
`a, b → c`, one of the other tests is `a, ¬c → ¬b`. Here `¬` denotes
an explicit opposite fact. Failure to derive a fact never supplies its
opposite. Discharge all occurrences of the same premise at once.

Write `s` for the old rules and `w` for the new ones. The following
conditions are equivalent.

1. The tests above succeed using only `s` and the temporary facts.
2. For every extension `t` containing `s`, the consequences of `t`
   and `t ++ w` coincide. The operation `++` appends lists of rules.

For necessity, choose the extension containing just the temporary
facts in addition to the base. For sufficiency, replace temporary
facts by their proofs and induct over the whole deduction. This
allows arbitrary interleaving of new steps with old ones, including
equational merges. The proof also gives composition of successive
optimizations. It gives no bound on the size of the expanded proof.

The result uses exactly [Work.Proves](../Hstar/Oracle/WorkExtension.lean).
Equality has no signed opposite there. Any preprocessing that creates
additional directions, for example replacing an endpoint equality by an
inequality, must be accounted for before applying the criterion.

## Why the reverse tests matter

[Contraction.failure](../Hstar/Oracle/WorkContraction.lean) gives a
counterexample over either version of the arithmetic core. Write
`P` for strictness of a program, `Q` for validity of its strictness
equation, and `R` for non-uniqueness of the fixed point of its mask.
Strictness means sending the least program to itself. The mask adds
the pointwise divergence test by join.

```
P    → Q
P, Q → R
```

Adding `P → R` saves one forward step. Its contrapositive obtains
`¬P` directly from `¬R`. The two old rules need one of `P,Q` to start
reasoning backwards from `¬R`. For the greatest program, the evidence
`¬R` is true. Lean proves all the rules sound and proves the original
system with this evidence cannot derive `¬P`. The example concerns
this particular extension, which omits other strictness bridges.

## Using the internal logic

A single classical implication can supply all the directions.
[Reading.infer](../Hstar/Oracle/WorkInternalRule.lean) uses conjunction
of the inputs and reasons by contradiction for each missing input.
A premise may be needed in several places. The classical proof can
use it repeatedly. Each sign must have a faithful interface to the
internal logic. In particular, the logical negation of a formula and
failure of its universal validity have different meanings.

For equality, order, strictness and closure,
[Native.bridges](../Hstar/Oracle/WorkNativeReading.lean) gives one
sufficient interface. Write `K x` for the constant program returning
`x`, `⊔` for join, `BOT` for the least program and `V` for closure.
Write `eq` for pointwise equality and `neg` for logical negation.
Each line below contributes two directions.

```
x ≤ y        ↔ proof of eq (K (x ⊔ y)) (K y)
x ≰ y        ↔ proof of neg (eq (K (x ⊔ y)) (K y))
strict x     ↔ x BOT ≤ BOT
closure x    ↔ V x ≤ x
```

The last two pairs use their automatic contrapositives. Equality
already has a two-way interface in the core. The first two rows put
the join **inside** the constant so that substitution works without
an extra equation for join. Both directions of each bridge have model
proofs. Here they are part of the assumed base for learning.

[Native.compile](../Hstar/Oracle/WorkNativeAdmission.lean) applies to
all instances of a family on this fragment. It requires actual internal
derivations of the implications. Semantic truth in the completion, or
a proof of comparable consistency strength in another theory, does
not by itself give these derivations.

Theorem names are relative to
`Hstar.Observation.Completion.Reflection.Work.Signed`, except for
`Signed.iff_local` which includes the last namespace component.

```sh
lake build Hstar.Oracle.WorkContraction Hstar.Oracle.WorkNativeAdmission
lake env leanchecker Hstar.Oracle.WorkConservation Hstar.Oracle.WorkInternalRule
```
