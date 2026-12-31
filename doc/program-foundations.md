# Set theory and induction from callable sets

A [callable set](callable-sets.md) is a program that also serves as
the name of a set. A single closed assertion about such programs
supports proofs from Zermelo–Fraenkel set theory with Choice (ZFC).
Adding a condition on stages of recursion lets us eliminate 34
specific shortcuts for ordinary program reasoning. Requiring selection
and mixing to respect levels gives nested universes of sets.
Eight levels have an intended model checked in Lean.

## Read the candidate theory

Use juxtaposition for application and `BOT` for the least program.
A witness provides a data recognizer and a membership program `m`
which is itself a datum. If `x`, `y` and `p` are data, then

* `m x y = BOT` means that `y` belongs to the set `x`.
* `p x y = BOT` means the table `p` relates `x` to `y`.

The stock of tables supports constant singleton rows, pointwise
joint denial and comparison for a common output. Membership is
extensional and there is an inductive set. Two more operations
carry much of the strength.

* **Selection** chooses a membership-minimal output from every
  nonempty row. The choice itself has a table, and the image of
  any set of inputs is a set.
* **Mixing** forms the set of all subsets of the union of a family.

[Selection and mixing](selection.md) recover Foundation, Choice,
Pairing, Union, Power Set, Separation and Replacement. The last two
include every formula instance with set parameters. Many tables can
have identical entries on the data. Their names can still be told
apart by application outside the data.

## Choose the strength

The [shared background](../Hstar/Oracle/CompactSelection.lean) for
recursion and stronger theories combines the annihilator calculus,
signed bridges and elementary algebra. It includes fixed-point
unfolding, extensionality and explicit laws for the detector of
nonzero programs.
[Counting the actual rule lists](../scripts/level_counts.lean) gives
21 entries in the annihilator bundle including its equational base,
46 in the full common background and **47** with the new assertion.
This holds for both core variants. A rule family counts once.
[The deduction judgment](../Hstar/Oracle/WorkExtension.lean) handles
equality congruence and signed inference separately. The 34 shortcuts
are optional additions. These counts concern the formal calculus.

The displayed costs count just the extra closed existence assertion,
spelled using applications of the substitution, constant and join
combinators. They exclude the common background.

| Extra assertion | Distinct applications | Model check |
| --- | ---: | --- |
| Callable ZFC without stages | 437 | Checked |
| ZFC with recursion stages | 509 | Checked |
| With one universe | 612 | Checked |
| With three nested universes | 624 | Checked |
| With eight nested universes | 714 | Checked |
| Every set belongs to a universe | 620 | Conditional |

The last four rows use the same two operations at all levels.
A level is transitive and contains a shared inductive set. A mixture
stays at its input level. A selected image of a small input stays
small provided every output does. [The universe proof](set-universes.md)
checks that these conditions suffice and explains the exact closure
sentence. The last row marks levels by a table in place of a set.
Its proof transfer covers every finite depth. Intended soundness
requires a separate assumption of cofinal universes.

## Two deductions worth examining

[Membership stages](stage-induction.md) give a concrete way back to
program equations. Let `Y` compute a least fixed point and `DIV` send
`BOT` to itself and every other program to the greatest program.
For a recursion `f`, computing the fixed point of `DIV` composed with
`f` gives the same result as applying `DIV` to `Y f`. The set proof
collects the stages at which an observation changes and uses
Foundation to expose a first failure. It needs an explicit link
between recursion and membership.

[Restricting the tables](../Hstar/Oracle/LevelRestriction.lean)
to a smaller universe recovers the same selection and mixing
laws. Its [named predicates](../Hstar/Oracle/LevelPower.lean)
correspond exactly to its subsets in the next level. One extra level
then lets us [reflect a given deduction](../Hstar/Oracle/AppliedReflection.lean)
by asserting that some smaller universe satisfies the conclusion.
This works one proof at a time.

## Distinguish the guarantees

1. **Proof transfer.** The [source calculus](../Hstar/Oracle/ZFCSource.lean)
   has its own derivations. Each gives a finite Horn deduction of the
   translated assertion. The translation includes existence of a model
   and truth in every qualifying model. It uses classical completeness,
   with no bound on the intermediate programs.
2. **Intended soundness.** The checked instances have witnesses in the
   completion of the program algebra. This includes programs built by
   infinite joins. It does not furnish finite terms for every witness.
3. **Eliminating native rules.** [Membership stages](stage-induction.md)
   connect set induction to observation of least fixed points. The
   [conservativity proofs](conservative-stages.md) cover 34 signed
   rules, even when further rules are added. A separate Lean proof
   of validity only in the completion still needs a bridge of its own.
4. **Discovery cost.** These are counts of distinct literal application
   subterms. Equations can identify subterms, and a proof can require
   many others. Only saturation in the target engine can test discovery
   at a fixed budget.

## Review in Lean

The main declarations live in
`Hstar.Observation.Completion.Reflection.FirstOrder.Applying`.
Start with `Recursion.zfc`, `Recursion.conservative`, `Scales.transfer`,
`Scales.eight`, `Scales.reflect_proof`, `Scales.power` and
`Cofinal.sound`. The scale argument counts edges, so seven means eight
levels. The Boolean parameter selects a presentation of the logical core.

```sh
lake build Hstar.Oracle.AppliedReflection Hstar.Oracle.AppliedPower Hstar.Oracle.AppliedCover
lake env lean scripts/level_counts.lean
lake env lean scripts/row_spelling.lean
lake test
```
