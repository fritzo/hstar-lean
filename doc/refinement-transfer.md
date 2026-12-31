# From types to deductions and back

Three type constructors suffice to restate every first-order query
over the program algebra **with proofs in both directions**. The
theorems concern the existing signed Horn deduction system. They hold
in every extension containing either variant of the annihilator core
and the two [wiring laws](../Hstar/Oracle/ProgramInterpretation.lean).

## A compositional language

Start with the [apartness type](apart-types.md) `D` and ordinary function
space `A → B`. Add inverse image along a finite program `f`. Membership
in `pull f A` means that `f x` belongs to `A`. A type is still a finite
expression outside the model. The compiler checks membership with the
existing unary proof judgment. It introduces no type relation.

Use `I` for identity and `[x,y]` for the Church pair, a program sending
`p` to `p x y`. The atom on `[x,y]` means `x ≠ y`. The three constructors
give the following operations.

* Complement of `A` checks whether the function sending `y` to `[x,y]`
  belongs to `A → D`.
* Intersection of `A` and `B` excludes the possibility that the
  function sending `y,z` to `[[y,z],[x,x]]` belongs to `A → B → D`.
* Equality of two outputs is the complement of apartness of their pair.
  Comparing the identity with itself gives the universal type.
* Universal quantification checks whether the function sending `y`
  to `[y,x]` maps the universal type into the body. Replacing that
  domain gives bounded quantification.

The application of the binder to a program `t`, an environment `x`
and an argument `y` yields `t [y,x]`. This equation and both pair
projections are derived in `ProgramBeta`. The core already proves a
change-of-environment equation. In an arbitrary interpretation, take
an environment projecting to the required two arguments and apply the
equation there. The proof does not assume that every argument has a
closed name.

## Scope of the equivalence

The two translations give a proof criterion, independent of
completeness in the intended model. To prove a judgment it suffices
to establish it in every algebra retaining the current deductions.
A countermodel constructed from proof syntax would otherwise witness
failure. The resulting formal proofs are existence theorems in Lean.
The translations of statements are executable finite constructions.

`Ty.transfer` tests a closed sentence by checking an arbitrary
inhabitant at its translated type. This type ignores that inhabitant.
The proof lies in the deduction of the judgment. There is no claim
that a Lean proof object has been recovered from the inhabitant.
`Ty.same` and `Ty.shortcuts` allow replacing even a foundational
assumption, preserving all claims and conservative shortcut bundles.

As a check, `Indexed.Selection.typed_zfc` restates the earlier
[existence assertion](program-foundations.md) and conclusions of
Zermelo–Fraenkel set theory with Choice as type judgments. The
existence assertion is still needed. The argument makes no claim
that the expanded type encoding is cheap in a finite equivalence graph.

## Review

Names are relative to `Hstar.Observation.Completion.Reflection.FirstOrder`.
Start with `Interprets.beta`, `by_models`, `Ty.judge_iff`, `Ty.ofForm_iff`,
`Ty.transfer`, `Ty.same`, `Indexed.Selection.typed_sound` and
`Indexed.Selection.typed_conservative`.

```sh
lake build Hstar.Oracle.RefinementStrength
lake env leanchecker Hstar.Oracle.ProgramBeta Hstar.Oracle.Refinement Hstar.Oracle.RefinementLogic Hstar.Oracle.RefinementTransfer Hstar.Oracle.RefinementStrength
```
