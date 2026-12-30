# Arithmetic by fixed point induction

[FixRespect.standard_arithmetic](../Hstar/Oracle/FixRespectGround.lean)
uses one unary predicate, thirteen Horn clauses and eight equations.
A proof in `Power.Source` with no undischarged assumptions gives a
ground proof of the same target as in [loop arithmetic](loop-arithmetic.md).
The formula may have free variables. A ground proof implies truth at
every assignment. This gives the source proof system as a lower bound
on derivability and truth in the full model as an upper bound.

## One general rule

A function respects a family of pairs when it has equal outputs on
each pair. Let `p` be a ranked predicate on environments, `u,v,b`
be programs, and `Y` be the least fixed point combinator. Write
`A[b]` for substitution along `b`, `⊢` for entailment, `∘` for
composition and `eq(f,g)` for equality of outputs at the current
environment. [FixRespect.Rule](../Hstar/Oracle/FixRespect.lean) is
the following one-premise rule for every such choice.

```text
A(t)  =  ∀ x, p(x) → t (u x) = t (v x)

                  A ⊢ A[b]
        ————————————————————————————
        p ⊢ eq((Y b) ∘ u, (Y b) ∘ v)
```

[FixRespect.valid](../Hstar/Oracle/FixRespectModel.lean) proves the
rule in the completion. The bottom function respects every pair.
Preservation under `b` therefore suffices for every finite iterate.
For each selected pair separately, continuity of application in
the function gives equality at the least fixed point. The predicate
`p` and programs `u,v` are independent of the approximant `t`.
The proof needs no continuity or positivity of `p`.

## Why this gives callback comparison

The family consists of all callbacks agreeing on all states of
the invariant. Let `e` be an old environment satisfying the context,
`q(x,e)` the invariant on states `x`, `z` the seed and `s` the step.
For callbacks `f,g`, at the environment `((f,g),e)` require the
context and

```text
∀ x, q(x,e) → f x = g x.
```

Select the two callbacks `f,g` by projection. They agree at `z` by
the seed premise. The shifted callbacks `f ∘ s,g ∘ s` belong to the
same family by preservation of `q`. If `t` respects the family, the
two recursive outputs on the shifted callbacks agree. Combining those
outputs with the seed outputs preserves equality for any binary
combiner. Fixed point induction gives equality of the whole streams.

[FixRespect.compare](../Hstar/Oracle/FixRespectCompare.lean) proves
the argument from sequent logic and two equations about the shift
and recursive body. [FixRespect.invariant](../Hstar/Oracle/FixRespectStream.lean)
uses open combinatory conversion to derive `Loop.Invariant` for
arbitrary contexts, invariants, seeds, steps and callbacks. It needs
no data equations. [FixRespect.source](../Hstar/Oracle/FixRespectSource.lean)
adds the usual decoder, orbit and comprehension assumptions.

## Why one rank suffices

The source translation uses equational induction before passing to
arbitrary formulas by comprehension. For an equation `q`, its
successor instance `q′` and the data guard `D`, the usual step is
`∀ x, D(x) → (q(x) → q′(x))`. [FixRespect.compact](../Hstar/Oracle/FixRespectTwo.lean)
writes this as rejection of a single counterexample to the step.
The conjunction of `D` and `q` has rank zero. Adding the negation of
`q′` gives rank one. Rejecting a witness gives rank two.

Adding the seed obligation keeps the context at rank two. The
invariant conjoins two equations. Agreement of the callbacks on
that invariant is again the rejection of a counterexample and
has rank two. Their family guard therefore has rank two.
[FixRespect.compileTwo](../Hstar/Oracle/FixRespectTwo.lean) checks
this specialization. The argument makes no minimality claim for two.

[FixRespect.clause_iff](../Hstar/Oracle/FixRespectClause.lean)
identifies one literal Horn clause with the rule at any chosen guard
rank. At rank two the test `A` has rank three. Its one conjunction
uses the fixed program `Merge.merge 2 1`. The four variables supply
the body of `p` and the programs `u,v,b`. The clause has one proof
premise, no equality tests, and no observer, reader, seed or step.
The programs in the clause include the rank labels, the conjunction
and the least fixed point combinator.

[FixRespect.shared and profile](../Hstar/Oracle/FixRespectList.lean)
check that the first twelve direct clauses remain unchanged and count
the variables and equality tests. Each of the thirteen uses at
most six variables and two equality tests. The other clauses still
use the data observer, rank reader and membership program. These counts
measure clause structure and leave program size and proof search open.

## A formulation without ranks

[FixRespect.Plain](../Hstar/Oracle/FixRespectFlat.lean) uses four program
variables and a single premise. It replaces the label and the fixed
conjunction program by the [flat encoding](../Hstar/Oracle/FlatShape.lean)
of rejection, pairing and equality. The theorem `plain_rule` recovers
`Rule` on the sequents after erasing their formula shapes.

[FixRespect.plain_valid](../Hstar/Oracle/FixRespectFlatModel.lean) proves
the one premise suffices even for arbitrary programs. In the flat model
the premise requires the program representing `A` to decode everywhere.
Its rejection body therefore decodes at every pair, including `(x,x)`.
The first field of the body there decodes the guard at `x`, proving
the guard well formed. The same argument for least fixed points then
applies. The ground theorem above uses the ranked clauses.

## Scope and checks

The general ground theorem `FixRespect.arithmetic` uses a valid
data orbit, a decoder for the chosen extra equations and a program
action representing all subsets of the orbit. The Scott instance
discharges these assumptions with no extra equations. Its eight
equations consist of two computation schemes and six closed equations.
The [lower bound](../Hstar/Oracle/FixRespectLower.lean) constructs
proofs from source derivations. For [soundness](../Hstar/Oracle/FixRespectSemantic.lean),
identification by denotation makes every accepted rank a Church numeral.
This step interprets proofs in the completion. Ground conversion
remains generated by the finite equation list. Lean reports propositional
extensionality, classical choice and quotient soundness as dependencies
of the ground arithmetic theorem.

The namespace is `Hstar.Observation.Completion.Reflection.FixRespect`.

```sh
lake build Hstar.Oracle.FixRespectGround Hstar.Oracle.FixRespectSource
lake env leanchecker Hstar.Oracle.FixRespectModel Hstar.Oracle.FixRespectStream
lake env leanchecker Hstar.Oracle.FixRespectTwo Hstar.Oracle.FixRespectGround
```
