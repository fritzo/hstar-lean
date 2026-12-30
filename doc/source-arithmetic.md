# Full second-order arithmetic as a source

Every natural deduction proof from the axioms of full second-order
arithmetic (`Z_2`) below gives a finite [Hilbert proof](../Hstar/Oracle/PowerArithmetic.lean).
[Proof.compile](../Hstar/Oracle/SourceTranslation.lean) constructs it.
[LocalData.source_hierarchy](../Hstar/Oracle/SourceTarget.lean) then gives
the [guarded unary theory](guarded-arithmetic.md) a theorem for the
translated formula. Conversely, any proof of that target implies truth
of the formula under every assignment of its free variables.

The [two-variable presentations](two-variables.md) use the same source.
They carry the translation through to rules on one unary relation
and admit [feedback to program equality](mixed-equality.md).

## Which system?

The [syntax](../Hstar/Oracle/SourceSyntax.lean) and
[nonlogical axioms](../Hstar/Oracle/SourceArithmetic.lean) follow
Stephen G. Simpson, *Subsystems of Second Order Arithmetic*, second edition,
[Definition I.2.1, pages 2–3](https://assets.cambridge.org/97805218/84396/excerpt/9780521884396_excerpt.pdf#page=2)
and [Definition I.2.4, pages 4–5](https://assets.cambridge.org/97805218/84396/excerpt/9780521884396_excerpt.pdf#page=4).
Simpson specifies classical logic with equality and leaves the proof rules
open. We use natural deduction with double negation elimination.
`Proof.excludedMiddle` derives excluded middle. Equality compares numbers.
A set term can only be a variable.

A context `Γ` lists the sorts of the free variables. `Proof l p` derives
formula `p` from a list `l` of assumptions. For universal introduction and
existential elimination a fresh slot is added before all old slots, shifting
every assumption. The [Hilbert construction](../Hstar/Oracle/SourceLogic.lean)
discharges the assumptions by implications and generalizes through them.

`Proof.ax` admits the universal closure of each axiom body in any context.
The eight basic axioms use number variables. Induction uses a single set
variable and conjoins the base and step. For comprehension the defining
formula may quantify over sets and use arbitrary number and set parameters.
The set being defined gets a new slot unavailable to that formula.
`Formula.encode_substitute` checks simultaneous substitution across binders.

## How the signatures agree

The [order proof](../Hstar/Oracle/SourceOrder.lean) derives both order
axioms in the Hilbert calculus. Write `S` for successor. One translates
to `S 0`, and the addition equations prove `n + 1 = S n`. For numbers
`m` and `n`, encode `m < n` by the existence of a number `k` with
`S (m + k) = n`. No successor equals zero. For `m < S n`, injectivity
gives `m + k = n`. Comprehension forms the set of numbers that are zero
or have a predecessor. Membership induction puts every number in it.
A zero gap now gives equality, and a successor gap gives `m < n`.
In the reverse direction use zero or increment the old gap.

[Formula.meaning](../Hstar/Oracle/SourceEncoding.lean) independently
checks the translation on the natural numbers with **all** subsets.
`LocalData.correct_open` closes a proved target one parameter at a time.
These results give a one-way proof translation and intended-model
soundness. They leave open whether a proof of a translated target always
yields a source proof.

## Check a proof

This proof specializes the order recurrence twice at the same variable.

```lean
import Hstar.Oracle.SourceTarget

open Hstar.Power Hstar.Power.Base Hstar.Power.Source
open Hstar.Observation.Completion.Reflection.LocalData

def belowNext : Formula [] :=
  .all num (.lt (.var .here) (.add (.var .here) .one))

def belowNextProof : Proof [] belowNext := by
  let x : Object [num] num := .var .here
  have step := Proof.ax (Γ := [num]) .ltNext
  have h := Proof.allE x (.allE x step)
  exact .allI (.impE (.iffR h) (.orR (.refl x)))

example (label : Hstar.Term) :
    Theorem (hierarchy label) (target (hierarchy label) belowNext.encode) :=
  (source_hierarchy label belowNext).1 belowNextProof

#print axioms Proof.compile
#print axioms Formula.meaning
#print axioms source_hierarchy
```

Save the block as `Example.lean`. Run `lake build Hstar.Oracle.SourceTarget`
and `lake env lean Example.lean`.
