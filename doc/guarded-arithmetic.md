# Arithmetic on generated inputs

One local decoding judgment suffices for the full proof translation.
[Rules.full](../Hstar/Oracle/GuardedTranslation.lean) sends each derivation
of `Power.Deriv .full`, including formulas with free parameters, to
a sequent. The source is the repository's two-sorted Hilbert calculus
with unrestricted comprehension. The [independent natural deduction
source](source-arithmetic.md) now gives a syntactic reduction from
full second-order arithmetic through this Hilbert calculus.
The [conversion audit](guarded-conversion.md) gives a finite basis
for the program equations.
The [formation reduction](formation-equations.md) trades three
initial judgments for ordinary equations.

## What the rules assume

Fix a seed `z`, a successor program `s`, a decoder `k` and a query
`d` recognizing data. Write `K x y = x`, `I x = x`, `R x a b = b x`
and `f ∘ g` for composition. Write `p |- q` for entailment in a shared
environment. In particular `eq f g` compares the two programs *applied*
to that environment. The decoder needs just

```text
k z = K
d |- eq (k ∘ s) R
```

The first is used as a conversion of constant functions. The second
can be pulled back along a program `y` whenever the current assumptions
prove that `y` produces data. [Machine.foldNext](../Hstar/Oracle/GuardedDecoder.lean)
opens the fixed point once. It replaces the decoder result at `s y`
before applying either branch. The recursive callback is unchanged,
so there is no assumption that arbitrary higher-order contexts preserve
agreement on data. The same judgment gives disjointness and injectivity.

## What disappeared

The [rules](../Hstar/Oracle/GuardedFormation.lean) use eleven logical
clauses, seed and successor formation, local decoding, induction for
one zero set and comprehension. The last two are distinct obligations.
The test for induction asks whether the second field of the environment
returns bottom on the first. Substitution changes that predicate.
Comprehension supplies a zero set agreeing with any ranked query,
so induction transfers. Case analysis follows by ignoring the induction
hypothesis. No predecessor or separate cases rule occurs.

Closure under binary folds is itself proved by this induction. In the
successor step, the first field is already known to be data. Substitution
of equals transports the formation judgment across the local fold
equation. The direct translator keeps this evidence through all uses
of successor elimination. The earlier unguarded intermediate calculus
would discard it.

## Two program equations certify the orbit

The [guard theorem](../Hstar/Oracle/OrbitSplit.lean) needs no initial
point selectors. Let `E` enumerate the orbit of `z` under `s`. Write
`G f p = E (S p f)`, where `S p f x = p x (f x)`. The exact hypotheses
are two closed equations.

```text
k z = K
G (k ∘ s) = G R
```

The apparent circularity is that the usual proof of pointwise
comparison under `G` needs a selector for each datum. Instead define
`inspect p q x = k x p q`. Splitting the enumeration into seed and tail
and passing both branches through the guard callback gives

```text
G f (inspect p q) = p (f z) ⊔ G (f ∘ s) q
```

Here `⊔` is join. The callback for the second equation sends a datum
`x` and a decoded value `v` to `v p q (f (s x))`.
Start with `p = I` and `q = BOT` (the bottom program). The result is
`f z`. Then take `p = BOT` and reuse the previous selector as `q`.
Every iteration moves evaluation one step along the orbit.
This proves `OrbitSplit.probeBox`. In particular the guard equation
can be read pointwise on the entire orbit. The converse follows by
taking joins. Only the forward direction needed work.

The [recursive diagonal](../Hstar/Oracle/OrbitData.lean) computes these
selectors on data. It yields a rank-zero domain test, distinct iterates
and completed zero sets for all subsets. The [power set
example](../Hstar/Oracle/OrbitStages.lean) satisfies both equations.
For its very same constructor no decoder can satisfy the former global
law. This strictly enlarges the class of presentations. It says nothing
about an increase in consistency strength.

## Finite conversions and meaning

The [finite instance](../Hstar/Oracle/LocalSyntax.lean) separates the
constructor used as data from the two tags used in case analysis.
It reuses the earlier finite quotient instantiated with the tags
`K` and `R` and identity decoder. Consequently its global equations
about the right injection concern only `R`. The data frame changes
the seed, successor and two arithmetic abbreviations.

[Equation](../Hstar/Oracle/LocalEquations.lean) adds four conversions.
One is seed decoding at a constant argument. The remaining three
calculate application of a constant program, application of a right
injection and a single unfolding of the parameterized fold. Their
proofs use no equation at a successor. Further sound equations may be
supplied by the ambient theory. The power set instance supplies none.

[LocalData.model](../Hstar/Oracle/LocalModel.lean) interprets the rules
in the completion. [LocalData.exact_output](../Hstar/Oracle/LocalAdequacy.lean)
gives an equivalence for **every** source formula under matching
assignments. The representation of arbitrary subsets by completed
programs is used at the set quantifier. Finite syntax for the formula
does not require a finite name for each possible argument.

## Two unary predicates again

The [new unranked list](../Hstar/Oracle/UnaryTheory.lean) retains the
four unary [grid clauses](../Hstar/Oracle/UnaryGrid.lean) for computing
conjunctions at compatible ranks. Twelve clauses govern the second unary
predicate `Proved`. The remaining [four facts](../Hstar/Oracle/LocalTheory.lean)
are closed instances, giving twenty clauses total. This count is for
reflection above program conversion. It counts each direction of the
fresh-variable rule separately. `Fin 4` in the code just lists four
facts ahead of time.

The count breaks down by the task each group performs. In the table,
`Grid` records how to combine two ranks. `Proved` records an entailment.
Each uses a single program as its entire argument.

| Predicate | Clauses | Operation |
| --- | ---: | --- |
| `Grid` | 4 | Start at rank zero, advance both ranks, advance the first, advance the second |
| `Proved` | 3 | Reflexivity, transitivity, substitution of an environment |
| `Proved` | 3 | Two projections and introduction of conjunction |
| `Proved` | 2 | Introduce and eliminate universal rejection of a fresh argument |
| `Proved` | 1 | Remove double negation on a rank-zero equation |
| `Proved` | 2 | Closed identity fact and substitution of equals |
| `Proved` | 1 | Existence of a zero set agreeing with a ranked query on data |
| `Proved` | 4 | Seed, successor, guarded decoding and induction for a single test |

Of these clauses, only the last four and the choice of guard in the
existence clause vary with the data presentation. The program equations
are a separate part of the specification.

Each stored fact packs a pair of ranked queries into one program.
The product, implication and agreement premises expand into positive
grid and application premises. Only reflexivity keeps a standalone
level check. In particular a product lookup already establishes both
input ranks. A proved implication already establishes both endpoint
ranks for substitution. For equality reflexivity we replaced
`p |- eq x x` with the single closed fact `neg fail |- eq I I`.
Every context implies the negation of failure, and substitution
instantiates identity. A consequence may take additional steps.

[Proved.decode](../Hstar/Oracle/UnarySound.lean) shows that **every**
derived program decodes to a sequent in every model of these clauses.
No well-formedness hypothesis on the goal is needed. The proof uses
injectivity of the pair of programs and the rank labels, which hold
modulo sound conversion.

The [target](../Hstar/Oracle/LocalSpelling.lean) is an executable
translation directly from a formula to a finite term. Its input
context and output query share the same data guard. `compile` proves
the lower bound, `meaning` checks evaluation on open formulas, and
`correct` goes from a derived target of a closed formula to its truth.
The [power set instance](../Hstar/Oracle/PowerArithmeticModel.lean)
allows any finite program as the unused label of an empty tree.
`hierarchy_full` and `hierarchy_consistent` have no outstanding
hypothesis about the decoder or the program equations.

These proofs concern unbounded Horn derivability. They give no
throughput estimate for saturation of a fixed partial application graph.
Removing premises may increase intermediate work, and recovering an
instance by substitution needs its intermediate programs present.

## How much induction is available?

Every formula induction instance has a proof in the finite target.
The [source](../Hstar/Oracle/PowerArithmetic.lean) has a classical
Hilbert calculus with two sorts, numbers and sets of numbers.
`SetAx.induct` refers to a set variable. `SetAx.collect` gives an
existential comprehension axiom for a formula with an extra number
variable. In the full system its admissibility condition is always
true, including for formulas quantifying over sets.
The symbol `Γ` denotes the context of free parameters of either sort.

[LocalData.formula_induction](../Hstar/Oracle/FormulaInduction.lean)
directly derives the translated induction formula for any predicate
`p` in the context of one number and `Γ`. The proof checks that
substitution of the successor for that number leaves all parameters
alone. This identifies the translated formula with the induction query
for which the four data facts and ranked comprehension already suffice.
The syntactic derivation needs no semantic validity assumption. Validity
is used separately to show that the resulting theory is sound.

Here are two examples for different data representations.
The first proves induction on power set stages. The second proves
comprehension on the sequence of perfect binary trees. In both, the
program `label` can be chosen arbitrarily. The alphabet `a` specifies
the representation used by the target compiler.

```lean
import Hstar.Oracle.FormulaInduction
import Hstar.Oracle.LayerStrength
import Hstar.Oracle.PowerArithmeticModel

open Hstar Hstar.Observation.Completion
open Generation.Layer.Shape Reflection.LocalData

example (label : Term) {Γ : Power.Ctx} (p : Power.Pred (.num :: Γ)) :
    Theorem (hierarchy label) (target (hierarchy label) (Power.numberInd p)) :=
  formula_induction _ p

example (label : Term) {Γ : Power.Ctx} (p : Power.Pred (.num :: Γ)) :
    let a := (trees label).alphabet .identity .identity
    Theorem a (target a (Power.comprehension p)) :=
  ((trees label).canonical.strength (trees_infinite label)).1 _
    (.extra (.collect p trivial))

#print axioms Hstar.Observation.Completion.Reflection.LocalData.formula_induction
#print axioms Hstar.Observation.Completion.Generation.Layer.Shape.Checks.strength
```

Save this block in a file named `Examples.lean` outside the library.
After `lake build Hstar.Oracle.FormulaInduction Hstar.Oracle.LayerStrength Hstar.Oracle.PowerArithmeticModel`,
`lake env lean Examples.lean` checks the examples and lists the Lean
axioms used by the two main theorems.
