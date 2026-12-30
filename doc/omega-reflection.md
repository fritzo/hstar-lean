# Countable arithmetic models by one reflection assertion

One closed program assertion can ask for a countable model of full
second-order arithmetic around every parameter. A second version asks for
such models along **every countable well-founded relation**. Both are
sound in the observation completion. We have checked the arithmetic
meaning of the witnesses in Lean. We have **not** proved a strict increase
in the arithmetic sentences derivable by the Horn calculus.

## What the witnesses buy

The simple version asks for a countable algebra closed under enough
operations to support arbitrary impredicative comprehension. An
*omega-model* has the usual natural numbers but may restrict its sets of
numbers. The new assertion quantifies over all completed programs, including
those with no finite spelling. It says that every program belongs to a
certified algebra. `Omega.claim_iff` proves the equivalence.

A certificate `p` has two program fields. The first enumerates a subalgebra
`M` containing the basis programs S, K and J and closed under application.
Here `S f g x = f x (g x)`, `K x y = x`, and `J x y` joins two programs.
The second stores a countable family of predicates on `M` as a binary truth
table. Each row accepts an element if some index naming that element has
an entry equal to the least behavior. This works even if the enumeration repeats elements.
The table must have the following closure properties.

1. Compare two members of `M` for equality on the current input.
2. Precompose a row by any program in `M`.
3. Conjoin two rows.
4. Form an implication between two rows.
5. Quantify a row over the generated natural numbers.
6. Quantify a row over the programs in `M`.
7. For each row and each fixed parameter in `M`, collect its numerical
   slice as the zero-set of a member of `M`. A zero-set consists of the
   arguments on which a program returns the least behavior.

The last condition is essential to the argument. Closing truth rows under
quantification alone would say nothing about naming the resulting sets.
`Omega.represented` builds a row for each arithmetic formula.
`Certificate.comprehension` then yields unrestricted comprehension, with
the set quantifiers ranging over the model's own sets.
`Certificate.source` proves validity in that model of every theorem of the
[independent source calculus](source-arithmetic.md).

The ambient construction retains one witness per failed finite exclusion
and closes under application. It then takes the truth rows of all finite
ranks with parameters in that countable algebra and packs both tables
using joins of selectors. `Omega.exists_elementary` gives witnesses with
agreement between restricted and external truth for every arithmetic
formula and admitted assignment. The certificate by itself does not
demand this extra agreement.

## Iteration and correctness about well-foundedness

The stronger version asks for a whole table of models. Let `r b a` mean
that index `b` precedes index `a`, where `r` is a well-founded relation
on the natural numbers. A witness table `t` gives a model `M(a,i)` for
each index `a` and column `i`. All models contain the supplied parameter.
For every `r b a` the following hold.

* `M(a,i)` contains a code for `M(b,i)`.
* Every parameter of `M(a,i)` belongs to some `M(b,j)` whose code lies
  in `M(a,i)`. Here `j` may depend on the parameter.
* Each model is correct about well-foundedness of relations it can name.
  If every set in the model satisfies the induction implication for the
  relation, the relation really is well-founded.

The extra correctness test keeps a counterexample to any failed induction
on a relation in the algebra. For existence, `Omega.family` uses
well-founded recursion. At index `a` the countable algebra must be closed
under the operations choosing models for each lower index. These are
external choices. A final countable closure supplies the common column
indices. `Omega.iterate` proves existence with elementary witnesses.

`Omega.Iteration.claim_iff` checks the whole assertion against a single
closed fact. `Omega.Iteration.consequence` expresses the result without
programs. It yields `Hstar.Power.Omega.Reflection`, a family of countable
models coded by sets of natural numbers around any supplied set. The
models also contain the relation code. Each higher model contains a
**single real** enumerating all sets of the lower one, using the usual
pairing of natural numbers. Inclusion is strict along every edge. The
higher model can form the complement of the diagonal of that enumeration,
which the lower one cannot contain.

## Why restrict quantifiers?

Full separation on real names using arbitrary ambient formulas is
impossible even if membership in a family is decoded by a complicated
finite formula. This obstruction is stronger than comparing the
cardinalities of all subsets and all programs.

`ProfileInjection.code` is a finite term embedding every completed program
in a canonical real name. Its bits say which finite tests vanish at the
input. Order reflection follows from the annihilator and density of finite
programs. Write `c` for this injection, `M(X,y,e)` for the proposed
membership test on real `X`, candidate family `y` and parameters `e`.
The single finite query

```
D(X,e) = for every program y, deny (c(y) = X and M(X,y,e)).
```

disagrees with every candidate `y` at `X = c(y)`.
`Work.Ambient.no_separation` refutes certification of the corresponding
one-rule extension for every formed finite membership formula. This
uses ambient quantification over all program names. It leaves open
internal set theories whose separation formulas quantify over a
restricted universe.

## Status and review

Both assertions use the existing existential operation `Work.Cover.hit`.
Choose `Omega.extension` or `Omega.Iteration.extension` in the
[portfolio](working-theory.md). Each contributes one ground proof fact
and no new relation. One fact can hide a large term.

| Closed proof payload | Expanded applications | Distinct application subterms |
| --- | ---: | ---: |
| One model | 467,535 | 1,206 |
| Iterated models | 618,263 | 1,679 |

These are syntax counts with only S, K and J as primitives. They say
nothing about saturation. The script projects away semantic indices
from the two definitions, checks both extracted terms by definitional
equality, and counts identical subterms once in the last column.

`Work.guarantee` still applies to these extensions. It preserves the
existing translation of second-order arithmetic and soundness in the
intended model. The stronger results above are **semantic**. The next
proof-theoretic test would be a finite translation for an independent
source calculus extended with coded model reflection, or a derivation
of a fixed arithmetic consistency statement. Our use of Lean to verify
the models does not supply that derivation.

The program theorems live under
`Hstar.Observation.Completion.Reflection.Omega`, except the embedding
under `Hstar.Observation.Completion.ProfileInjection` and the separation
obstruction under `Hstar.Observation.Completion.Reflection.Work.Ambient`.
Review the two independent branches with

```sh
lake build Hstar.Oracle.AmbientSeparation Hstar.Oracle.OmegaArithmetic
lake env leanchecker Hstar.Oracle.OmegaArithmetic
lake env lean scripts/omega_spelling.lean
```
