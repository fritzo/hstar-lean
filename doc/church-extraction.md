# Executable extraction of constructor trees

A closed source derivation of a [Church data type](church-representation.md)
now gives a terminating algorithm returning its unique tree.
`Computation.specification` proves the arities are right and the same tree
works for every algebra and every constructor interpretation in the
representation theorem. `Computation.equality` gives the corresponding
program equation in the Horn calculus.

## From a model to an algorithm

Use conversion itself as a model. Allow just the two rewrites
`K x y → x` and `S f g x → f x (g x)`, anywhere in an application.
Treat the join symbol `J` as inert for this computation. Parallel
development gives confluence and cofinality in
[ParallelSK](../Hstar/Oracle/ParallelSK.lean) and
[DevelopmentSK](../Hstar/Oracle/DevelopmentSK.lean). Quotienting raw
terms by existence of a common reduct gives a combinatory algebra.
The polymorphism argument works in this model because its eight equations
are already valid there. It needs neither extensionality nor order.

Supply `J` for both environment and type argument. Supply `J (count i)`
for each constructor numbered `i`, where `count 0 = J` and
`count (i+1) = J (count i)`. An applied tree then prints as an inert
application tree with a unique parse. In the free model the translated
program and that printout have a common reduct. The printout cannot move,
so the program reduces to it. Repeated parallel development eventually
reaches it. No strong normalization hypothesis is needed.

## Scope

The computation searches for a successful parse and never needs to inspect
a typing proof at runtime. [ChurchTags](../Hstar/Oracle/ChurchTags.lean)
proves both parsing directions, including the characterization of accepted
raw inputs. [ChurchExtract](../Hstar/Oracle/ChurchExtract.lean) uses a
least natural number search with a proof of termination. The guarantee
applies to the tagged run at these closed types. Untyped input, arbitrary
rewriting strategies and normalization of every subterm are outside it.
The output is a Lean tree, with a separate theorem about its compiled
program. This does not produce a serialized Horn derivation.
