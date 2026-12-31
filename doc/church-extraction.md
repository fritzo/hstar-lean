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

## Bounded head evaluation

[ChurchFast](../Hstar/Oracle/ChurchFast.lean) skips unused arguments.
`Development.head` keeps a list of pending arguments until it reaches
`J`, then `Development.probe` recursively processes those arguments.
`probe_sound` proves reduction for every successful run, even on untyped
input. `fast_correct` identifies a successful parse by confluence.
`recover_eq` proves that trying this first, with any two bounds, then
falling back to total search gives the original answer.

Run `lake env lean scripts/church_demo.lean` after building
`Hstar.Oracle.ChurchFast`, `Hstar.Oracle.ChurchTyping` and
`Hstar.Oracle.ChurchSubstitution`. The demo wraps
each tree in an identity application and proves the source typing.
At 20,000 head steps per call and depth 512, the bounded route succeeded
on all seven trees with 0, 1, 2, 5, 10, 20 and 50 unary constructors.
An earlier trial of the parallel search on even the unwrapped two did
not finish within an 18 second subprocess limit. These are smoke tests of
the Lean evaluator. They give no estimate of saturation cost.

The same script builds the tree for two by [evaluating a Lean fold](lean-folds.md)
and compares it with the result of extraction. It also proves a program
equation for supplying the zero constructor to a separately compiled
operation that applies its step twice.
