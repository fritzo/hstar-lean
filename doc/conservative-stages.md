# Using set induction to certify rule additions

A proof over arbitrary program algebras can justify a native shortcut
even when the shortcut is used backwards or alongside future rules.
[Acceleration.conservative](../Hstar/Oracle/ConservativeStages.lean)
proves this for seven recursion rules.

## What the guarantee means

Write `s` for the starting bundle and `w` for a bundle of shortcuts.
`Work.Signed.Conservative s w` says that for **every** bundle `t`
containing `s` and **every** claim `a`, there is a proof of `a`
using `t ++ w` exactly when there is one using `t`. The judgment
includes the signed rule orientations allowed by the calculus.
Here `++` concatenates two lists of rules. There is no bound on the
size of a replacement proof or its intermediate programs.

The starting theory is `Acceleration.theory b`, where the Boolean `b`
selects a presentation of the core. It includes the
[membership stage assertion](stage-induction.md), two elementary
composition laws, the existing native bridges and eight equations
for order, application, composition and fixed-point unfolding.
[Ordered.background](../Hstar/Oracle/ProgramOrderTheory.lean)
spells these out. The [abstraction theorem](../Hstar/Oracle/FirstOrderAbstraction.lean)
lets each equation of arbitrary finite arity enter as a single closed
program equality. The set-theoretic translation still applies by
`Indexed.Clock.translate (Acceleration.base b) (Acceleration.stages b)`.

## A small example

For a program `f`, write `Y f` for its least fixed point, `BOT` for
the least program, `≤` for observational order and `⊔` for join.
Suppose `f x ≤ x`. Take the observer `r y = x ⊔ y`. Its observation
at `y` agrees with its observation at `BOT` exactly when `y ≤ x`.
Monotonicity gives `f y ≤ f x ≤ x` in that case. Stage induction
therefore gives `Y f ≤ x`. This is
[Ordered.least](../Hstar/Oracle/ProgramInduction.lean).
The other six shortcuts include rotation, both directions of
strictness at the least fixed point, monotonicity and two commutation
inequalities.

## From an algebraic proof to an old proof

[NativeLaw.compile](../Hstar/Oracle/FirstOrderNative.lean) checks
the native fragment and asks for a proof of each rule in every
nonempty algebra interpreting the starting theory. The fragment
covers equality, positive and negative order, strictness and closure.
A [countermodel construction](../Hstar/Oracle/FirstOrderComplete.lean)
turns this universal argument into existence of an internal implication
proof. The key [interpretation lemma](../Hstar/Oracle/ProgramInterpretation.lean)
shows that the quotient of names respects proved program equalities
and closed application. The two composition laws make this work even
for names introduced in the countermodel. Finally the native bridges
implement each signed use of that implication.

Proving a shortcut in the particular completion only shows intended
soundness. A proof uniform over the interpreting algebras is what
allows this stronger conclusion. The method is classical and gives
no fast algorithm for finding the old proof.
