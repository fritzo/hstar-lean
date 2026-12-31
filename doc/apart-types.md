# One observation and function types

**The usual order of a simple type exactly classifies its membership
problem**, for one specific choice of ground type in the completed
program model. This is a classification under inverse images by
programs. It holds with the same answer for finite syntax and arbitrary
completed programs.

## The ground observation

Use the Boolean selectors `K` and `K I`, where `K x y = x` and `I x = x`.
Write `D` for programs distinguishing those two inputs. The grammar has
one atom and ordinary right-associative function space.

```
x : D         iff  x K ≠ x (K I)
f : A → B     iff  for every x : A,  f x : B
order D       = 0
order (A → B) = max (order A + 1) (order B)
```

Colons here mean membership of a raw program. In particular they say
nothing about behavior on other inputs. A Church pair `[x,y]` applies
a supplied function to `x` and `y`. Its two projections `hd` and `tl`
use the two selectors. Thus `[x,y] : D` means `x ≠ y`. The atom is a
single negative order observation too. It says that
`[hd x,tl x]` is **not** below `[tl x,hd x]` in observation order.

For any types `A` and `B`, a program `r` satisfying

```
x : A   iff   r x : B        for every completed x
```

exists exactly when `order A ≤ order B`. The construction
`Simple.translate A B` gives a finite term in the positive case.
A reduction has to send nonmembers to nonmembers as well.
All these types are inhabited. Even when the reduction is impossible,
a constant function into `B` still exists.

## Why the order is exact

Type order measures quantifier alternation in these raw membership
questions. Write `H(0,e)` for equality of the two projections of `e`.
Define `H(n+1,e)` to mean that for every program `x`, `H(n,e x)` fails.
At every positive order `n`, each type at that order and the judgment
`H(n,-)` translate into one another by finite terms.

* **Upper bound.** To refute membership in `A → B`, exhibit an argument,
  a membership witness for `A` and a challenge to the result in `B`.
  These share a single tuple and quantifier. The atom has an existential
  equation witness by order separation. Its failure is itself an equation.
  This makes the first arrow cost exactly one level.
* **Lower bound.** Pairing implements negation. If `PAIR x y = [x,y]`,
  then `PAIR x : A → D` precisely when `x` is outside `A`.
  The simple sequence starting with `D → D` and replacing `A` by
  `D → A → D` uses just this trick and a projection whose range on `D`
  is all programs.
* **Arbitrary shapes.** An argument can carry an extra program `t`
  without changing membership. At the atom replace `x` by the function
  sending `b` to `[x b,t]`. At an arrow carry `t` in each output.
  One finite reader recovers `t`, another recovers the entire original
  program. In the lower bound for a higher-order domain, a purported
  counterexample must equal the one reconstructed using its own tag.
  See `Simple.diagonal_iff`. This exploits raw program equality.
* **Strictness.** A reduction in the decreasing direction would lower
  a reflection level, contradicting [diagonalization](../Hstar/Oracle/ReflectionDiagonal.lean).
  At the boundary with order zero it would negate the equality
  judgment by program substitution, also impossible.

## What the classification means

For a discrete Polish alphabet whose letters admit separate selectors,
membership in any type of order `n+1` captures exactly the universal
projective class at index `n` on streams. Index zero is the coanalytic
sets. Each next class takes complements of projections over streams
of natural numbers. The substitutions in this description can be
arbitrary completed programs. The finite translations are **between**
the membership and reflection questions. They do not turn an arbitrary
set of streams into a finite term.

This result is about expressibility. It gives neither an introduction
rule for arbitrary true statements nor a proof-theoretic lower bound
for any new deduction system. Also, the ability to tell apart carried
tags calls for care with typed extensionality. A quotient forgetting
behavior away from a type may forget the tag.

## Review

All names are in `Hstar.Observation.Completion.Dependent.Simple`.
Read `avoid`, `convert_iff`, `carry_iff`, `get_carry`, `strip_carry`,
`reduction`, `correct`, `translate_iff`, `classification`,
`finite_classification` and `streams`.

```sh
lake build Hstar.Oracle.ApartClassification
lake env leanchecker Hstar.Oracle.ApartTypes Hstar.Oracle.ApartRank Hstar.Oracle.ApartCarry Hstar.Oracle.ApartReduction Hstar.Oracle.ApartClassification
```
