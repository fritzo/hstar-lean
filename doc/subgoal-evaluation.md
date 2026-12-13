# Executable subgoals in the observation completion

Two fixed constants suffice individually. The first asks a program to
enumerate obligations. The second lets each obligation offer two
alternatives. Either constant has exact lightface coanalytic strength
for positive answers, hyperarithmetical strength for total Booleans,
and closure ordinal equal to the Church–Kleene ordinal. The alternating
constant also supplies a unary test with local Boolean rules.

These are Lean results in `Hstar.Observation.Completion`. The algebra
below is a specification. There are no measurements here of saturation,
term size after abstraction, shortest proofs, or order-decision rates.

## A candidate rule interface

Write C(t) for canonical data representing a closed SKJ program t.
Abbreviate its denotation by D(t). Derived combinators such as A, V
and P can be used via their finite expansions. The code language here
has S, K, J and application. It has no operation mapping an arbitrary
denotation to its syntax.

For the alternating version let M be the game semiset, r the guarded
transition and E the pure function `extend` defined below. Use application
by juxtaposition. The following comparisons have **no premise on y**.

```text
M = BOOX M
y <= M           iff   BOOX y r <= M E
box x <= M       iff   r x <= M E
M r <= M E
```

These are `game_boox`, `game_rule`, `game_boxed` and `game_ground` in
[GameRules](../Hstar/Oracle/GameRules.lean). The box rule holds on
arbitrary completed inputs. The directions of an equivalence also
transport failed comparisons. The ground inequality plus closure under
the reverse implication already gives the equivalence by monotonicity.
Leastness is additional information.

For canonical inputs the following shorter rules apply. Let
Q(t) = ask C(t), and let Alt(t,u) be the program producing
box (pair C(t) C(u)). The symbol ⊔ denotes join.

| Law | Checked result in `GoalCode` |
| --- | --- |
| box C(t) <= M iff D(t) <= M E | `game_eval`, `choice_apply` |
| box (pair C(t) C(u)) <= M E iff box C(t) <= M or box C(u) <= M | `fork_iff` |
| Q(t) = I iff D(t) <= M E | `verdict_iff` |
| Q(BOT) = I and Q(TOP) = BOT | `leaf`, `contradiction` |
| Q(t ⊔ u) = Q(t) Q(u) | `both` |
| Q(Alt(t,u)) = Q(t) ⊔ Q(u) | `either_way` |
| ask BOT = BOT | `ask_bot` |
| ask (C(t) ⊔ C(u)) = TOP for distinct t,u | `ask_clash` |
| SEMI (ask x) = ask x | `ask_semi` |

The distinction between a join **inside** a program and a join of two
program **codes** is essential. A program that diverges emits no
obligations and succeeds. A program that emits TOP fails. An ambiguous
input code gives a test error. An unresolved choice of winning branch
does not justify either individual branch. The reverse direction of
`fork_iff` can use two separate Horn introductions. The forward
disjunction needs reasoning by cases or the equation `either_way`.

[GameRules](../Hstar/Oracle/GameRules.lean) constructs `loop` by the
recursion theorem. Its sole obligation is a fork with its own code on
both sides. `loop_eq` checks that statement and `loop_loses` proves
Q(loop) = BOT by a closed upper bound excluding the loop. Merely
expanding the disjunction gives Q(loop) = Q(loop).

## Structural syntax for the alternating game

The [structural presentation](structural-game.md) validates, compares,
executes and enumerates Scott trees directly. It also gives an exact
one-variable membership law on arbitrary completed inputs. The common
[game interface](../Hstar/Oracle/Arena.lean) now lives in `Arena`.
Use `Structural.arena` for this presentation or `d.arena` for an indexed
`d : GoalCode`. For example, `d.game_sharp` becomes `d.arena.game_sharp`.
The nonalternating construction still uses `GoalCode`.

## The indexed presentation

[GoalCode](../Hstar/Oracle/GoalCode.lean) gives a sufficient interface,
with three pure programs and two equations. For input free Scott syntax,
`pack` constructs C(t). The other two programs satisfy

```text
index C(t) = num (encodeTerm t)
eval  C(t) = D(t)
```

There are no off-domain assumptions. To make this possible the
construction supplies its own guard. Let N be the recursive disambiguating
Scott natural cast and valid z = natTest (N z). Define

```text
repair x = valid (index x) (pack (decP (N (index x))))
cast     = V repair
tag      = index composed with cast
r x      = valid (tag x) (BOOX (eval (cast x)))
```

A total tag forces C(t) <= cast x by the closure postcondition.
Consequently a passing alias must discharge at least the obligations of
its canonical program. This inequality is the key to sound lookup.
`cast_code` fixes canonical inputs and `cast_clash` collapses a join of
distinct codes to TOP. The guard uses numerical indices internally for
validation and equality. Neither transition contains a fixed universal
numerical graph. No minimality claim about validation costs is made.

[ChurchGoal](../Hstar/Oracle/ChurchGoal.lean) supplies the second
implementation alongside `GoalCode.scott`. A Church node calls its fourth
handler on the results of folding both subtrees. Its evaluator is simply

```text
eval c = c S K J I
```

The numeric index is also a fold. Conversion from Scott data, the
numerical operations and the repair closure can still involve recursion.
This construction uses V for the envelope and does not require a
parametricity theorem for a polymorphic Church type built using A.

[ChurchAlias](../Hstar/Oracle/ChurchAlias.lean) tests the boundary.

* `false_leaf` constructs the function taking s,k,j,a to k BOT (K 1),
  where 1 is the Scott numeral. It reports the index of K but evaluates
  to BOT. Raw tag equality could count this false leaf as a proof of K.
  `forged_rejected` checks that it is absent from the repaired semiset.
* `larger_fixed` joins the K tree with the constant four-argument
  function returning 1. The result lies strictly above C(K), remains
  fixed by cast, and has the same tag. There is no general inversion
  from a total tag to equality with the canonical code.

## The two induction rules

For both rules take F y = BOOX y r. The semiset is the least X satisfying
F y <= G X implies y <= X, for all completed y. The transition r stays
the same.

**Universal conjunction.** With G = I, write W for the result.
`GoalCode.program` gives box C(t) <= W iff D(t) <= W. The explicit
BOOX on the right can be dropped since W is fixed by BOOX.
[GoalLaws](../Hstar/Oracle/GoalLaws.lean) proves `boxed` for arbitrary
completed inputs and `decomposition` for the entire value. W is the join
of the boxes of the following two classes of pure x.

1. valid (tag x) = BOT.
2. valid (tag x) = I and eval (cast x) <= W.

This also covers infinite or partially specified inhabitants. The first
class is invisible to guarded equality lookup. In the second class a
successful alias entails success of the canonical program. Completeness
uses the canonical program itself. Thus `readout` gives exactly I or BOT.

**Alternating game.** [Game](../Hstar/Oracle/Game.lean) uses G X = X E.
E maps x to the enumeration of

```text
box (pair x C(t)) ⊔ box (pair C(t) x)     for every t.
```

The structural enumeration closes three leaves under application.
The indexed adapter enumerates syntax via decP.
If either alternative wins, G M contains the requested fork. For the
converse, a continuation checks both projections against their target
tags. If neither wins, every enumerated pair fails this joint check.
The unused alternative is a canonical code, so its probe is I or BOT.
An arbitrary TOP filler would invalidate this proof.

`game_eq` gives M as the enumeration of all x with r x <= M E.
`game_additive` proves strict binary additivity of M.
[GameTest](../Hstar/Oracle/GameTest.lean) defines ask from this one
constant by guarded callback lookup. For programs producing an enumeration
of pairs, `game_all_num` gives a direct numerical reflection law. Suppose
D(t) = rows (box composed with f) and each f n is a pair of canonical
codes. Let clause apply ask to each projection and join the two answers.

```text
Q(t) = I   iff   test = SUBS test (clause composed with f composed with N)
```

Here test = natTest composed with N. This statement quantifies over
the whole domain after casting the argument. Programs can emit their
own code. The equation concerns enumerated alternatives, whereas the
separate ALL_NUM interface accepts arbitrary oracle-parameter programs.
For example, divergence has different meanings as an empty enumeration
and as a failed numerical test.

## Strength and ordinal bounds

[GoalStrength](../Hstar/Oracle/GoalStrength.lean) and
[GameStrength](../Hstar/Oracle/GameStrength.lean) prove the exact
classifications for every implementation of the interface. An arbitrary
computable predecessor graph compiles to a family of programs that
produce the codes of their children. The alternating compiler duplicates
each child as both alternatives. No graph-specific constants are required
in the oracle. `universal`, `game_universal` and `ask_universal` classify
entire relatively definable completed values by their coanalytic pure
lower diagrams. See [semantic induction](semantic-induction.md) for this
criterion and the proof-sketch closure.

* [Sharp](../Hstar/Oracle/Sharp.lean), `Reach.sharp`, closes the earlier
  lower-bound question for one fixed numerical transition. If the ranks
  of all accessible roots were bounded by a computable ordinal, the roots
  would admit certificates marking each child strictly earlier than its
  parent. Existence of such a set is analytic. This would make a complete
  coanalytic predicate hyperarithmetical.
* [ResidualStage](../Hstar/Oracle/ResidualStage.lean), `full`, applies
  to every pure F with G = I, including nonadditive F. To refute a
  stack, maintain a growing list of absent observations. Fairly revisit
  every proposed pure conclusion and convergence certificate. If a
  conclusion hits a forbidden observation, demand a missing premise
  observation. An infinite play yields a closed bound omitting the
  initial stack. Hence each true stack gives a well-founded primitive
  recursive tree. Its rank bounds the delay of that stack. The same
  proof works if G transforms stack tests by a primitive recursive
  function (`full_of_front`), including G X = X E (`full_callback`).
* [GoalStage](../Hstar/Oracle/GoalStage.lean), `sharp`, and
  [GameStage](../Hstar/Oracle/GameStage.lean), `game_sharp`, prove
  stabilization **iff** the ordinal is at least the supremum of the
  computably presented well-orders. These results apply to both Scott
  and Church implementations.

The general upper bound uses external stack indices. It does not imply
that every nondefinable F-induced value contains a discrete family
recoverable by pure operations. A tiny encoding-free example or a
general internal necessity theorem remains open.

## Review

```sh
lake test
export LEAN_NUM_THREADS=4
for m in ScottRules ChurchAlias GoalStrength; do
  lake env leanchecker --fresh Hstar.Oracle.$m || exit 1
done
```

The section on semantic tests and suprema in
[Test/Headlines.lean](../Test/Headlines.lean) pins the results and checks
their axiom dependencies.
