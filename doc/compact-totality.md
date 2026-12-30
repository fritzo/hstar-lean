# Induction as a comparison between two equations

A single rank-zero sequent expresses totality of a predecessor graph.
It costs 133 distinct application subterms on the tree spine. The
[binary calculus](binary-reflection.md) can use that fact as its only
initial induction principle and still translate every derivation of
full second-order arithmetic.

Lean names are relative to `Hstar.Observation.Completion.Reflection`.
The main results are [`Finite.compact_total`](../Hstar/Oracle/CompactGuard.lean)
and [`Board.fast_full`](../Hstar/Oracle/BoardShortcut.lean).

## How to remove the quantifiers

Two properties of the data suffice. Let `D` be the domain, `E` an
enumerator and `G` a guard. Write `≤` for observation order. For any
programs `p,q`, the result `E p` is the join of all `p x` for `x` in
`D`, and `G p ≤ G q` holds exactly when `p x ≤ q x` throughout `D`.
A selectable domain supplies the guard from its enumerator.

Write `BOT` and `TOP` for least and greatest behavior. The program
`DIV` fixes `BOT` and sends every other input to `TOP`. Write `∘` for
composition and `B` for its program, so `B u v = u ∘ v`. For an operator
`f` on predicates define `T f = G ∘ (B DIV) ∘ f`. Then

```
G p ≤ T f p   iff   for every x in D, f p x = BOT implies p x = BOT
E p = BOT     iff   for every x in D, p x = BOT
```

Totality says the first line implies the second for each common
predicate `p`. This explains why no quantifier over data has to appear
in the keys. The conditional order itself supplies the quantifier
over `p`. The proof works even when `f` can observe `p` outside `D`.
It uses the very same `p` in both lines.

## Five clauses to try

The [finite programs](../Hstar/Oracle/CompactTerms.lean) turn each line
into one equation. Write `+` for join and `eq(u,v)` for the rank-zero
key testing `u p = v p` at the current argument `p`. Use the abbreviations
`Short(f) = eq(G + T f,T f)`, `Done = eq(E,BOT)` and
`Zero(f) = eq(f,BOT)`. The keys `LongStep(f)` and `LongGoal` express
the right sides above by explicit guarded quantification.
Let `prev` be the predecessor operator for the chosen presentation.
Read `u |- v` as one binary entailment fact and `=>` as a Horn rule.
In a premise `u ≤ v` abbreviates the positive program equation `u + v = v`.

```
              => LongStep(f) |- Short(f)
              => Done |- LongGoal
              => Short(prev) |- Done
f ≤ g         => Short(f) |- Short(g)
g ≤ DIV ∘ f   => Zero(f) |- Zero(g)
```

The first three recover the original initial fact by two uses of
transitivity (`Board.replace_initial`). The fourth transfers totality
to a smaller operator in one additional use of transitivity
(`Board.smaller`). The fifth imports zero-set inclusion directly.
All five are checked by `Board.shortcut_sound`.

There are eleven rank clauses and fifteen common entailment clauses.
Inlining the original fact gives 27 clauses. Replacing it with the
first three gives 29. With both order shortcuts there are 31. The
counts exclude congruence and the [program equations](finite-sequents.md#equation-budget).
The Lean constructor `given` is the insertion point for these alternatives.

For the 31-clause version `Board.fast_sound` and `Board.fast_consistent`
apply to every valid alphabet. The proof translation `Board.fast_full`
uses only the first three additions. The original [round trip](binary-reflection.md)
is for the 27-clause version. We have no reverse derivability claim
for the extra rules.

## What the zero rule buys

For implications between zero tests, a single order certificate suffices.
[`Board.zero_order`](../Hstar/Oracle/BoardZeros.lean) shows that every
proof of `Zero(f) |- Zero(g)` entails the semantic inequality
`g ≤ DIV ∘ f`. Conversely a certificate of this one inequality in the
program congruence suffices by the last clause (`Board.zero_iff`).

With every denotational equality admitted in the background,
`Board.extensional_iff` gives the exact equivalence. This is a semantic
control experiment. It gives no decision procedure for that background.
The distinction matters even for the identity program `I` and `DIV`.
They have the same zeros, yet `DIV ≤ I` fails (`Board.strict`).
Requiring `g ≤ f` would miss one of the two direct implications.

## Verification

The [space measurements](sequent-costs.md) include both endpoints.

```sh
lake build Hstar.Oracle.BoardZeros
lake env leanchecker Hstar.Oracle.BoardShortcut Hstar.Oracle.BoardZeros
lake env lean --run scripts/sequent_costs.lean
lake test
```
