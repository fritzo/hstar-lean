# Induction from one comparison

Eighteen Horn clauses on ranked programs suffice to **translate proofs**
of full second-order arithmetic, allowing completed program equality
for conversion. [FreshCalculus](../Hstar/Oracle/FreshCalculus.lean)
defines the least relation by explicit inference rules. The theorem
`Small.full` handles open parameters and `Small.closed` packages the
result as a single assertion. These are derivability results. Counting
the cost of program conversion requires a separate presentation.

Names below are in `Hstar.Observation.Completion.Reflection.Small`.
Use the [first thirteen clauses](fresh-reflection.md) for conditional
reflection and equality. They infer a sequent `p <= q`, read as
entailment in every shared environment. A query is a rank and a program.
Substitution `p[t]` composes its program with `t`.

## Five more clauses

The remaining rules concern a data guard, two constructors, a
predecessor graph and existence. Write `z` for the seed, `s` for the
unary constructor and `d` for the query recognizing data. Write `e` for
the environment, `x` for a datum, `(x,e)` for a pair and `hd,tl` for
its projections. Define the following programs by their actions.

* `K z` is constant at `z`. The query `unit` is always true.
* `start e = (z,e)`, `advance w = (s (hd w), tl w)` and
  `pack w = (hd w,tl w)`.
* `prev p z` is the least behavior `BOT`, and `prev p (s x) = p x`.
  It tests demands on immediate predecessors.
* `test f` checks `f e x = BOT` at `(x,e)`. Write `I` for identity.
* `&` is meet, `->` is implication, and `all d q` requires `q` on pairs
  with every possible first field passing `d`.
* `agree d q` at `(p,e)` says that for each datum `x`, `p x = BOT`
  exactly when `q` holds at `(x,e)`.

```
                                           => unit <= d[K z]
                                           => d <= d[s]
p <= q[start], d[hd] & p[tl] <= q[advance] => p <= all d q
        => all d (test prev -> test I) <= all d (test I)
(agree d q)[pack] <= p[tl]                 => unit <= p
```

The fourth clause is a single fact about the graph. It coincides with
projection totality for this presentation (`total_iff`,
`previous_projection`). The last clause is the existence scheme for
**every finite rank**. Keeping an existing witness would be insufficient.
No individual operation on programs computes a witness in this rule.

## Where the arithmetic went

Only an instance of the data rules needs a seed and a free unary
constructor. A split decoder `k` recovers which constructor was used
and the argument of the second constructor. The guard in the model
tests membership in the orbit of the seed. Selection on the orbit
validates the existence rule. `Derive.sound` and `consistent` require
the split and this choice of guard. The abstract derivation permits
any guard satisfying the clauses. This distinction matters for
degenerate constructors or an incorrectly chosen guard.

1. [Zero-set induction](../Hstar/Oracle/FreshInduction.lean) uses
   exhaustiveness to show that base and step imply the antecedent of
   totality. Substitute any program for the environment.
2. [Transfer](../Hstar/Oracle/FreshTransfer.lean) works under one shared
   agreement hypothesis. Move base and step across agreement, apply
   zero-set induction and move the result back. Discharge the hypothesis
   once by existence. This proves induction for any ranked query.
3. [Formation](../Hstar/Oracle/FreshFormation.lean) applies transfer
   to the guard after a fold. Closure under both arithmetic operations
   follows. The operations are particular folds.
4. [Translation](../Hstar/Oracle/FreshTranslation.lean) eliminates the
   reference Hilbert rules. `Rules.hilbert` uses the corresponding
   instance of the reference proof compiler with the new connectives.
   The compiler still uses contexts and formation certificates.
   The target clauses have neither.

This count excludes the program equations, computation of ranks and
construction of such terms as ranked meet. The completed indices do
permit conversions by arbitrary semantic equalities. The reduction
alone therefore does not yet give an executable database theory or a
bound on the space needed by a proof.

```sh
lake build Hstar.Oracle.FreshCalculus
lake env leanchecker Hstar.Oracle.FreshCalculus
lake test
```

The [program algebra](sequent-algebra.md) tightens the count to sixteen
and lists the equations actually used by the translation.
