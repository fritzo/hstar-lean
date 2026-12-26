# Discovering rules from stalled reductions

Which missing comparisons would change a reduction? Start with a retained
join. Deleting either branch suggests an inequality, even when *neither*
direction has a known proof. The surrounding computation supplies a way
to measure the value of answering it. Separately, a more expensive prover
can teach the reducer shortcuts for comparisons it already understands.

[An executable experiment](../scripts/discover.lean) tries both searches.
It also checks two counterexamples by hand in Lean. Reproduce it with

```sh
lake build Hstar.A.Prune Hstar.ContinuationPairs Hstar.A.Basis
lake env lean --run scripts/discover.lean
```

## What to conjecture

Use the [order under one A binder](a-scoped-order.md). A binds a retraction
r and section s with r composed with s below the identity. A callback X
reads this same pair throughout. Write R X for applying r to its result,
E X for applying s, C for lifting a constant, and + for binary join.
X ≼ Y compares the results while retaining the pair, so replacing X + Y
by Y is sound even inside an application. Comparing A X and A Y alone
would lose that guarantee.

1. Run one bottom-up sweep with comparison depth two. At each surviving
   join consider both choices of discarded branch X and survivor Y.
2. Keep paths in Y to every syntactically identical copy of X. Replace
   unrelated siblings with independent blanks. Skip Y with no such path.
   For example, `E(RX+_)` proposes X ≼ E (R X + Z) for arbitrary Z.
   The key records *all* occurrences, so `E(RX+X)` gets a separate bucket.
3. Rank these hypotheses blindly by counting nodes that would disappear
   if every matching deletion succeeded. Freeze the matches and skip
   descendants of discarded branches. This estimate misses new redexes.
   The simulator returns only a number and cannot authorize rewriting.
4. Independently try comparison depth seven. Group successes by key and
   replay each key from the original inputs. On a shallow miss a match
   permits deeper search. Each actual deletion requires a proof for that
   instance. This measures interactions with enclosing reductions.

## The highest bids were false

Training used all 2,128 ordered trees of size seven over the constant
combinator K, substitution combinator S, R, E and join, counting each leaf
or operation once. Savings count raw syntax nodes before abstraction,
including application nodes. The two size measures differ because a
binary join uses a constant and two applications.

| Proposed survivor | Matches | Projected nodes saved | Depth-seven successes |
|---|---:|---:|---:|
| E X | 188 | 784 | 0 |
| R X | 180 | 736 | 0 |

Search failure leaves the instances open. The following witnesses outside
the training grammar refute the **universal** proposals. Write I for
identity, BOT for the least behavior and TOP for the greatest.

* `Discovery.refuteEX` takes X = C I. By adjunction, X ≼ E X would
  give R X ≼ C I. Binding against a constant upper bound forces every
  admissible instance below I. Choose r taking a function f to f TOP
  and s = BOT. Then r I = TOP. Applying TOP and I to BOT separates them.
* `Discovery.refuteRX` takes X = E (C BOT). The proposed X ≼ R X and
  cancellation imply X ≼ C BOT. The admissible pair (BOT, TOP) gives TOP.

The constant upper bound matters. A failure at one pair alone need
not refute an arbitrary scoped comparison.

## Repair by looking for a premise

Generalize the first proposal to X ≼ E Y. Adjunction gives the exact
premise R X ≼ Y. Matching Y against a join containing R X discharges it
by join inclusion. This explains both `E(RX+_)` and `E(_+RX)`.
The hand-written `viaSection` tries the premise at depth two for any Y.
It handles more than these shapes. For example it also handles Y = R X.
The existing solver already knows adjunction. The change is where to
spend another comparison step.

Training found 36 deeper successes with a key, in nine buckets. Each
bucket alone saved 16 training nodes. Their individual savings on all
8,544 size-eight trees ranged from 48 to 80. These trees share subterms
with training. This is a size extrapolation test on synthetic syntax.

| One sweep | Training nodes left | Size-eight nodes left |
|---|---:|---:|
| Depth two | 21,192 | 100,184 |
| Also retry all nine keys | 21,048 | 99,592 |
| Instead retry the section premise | 21,112 | 99,848 |
| Depth three everywhere | 20,944 | 98,440 |
| Depth seven everywhere | 20,912 | 98,216 |

The nine keys recover 592 of the 1,968 extra nodes saved by deeper
search. Depth three recovers 1,744. A key requiring X inside Y misses
ordinary congruence, for example E U ≼ E (U + V) for callbacks U and V.
A useful next comparison would fix the number of attempted proof steps
and charge for matching. These counts say nothing about elapsed time.

## A larger experiment

The following extensions are proposals.

* **Mine conflicting reduction paths.** Compare reducing an open body
  before substitution with substituting first and reducing. Also try
  both orders of overlapping sound rewrites. Different residuals from
  the same input give an instance equality when both traces preserve
  equality in the same scope. Abstract differing subtrees consistently
  across both sides, reusing a variable for each repeated pair of
  subtrees. Retain the common binder and any side conditions. Try
  orienting the result toward fewer live binder occurrences, then fewer
  nodes. A generalized rule still needs proof. For one-sided traces
  a common upper bound alone gives no comparison.
* **Mine conditional rules.** Record successful proof trees as well as
  stuck comparisons. Cut a proof at different depths and use its leaves
  as premises of a Horn rule, an implication with one conclusion.
  For a failed proposal try separating the repeated variables as above,
  then enumerate small premises from the available comparisons.
  Reject circular premises and require actual firings on held-out goals.
  Try substitutions from outside the generator, including constant
  callbacks, extreme behaviors and callbacks reading the other field.
  A timeout never separates two terms.
* **Cross-check with a finite table.** For a hot comparison, query the
  scoped graphs. A table proof suggests a reducer shortcut. A reduction
  proof missing from the table suggests replaying its intermediate terms
  first. If that suffices, measure the cost of materializing those terms
  against adding the composed Horn rule. A miss on both sides is a
  candidate for mathematical work. Keep certified refutations as
  regression cases.
* **Price the unanswered questions.** Fork a run with one proposed
  comparison as a labeled assumption. Replay the enclosing type queries
  and count newly discharged goals, weighting by workload frequency.
  Record proof dependencies so removing a guess retracts every result
  relying solely on it. Try pairs of assumptions when two branches
  block the same goal. Report the smallest known sufficient assumption
  sets to the user. Keep this run separate from unconditional facts.
  Recompute marginal gains after selecting each rule to avoid double
  counting. Charge for extra table entries, matches and proof attempts.

A calibration test would hide adjunction from both engines, leave join
inclusion available, and ask whether the miner recovers a useful guarded
rule on fresh programs. Keep the full calculus for independent checking.
This would test rediscovery before interpreting a high score as evidence
for a new law.
