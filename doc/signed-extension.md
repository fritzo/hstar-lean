# Extending annihilator arithmetic

The [twelve-clause theory](two-variables.md) can coexist with any
combination of checked rule families. [Work.extend](../Hstar/Oracle/WorkExtension.lean)
proves the full [second-order arithmetic](source-arithmetic.md) lower
bound and truth of translated consequences at every assignment in each
such extension. The Boolean parameter selects the direct or reconstructed
first premise in the two projection rules. Names here are relative to
`Hstar.Observation.Completion.Reflection.Work`.

## Evidence

[WorkFacts](../Hstar/Oracle/WorkFacts.lean) interprets every ground claim
on finite programs in the completed observation model. Write application
by juxtaposition, `BOT` for the least behavior, `V` for the least closure
operator, and `≤` for observation order.

| Fact | Interpretation |
| --- | --- |
| `eq x y` | Program equality |
| `le x y`, `nle x y` | Order and failure of order |
| `proof z` | `z` pairs two formed propositions pointwise and the former entails the latter |
| `form p` | The output of `p` decodes as a proposition at every environment |
| `valid p` | `p` is formed and true at every environment |
| `strict x` | `x BOT = BOT` |
| `closure x` | `V x = x` |
| `unique x` | The least fixed point of `x` is its only fixed point |

Each unary tag has a positive and a negative reading. A negative fact
asserts the complement of the interpretation. An absent fact supplies
no evidence. In particular a refuted proof key may be malformed.
For a key whose two sides are formed, refutation exhibits failure at
some environment. Uniform failure at all environments is stronger.

## Feedback

`reference` checks every clause of the standalone arithmetic list
with arbitrary true inputs. This is needed for interleaving. A proof
of soundness just for complete histories from an empty database could
miss a rule with otherwise unreachable premises.

`Proves` permits applications of the original and extra rules in any
order, including equality congruence and replacement in every relation.
`Proves.contra` allows refuting a premise when the output is refuted
and all other premises are known. Its `Opposite` pairs are positive
and negative order, or both signs of the same unary predicate. Equality
has no negative partner in this interface. A deployment may use any
subset of these contrapositive plans. The original proof translation
uses only forward plans and equality reasoning.

A `Family` supplies a finite Horn clause for each substitution of finite
programs. The builders `ground`, `one` and `two` access zero, one and two
arguments. A `Bundle` is a list of families. `Certified.append` and
`Certified.sub` check combinations and deletions among the extra rules.
`Certified` establishes model validity. It alone does not establish
admissibility in the old theory. No finite carrier or completeness
assumption enters the argument.

```sh
lake build Hstar.Oracle.WorkExtension Hstar.Oracle.WorkSpelling
lake env leanchecker Hstar.Oracle.WorkFacts Hstar.Oracle.WorkExtension
```

## Selecting clauses

[WorkMenu](../Hstar/Oracle/WorkMenu.lean) pairs each rule list with
its soundness proof in a `Block`. Use `take` and `drop` to select
individual rows. [WorkPortfolio](../Hstar/Oracle/WorkPortfolio.lean)
defines `design base options`. Its theorem `guarantee` supplies both
directions at the top of this page for **any list** of such blocks
and each of the following choices of `Foundation`.

| Choice | Change from the reference |
| --- | --- |
| `reference` | None |
| `named` | [Replace selected keys by applications](named-keys.md) |
| `cancellation` | [Factor the separation rule](strict-cancellation.md) |
| `direct` | [Use sixteen clauses and separate formation](direct-formation.md) |
| `internal` | As for `direct`, omitting equality export |
| `cover` | As for `direct` with [factored comprehension](existential-keys.md) |

The guarantee is a lower bound and intended-model soundness.
Extensions can enable new consequences. Admissibility in the reference
deduction system is proved [separately](admissible-bridges.md) where known.
