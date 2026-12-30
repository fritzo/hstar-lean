# How strong is a native rule?

A single closed proof claim suffices to install a signed rule conservatively.
Its truth on completed arguments is already as hard to recognize as
well-foundedness of computable trees. These answer different questions.

## The compiler

[Law.certificate](../Hstar/Oracle/WorkRuleCompiler.lean) packages an entire
rule in the existing unary proof predicate. The input language has equality,
order, strictness and closure, including both signs except for equality.
Variables are natural numbers. There is no fixed arity bound.

* [WorkEnvironment](../Hstar/Oracle/WorkEnvironment.lean) packs all the
  variables into one right-nested pair. Application passes the **same**
  environment to each operand.
* [Atom.parts](../Hstar/Oracle/WorkOpenAtom.lean) reduces every literal to
  an equation with a sign. In particular, `x ≤ y` tests `x ⊔ y = y`, where
  `⊔` denotes join. Strictness tests that the least input goes to the least
  output. Closure tests that applying the closure constructor adds nothing.
* The antecedent is the conjunction of the premises, ending in truth.
  [Law.exact_meaning](../Hstar/Oracle/WorkRuleTruth.lean) identifies the
  truth of the resulting implication with validity at every assignment of
  completed programs. Only finitely many fields matter, so a finite tuple
  realizes every relevant assignment.
* Given an **internal derivation** of the certificate from a bundle containing
  the reference core and [eight bridges](conservative-learning.md),
  `Law.instantiate` specializes it to every finite substitution.
  `Law.conservative` proves that adding the rule preserves derivability
  in all further extensions, including the effects of signed contraposition
  in `Work.Proves`. This concerns unrestricted proofs. The shortcut may still
  change what can be derived on a fixed finite carrier.

A Lean proof of semantic validity leaves a proof obligation here.
One must still derive the certificate or show admissibility by another
route. Comparable consistency strength alone does not produce that proof.

## A sharp boundary for semantic validation

Completed validity has a coanalytic upper bound, usually written Π¹₁.
This means one universal quantifier over sequences of natural numbers
followed by a property using only number quantifiers.
[Native.upper](../Hstar/Oracle/WorkRuleUpper.lean) assumes a presentation
with primitive recursive listings of active premise indices, signs and
codes of the compiled operands. The sequence names the shared environment
by its finite observations. For a fixed sequence, comparison amounts
to checking observations.

Just **one order premise and one equality conclusion** reach the bound.
There are fixed finite programs `P` and `R` for which the following rules
are complete for the coanalytic predicates under primitive recursive
many-one reductions. Only the numeral `n` changes. Application associates
to the left and `BOT` is the least program.

```
P x ≤ R x
-----------
x n = BOT
```

[Native.accessibility](../Hstar/Oracle/WorkAccessibility.lean) reads
`x` as the set of numbers on which it returns `BOT`. Every set has
a completed name. The order premise says that whenever every child
of a node belongs to the set, the node belongs too. The conclusion
places the indicated root in the set. Quantifying over all such sets
is exactly accessibility of the root.
[Native.hard and Native.hard_certificate](../Hstar/Oracle/WorkRuleHard.lean)
fix a single computable graph and reduce every coanalytic predicate to
root accessibility. Finiteness of the programs gives no useful size estimate.

[Native.gap](../Hstar/Oracle/WorkCompletionGap.lean) proves the existence
of a rule that passes `Work.Certified` yet fails on completed programs.
Quantification over finite term substitutions in this example is
arithmetical, since terms and observations are countable and effectively
presented. A uniform equivalence would make the complete predicate
arithmetical. This is an existence proof, with no specific failing
index and no finding against any rule in the current portfolio.

`Native.incomplete` gives a corresponding limitation for any sound
arithmetical acceptance predicate on the hard family. This classifies
the **unbounded validation problem**. It gives no lower bound on the
axioms needed by a particular finite collection of proofs.

Names above omit the prefix
`Hstar.Observation.Completion.Reflection.Work.Signed`, and `Law`
is in `Native`. To replay the main declarations run

```sh
lake build Hstar.Oracle.WorkCompletionGap
lake env leanchecker Hstar.Oracle.WorkRuleCompiler Hstar.Oracle.WorkRuleTruth Hstar.Oracle.WorkCompletionGap
```
