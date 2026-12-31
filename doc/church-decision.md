# Deciding order on closed constructor data

[Extraction](church-extraction.md) decides equality and both signs
of program order for closed terms derived at the same Church type.
If the trees match, the Horn theory proves ordinary equality. Otherwise
it proves both negative comparisons. This is an antichain result for a
family of compiled programs indexed by arbitrary finite signatures.

## Using ordered models

A single choice of constructors witnesses all comparisons for a fixed
signature. Use pairs of `BOT` and `TOP` in opposite orders for the two
tags. Pair projections are monotone, and `TOP` cannot be below `BOT`.
Hence comparing tagged trees forces identical shapes and labels.
The arities tell the constructor programs how many arguments to
collect before returning the tagged record. This proof works in every
interpretation of the [restriction theory](restriction-principle.md).
The native order bridges then export the negative facts.

In `Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Separation`,
`necessary` proves order reflection in every such interpretation.
`decide_native` turns either answer of the executable Boolean comparison
`same` into provability. For certified extensions, `order_iff`,
`equality_iff` and `negative_iff` establish the converses by soundness.
This decides target comparisons given source typing derivations.
It does not decide source typing or arbitrary program comparisons.

```sh
lake build Hstar.Oracle.ChurchDecision
lake env leanchecker Hstar.Oracle.ChurchAntichain Hstar.Oracle.ChurchOrder Hstar.Oracle.ChurchDecision
```

## Four rules for the negative case

There is a direct operational proof. `Path.bohm` gives a computable
list of arguments separating any two different trees to **any** requested
outputs by raw `S` and `K` reduction. The type argument is identity.
Each constructor builds a record from pairs and the two selectors
`K` and `K I`, with `I` the identity. Follow one differing branch by
supplying projections as successive arguments. Swap the two selectors
if necessary. Finish with the desired output programs. The same list
is applied to both inputs.

This uses a first difference between the extracted trees. It need not
visit the whole tree when distinguishing two values. Finding the
difference with the present implementation does require extraction.

`Work.Spine.rules` consists of exactly these background laws.

```text
S f g x = f x (g x)
K x y = x
f ≤ g implies f x ≤ g x
TOP is not below BOT
```

In `Path.negative`, choose outputs `TOP` and `BOT`. The reductions give
equations, and contraposition of application monotonicity removes the
arguments one by one. No universe or logical predicate need occur in
the rule list. Both three-variable rules are ordinary background
computation and monotonicity. The proof assumes the usual equality
congruence and signed inference of `Work.Proves`. This says nothing
about availability of all intermediate applications in a finite graph.

See [ChurchPath](../Hstar/Oracle/ChurchPath.lean),
[ChurchProbe](../Hstar/Oracle/ChurchProbe.lean),
[SpineOrder](../Hstar/Oracle/SpineOrder.lean) and
[ChurchSpine](../Hstar/Oracle/ChurchSpine.lean).

## Equality without the logical rules

The same-tree case needs extensionality in the present argument.
`Background.universal` proves equality in every extensional combinatory
algebra, using no order axioms. Apply this to the existing algebra of
open expressions modulo equality with fresh probes. The established
compilation of those equations gives `Background.equality` over
`Work.Direct.equations` alone. Thus `Background.decide` covers both
outcomes in a certified bundle containing only background laws.
See [ChurchBackground](../Hstar/Oracle/ChurchBackground.lean).
The proof that arbitrary typed terms have trees is still done in Lean.
The small background theory is sufficient for the resulting instances.
