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
