# Compiling a dependent comparison to one equation

A generated context and a testable result suffice to replace a typed
comparison by one native equation, in either direction. This is a result
about **derivations**. It uses the same [family equality](family-equality.md)
as before. The long logical encoding drops out of the conclusion.

## The two roles of a type

Write `[x,y]` for a Church pair and `I` for identity. At environment
`e`, a family relates two values `x,y`. There are two useful interfaces.

* A **generator** consists of three programs `p,l,r`. It enumerates
  exactly the related pairs as `l [i,e], r [i,e]` for challenges `i`
  passing the gate `p [i,e] = I`. An unsuccessful gate must act as a
  constant. A context generator takes `i` alone.
* An **equation test** consists of programs `t,u` with equal outputs on
  `[[x,y],e]` exactly when the values are related at `e`.

Each interface defines a relation. Formation as a type still requires
symmetry, transitivity and invariance in the context. The compiler works
even for raw relations. It needs neither a decision procedure for type
formation nor a canonical representative of each class.

For open programs `f,h`, the equation compares the following expression
with the same expression using `u` in place of `t`, as functions of `i`.

```
p i (t [[f (l i), h (r i)], l i])
```

[FamilyLowering](../Hstar/Oracle/FamilyLowering.lean) proves the exact
equivalence `Presentation.lower`. The **same** challenge flows to both
inputs. Two independent challenges would compare unrelated environments.
The outer equation uses the existing universal equation export rule.

## The recursive compiler

[FamilyScheme](../Hstar/Oracle/FamilyScheme.lean) compiles equations,
dependent functions with generated inputs, dependent pairs, equality
propositions and substitution. A pair needs both tests, with the second
indexed by the left first component. Function equality hides a fresh
challenge under abstraction, requiring extensionality in the background.
[FamilyCodes](../Hstar/Oracle/FamilyCodes.lean) proves each operation.
A raw equality test can read any part of the input including the index.

[FamilyGate](../Hstar/Oracle/FamilyGate.lean) certifies the core and its
two wiring equations plus extensionality and one mask law. The mask law
says `p ≤ B ∘ p` implies that every output of `p` acts as identity or a
constant, where `B` is composition, `∘` composes functions, and `≤` is
information order. It follows in the completion from the
[composition characterization](composition-test.md). We assume the
law explicitly in this basis. An always-passing gate `K I` needs no
such law, where `K` returns its first argument.

[FamilyBridge](../Hstar/Oracle/FamilyBridge.lean) proves
`Scheme.conservative`. For any fixed ready scheme and gated context,
both directions as two-variable shortcuts can be eliminated from any
future extension of the specified basis. This gives no guarantee that
the equation is small or that its intermediate terms occur in a finite
database. In particular the test for a nested function builds several
pairs and projections under a binder.

Run `lake build Hstar.Oracle.FamilyGate Hstar.Oracle.FamilyBridge`.
