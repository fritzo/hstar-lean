# A stronger equality for source programs

Every closed [source term](dependent-transfer.md) of type
`(r : Codes) → El r → El r` compiles to the program `K I`. Here `K`
forms constants and `I` is identity. The resulting equality holds on
every input. It is provable as an ordinary equality by the same Horn
theory. In contrast the [target typing judgment](polymorphic-order.md)
admits a program that always returns the least member when given a
member.

## Varying the meaning of a code

Use the same program for every interpretation. Give the universe's own
code the equality relation on all programs. For each other code,
independently choose any partial equivalence relation, meaning a
symmetric and transitive relation. This is a second interpretation
used to analyze the source grammar. In particular an arbitrary value
can now serve as a code. Such a freedom would require fresh justification
if we added primitives that inspect codes.

`Catalog.sound` checks every source rule with this choice left open.
The proof needs eight equational laws `Actions` on the program algebra.
They hold in every interpretation used by the translation. They also
hold in products, which allows relating executions on different inputs
or even in different algebras. The latter fact concerns the eight
laws alone.

## Using information order

Fix a value `x` and interpret every other code by the singleton relation
on `x`. The universe code acts by precomposition with the observer
classifier. It fixes both constant extremes and hence is distinct from
both. At either extreme supplied as the type argument the output on
`x` must be `x`. By monotonicity the answer at every intermediate
type argument is trapped between these two identical answers.
Extensionality removes both arguments.

The proof uses no assumption that all these external relations have
program names. Requiring only the original target type loses this
argument. The syntax imposes extra constraints because the same proof
must survive changing the meaning of a code.

See `Catalog.sound`, `extremes`, `point`, `open_identity` and
`identity` in
`Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric`.

```sh
lake build Hstar.Oracle.PolymorphicIdentity
lake env leanchecker Hstar.Oracle.VariableSoundness Hstar.Oracle.PolymorphicIdentity
```
