# Erasing all proofs with two applications

For an archive `x` of accepted pairs, **`x BOT K` is the archive of
theorems**. Here `BOT` means divergence and `K` returns its first
argument. This erases entire proof bodies, including any number of
distinct proofs of the same statement.

## Representation

A row is the join of the quoted trees in a collection. A pair is one
tree node containing the header and the proof. The header retains the
name, universe parameters and exact type. Each node takes two arguments
and passes both children to the second argument. Application preserves
arbitrary joins in function position. Consequently one projection
computes the full existential image, even for an infinite archive.

| Operation | Exact result |
| --- | --- |
| `x BOT K` | All proved headers |
| `x BOT (match g)` | All proofs for header `g` |
| `match g (x BOT K)` | Success just when some proof checks for `g` |

Here `match g` is the finite structural test for that tree. It returns
identity on a hit, divergence on a miss. The second operation keeps the
correlation between both fields. Joining all the first fields and all
the second fields separately would permit spurious pairings.

## What exists

[Archive.theorem_iff](../Hstar/KernelRun/Theorems.lean) holds in the
completion for the actual host entry point, unconditionally.
[Archive.exact_index](../Hstar/KernelRun/Index.lean) constructs the
entire joined collection by one finite program from a recognizer returning
identity or divergence. It proves equality with the specified join.

[Archive.uniform_archive](../Hstar/KernelRun/Theorems.lean) combines
them under the [executable hypothesis](uniform-kernel.md). Both kinds
of lookup are then ordinary negative order deductions in the nine
rules. These results do not identify the semantics of an arbitrary Lean
type with its proof search result. Changing the permitted questions,
for example asking which constants a particular proof uses, may require
retaining the pairs.

```sh
lake build Hstar.KernelRun.Theorems
lake env leanchecker Hstar.KernelRun.Theorems
```
