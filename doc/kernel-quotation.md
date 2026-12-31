# A fully quoted baseline for Lean

Every expression, declaration and stored constant of the pinned Lean
version has an exact representation as a finite program. Distinct quotes
are provably incomparable by information order. The proof checker in
this first experiment is **Lean's host kernel**. The round trip alone
does not implement its checking algorithm in the program algebra.

## How far can the representation be compressed?

A fixed finite corpus admits a complete answer. The uniform problem
is still open. The following results use different interfaces.

| Interface | Result |
| --- | --- |
| [Original syntax](#what-survives-quotation) | Every difference is detectable by a program |
| [Checking and search](quoted-search.md) | Exact characterization by recursive enumerability, conditional for the host checker |
| [Arbitrary surrounding expressions](kernel-context.md) | Maximal compatible semantic order for positive tests |
| [Selected questions](kernel-literals.md) | Literal projections with exactly the intended provable equalities |
| [Both sides of a finite table](kernel-matrix.md) | Shortest separating sublists and an executable compiler for signed comparisons |

## What survives quotation

The input is Lean's own data, including proof bodies. The namespace is
`Hstar.KernelQuote`. The target language SKJ has substitution `S`,
constant formation `K`, nondeterministic join `J` and application.
The baseline needs only the deterministic part for data.

| Entry | Covered input |
| --- | --- |
| [expr](../Hstar/KernelQuote/Expression.lean) | All 12 expression constructors, including binder annotations, nondependent lets, projections and metavariables |
| [level](../Hstar/KernelQuote/Names.lean) | All six universe constructors, including parameters and metavariables |
| [metadata](../Hstar/KernelQuote/Metadata.lean) | Ordered entries and every value kind, including recursive syntax, positions and pre-resolution |
| [commands](../Hstar/KernelQuote/Declaration.lean) | Ordered lists of all seven declaration forms, including inductive blocks, quotient initialization and mutual definitions |
| [inventory](../Hstar/KernelQuote/Inventory.lean) | Lists of all eight stored constant variants, including generated constructors and recursors |

This includes syntactically representable data the kernel will reject.
A list of stored constants is a snapshot. It carries no authority to
install an environment. A declaration sequence may introduce axioms.
A proof submitted for a fixed theorem must not control that sequence.

## Why the baseline is deliberately fine

The [codec](../Hstar/KernelQuote/Codec.lean) uses binary trees with
Scott case analysis. A leaf returns its first argument. A node takes
two handlers and passes its children to the second one. Tags have
small unary numbers, payload integers use binary digits. At each entry
the expected input type fixes the grammar. The canonical decoder checks
the spelling again after parsing. `Codec.decode_iff` proves acceptance
exactly on the image of that encoder for **all** raw terms. There is
no cross-grammar disjointness assumption.

The stronger guarantee concerns reasoning about behavior.
[separate](../Hstar/KernelQuote/Probe.lean) supplies a common list of
arguments that sends two unequal trees to any two desired outputs.
Use the two computation laws for `S` and `K`, monotonicity in function
position, and failure of the greatest program to lie below the least.
Then [negative](../Hstar/KernelQuote/Separation.lean) proves either
negative comparison between different quotes. `collapse` proves that
deriving their equality would give **every** program equation, even
without assuming semantic soundness of an extension.

Consequently raw code equality is exactly structural identity within
a grammar. A change of binder name alone can separate quotes. A Lean
theorem asserting equality of two terms must have a separate judgment.
Equating their raw codes would be disastrous. To erase syntax one
must change the representation and its elimination rules together.

## What replay checks

[replay_iff](../Hstar/KernelQuote/Replay.lean) fixes a kernel environment,
resource budgets, fresh theorem name, universe parameters and goal type.
Only the proposed proof is read from the candidate term. The host calls
`Lean.Kernel.Environment.addDeclCore` on a theorem declaration. The
equivalence relates the result to the same kernel call on original
data. Resource failure also counts as rejection in this experiment.

```sh
lake build Hstar.KernelQuote.Inventory Hstar.KernelQuote.Replay Hstar.KernelQuote.Separation
lake env lean scripts/kernel_quote.lean
```

The smoke test replays a lambda proof and a polymorphic proof by list
induction under fresh names. It rejects a proof of a different theorem,
an invalid spelling and a reference to the fresh name. The examples run
in a preexisting environment. They test the interface, not independence
from every imported theorem.

## From syntax to deductions

[Quoted search](quoted-search.md) gives the exact condition for replacing
the host by one finite verifier, and a verified program that turns any
such verifier into proof search.
