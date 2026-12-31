# Nameless Lean theorems and proofs

The type and the proof are two closed combinator programs over one
fixed interface. A binder stores an actual function of its argument.
The program contains neither names nor variable indices. The linker on
the Lean side supplies the identity of external declarations, projections
and universe parameters. **Compare programs only under the same interface.**

## What is erased

[exact_erasure](../Hstar/KernelQuote/Replay.lean) characterizes equality
of program *syntax* on successful translations. Exactly three
distinctions disappear.

* Local binder names.
* Binder visibility, including the distinction between implicit and
  explicit arguments after elaboration.
* Metadata wrappers.

The canonical expression retains the let flag, literals, all universe
instantiations, projections, and which binder each occurrence refers to.
The theorem name and permitted universe parameters belong to the host
interface. The theorem's type uses the same translation as its proof.
Unknown dependencies, loose locals and unresolved metavariables cannot
be accepted by the translator as closed programs. A fixed context matters
even for a closed expression. Two different axioms cannot be identified
just because each happens to be the sole import of its own file.

## How much equality is safe?

[The four separation rules](../Hstar/KernelQuote/Frontier.lean) already
distinguish every pair of different canonical expressions. This holds
for the **live programs**, before any structural transport. Fix one
interface and require both translations to succeed.

* `separate_live` supplies a single list of arguments sending the two
  programs to any two chosen outputs by ordinary reduction. Project
  the differing field. At a binder, apply both functions to a shared
  argument. Distinct variables can be given distinct arguments.
* `live_order` says that one translation lies below the other in the
  completion exactly when the canonical expressions agree.
* `live_signed` gives the exact negative order judgment in every sound
  extension of the first four [convergence rules](quoted-search.md).
  `live_equality` needs only that some equation remains unprovable.

This protects a baseline with a precise erasure policy. It also rules
out getting more compression simply by adding sound equations. To erase
another distinction we must change the translation or restrict which
observations of its output are available. These results concern equality
of expressions after erasure, independent of Lean's propositional equality.

[Native.compareLive](../Hstar/KernelRun/Accelerate.lean) implements the
shortcut. It first verifies both program spellings against one signature.
On success, structural comparison returns an equation or a negative
order fact. `compareLive_safe` proves that caching the answer preserves
all deductions, including in future extensions of the nine rules.
This checks the representation alone. It cannot decide whether a Lean
type is inhabited or whether two terms are definitionally equal.

## How binding works

The [translator](../Hstar/KernelQuote/Expression.lean) uses higher-order
abstract syntax. A binder receives a body function, which takes a way
to lift earlier variables and a fresh argument. The representation of
that argument is private to the compiler. Only the host-side adapter
reads or rebuilds Lean's local positions.

The [abstraction pass](../Hstar/KernelQuote/Expression.lean) uses identity
(`I`), constant formation (`K`), composition (`B`), argument exchange
(`C`) and substitution (`S`). These are abbreviations in the original
language of `S`, `K`, join (`J`) and application. For instance the body
of the identity function becomes `I`. Its type and the fact that it is
a lambda are retained. A dependent function type uses the same binding
operation with a different constructor.

There are two ways to use the *same* program.

* Apply a body to a real argument. `beta` proves substitution for
  every argument in any combinatory algebra.
* Inspect the compiler's chosen spelling. `open_abstract` recovers
  the body. The wire format records only the application tree and
  combinator constants. `Transport.roundtrip` checks that transport.
  This structural inspection is confined to quoted code. Arbitrary
  program equality does not authorize changing the spelling under
  inspection.

## Boundary of the result

[roundtrip and replay_quoted](../Hstar/KernelQuote/Replay.lean) recover
the canonical expression and reduce checking to the kernel on those
canonical inputs. A sufficient readback budget is greater than the
structural size of the original expression. The host rechecks the
canonical spelling before submission. The result does not assert that
the original and canonical runs have identical time or resource behavior.
This interface handles theorem requests in a fixed kernel environment,
without installing declarations or taking an environment snapshot.

[Proof search](quoted-search.md) explains the remaining host agreement
hypothesis. [Self-checking rules](self-checking-rules.md) gives a fully
checked instance for signed deductions. For [finite selections](kernel-literals.md)
and [finite kernel tables](kernel-matrix.md), a smaller representation
can keep only the selected answers.

```sh
lake build Hstar.KernelRun.Uniform
lake env lean scripts/kernel_quote.lean
```

The script replays a polymorphic list proof and the proof of
`Native.checks_itself`. It checks binder renaming, distinguishes the
two projections, rejects malformed inputs and tests the machine
compiler separately on a two-state program.

The transport uses a leaf for composition and carries quoted data trees
directly. The permissive reader for raw combinators is shared with the
signed checker. Always use `program.check` at the input boundary to
exclude alternate spellings. This replaces the old format. Regenerate
stored buffers from the source declarations. The example list request
shrank from 554,025 to 54,349 bits with the same input ordering.
These counts measure the serialized buffer only.
