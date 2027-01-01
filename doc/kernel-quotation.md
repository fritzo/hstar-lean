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

## When can a definition disappear?

For an already checked theorem we can ask for another proof of the same
statement. This permits more erasure than exact replay. The
[rule exporter](../scripts/host_rules.lean) applies the following policy.

| Source component | What survives |
| --- | --- |
| Local definitions and applied lambdas | Substitute the value throughout the body, including under binders. Repeated occurrences share one argument. |
| Selected transparent definitions | Unfold the body at its universe arguments in the statement and proof. Reuse the ordinary quotation and replay path. |
| Other declarations, projections, universes and literals | Retain their ordinary interpretation under the fixed interface. An opaque theorem may justify an export. Its name cannot be selected for definition unfolding. |
| Remaining binders and applications | Quotation retains function binding. For supported clauses, each independent program input becomes one shared rule parameter. Application runs directly on programs. |
| Proof | Replay the transformed proof and check that the recovered type is definitionally equal to the original. The installed rule can forget the proof once it has a separate elimination argument. |

These are checks on individual declarations. Substitution before
checking an arbitrary input could hide a malformed unused binding.
An exporter for unchecked requests must still check the original.
There is no second serialization format. For example, a statement with
local bindings and the library composition theorem produce
[the very same rule](self-checking-rules.md#exporting-actual-lean-equations).
The finite rule contains no declaration identifiers. Source replay
still depends on the linked Lean environment.

## Stating the goal before finding a proof

Quote the type once with `interface g []`, where `g` is the proposed
theorem header. Later proofs may refer to additional declarations.
The linker binds newly discovered inputs on the outside, in reverse
order of discovery. Each additional input costs an old program `p`
exactly one application `K p`, where `K` ignores its next argument.

[replay_append](../Hstar/KernelQuote/Replay.lean) proves that appending
any batch of candidates preserves the old translations and every old
replay answer, including rejection. Wrap both programs as many times
as the input count increased. This keeps the previous terms as literal
subterms. It does not cover arbitrary permutations of dependencies or
changes to the kernel environment.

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

## When can application be literal?

[LeanEquality.cut](../Hstar/KernelRun/LeanEquality.lean) lets the compiler
choose any closed application outside a quoted block. A block uses the
existing nameless quotation. A selected application emits one ordinary
application of the translated children. A binder still belongs to a
block. `accepts` proves that every policy accepts exactly the expressions
the linker accepts. Linking alone says nothing about typing.

Fix a relation `R` on canonical expressions in this signature. Its domain
consists of terms related to themselves. Assume symmetry, transitivity,
valid parts of valid applications and the following substitution law.
If `f` and `g` are related, `x` and `y` are related, and **both** `f x`
and `g y` are valid, then the results are related. Extend `R` to pairs
of representations by rejecting malformed inputs. Assume a machine can
enumerate all related pairs.

[Action.literal_iff](../Hstar/KernelQuote/Action.lean) proves the
substitution law necessary and sufficient for literal application and
faithful semantic equality on the valid part of an enumerable partial
equivalence. Necessity follows by applying equality twice. The compiler
below proves sufficiency. We can leave behavior on invalid calls unspecified.

**[Theory.realize](../Hstar/KernelRun/LeanEquality.lean) identifies exactly
the pairs in `R`.** For two domain terms and independently chosen quotation
boundaries the following coincide.

* The source relates the terms.
* The target proves equality.
* The programs have equal behavior.
* The first program is below the second in the information order.

`Theory.maximal` explains the scope. If another representation can test
equality to each reference by convergence, then even semantic inclusion
there implies a derivable equality here. A positive test is a program
whose convergence certifies success. If only a smaller collection of
tests matters, larger identifications may be possible.

### What retains the missing information?

One [reserved argument](../Hstar/KernelQuote/Action.lean) reads an
entire equality class. Write `p x` for the join of all spellings related
to the tree `x`. The wrapper `pack` turns that class into a function.
Write `image x` for `pack p (p x)`. With `K` the first projection and
`I` identity, set `key = K (K (K (K I)))`. Then `image x key = p x`.
On a translated argument, the same function performs source application.
It ranges over representatives of both classes and forms the class of
the resulting application. Invalid pairs have empty classes. Every valid
pair gives the required class, including the original pair. This makes
application literal even when valid calls alone cannot determine equality.

An equality proof archive supplies `p` directly. Each entry has shape
`((x,y),proof)`. For an archive `a`, the compiler uses
`p x = a BOT K BOT (matcher x)`. The first two arguments discard proofs.
The next two select the right halves paired with `x`. Here `BOT` is
divergence and `matcher x` recognizes `x`.
`classes_at` and `controller` prove this construction from an exact archive
and from a binary machine recognizing the requests, respectively.
Alternatively `Action.from_checker` derives enumerability from a proof
checker. Neither route supplies an instance for all of Lean.

### Which rules are needed?

[Four Horn laws](../Hstar/KernelRun/Quotient.lean) suffice over the
[nine computation rules](quoted-search.md#the-nine-rules).
The following abbreviations add no predicates. `tree x` is the equation
`collect x = (fun k => k x)`, proved [exact](../Hstar/KernelQuote/TreeGuard.lean)
on the entire completion. `hit x y` means `NLESS (matcher y (p x)) BOT`,
a convergence test. `node` is the quoted binary constructor. Commas
mean conjunction and `⇒` means the premises imply the conclusion.

```text
                                      ⇒ tree K
tree x, tree y                        ⇒ tree (node x y)
tree x, tree y, hit x y               ⇒ image x = image y
tree x, tree y, hit x x, hit y y,
  hit (node x y) (node x y)           ⇒ (image x) (image y) = image (node x y)
```

`Theory.self` shows that the resulting theory can search for its own
deductions of translated equalities. The class construction and guards
may be expensive. Four laws give an existence bound on rule count.

## Which questions survive a merge?

[Checking and search](../Hstar/KernelQuote/Action.lean) require different
substitution laws. Start with an effectively enumerable judgment on
a goal and a proof. Restrict to valid representatives.

| Question | Exact condition for a positive test on classes |
| --- | --- |
| Does **this** proof check? | Changing the goal or proof independently within its class must preserve acceptance. The two quotients can differ (`checks_iff`). |
| Does **some** proof check? | Changing the goal must preserve existence of a proof (`finds_iff`). The proof itself can change. |

The construction tries alternatives within a class. Without the indicated
invariance, success may refer to a different request. `Theory.check` and
`Theory.search` apply these tests across independent quotation choices.
They assume a verifier of the judgment on all mixed spellings. Search
is relative to the available dependencies.

For example, Lean proves `True = (True ∧ True)` by propositional
extensionality. The [replay test](../scripts/kernel_quote.lean) accepts
`True.intro` for the first goal and rejects it for the second. Transport
with `Eq.mp` supplies a proof for the second. Thus even provable equality
can be too coarse for unchanged replay. The same test uses
`through`, which takes a proposition and a proof of it. Replacing
only the proposition in `through True True.intro` makes the application
ill typed. The kernel accepts the call with the transported argument.
This explains the two validity hypotheses. An untyped program that
accepts the original must behave the same after replacing its input
with an equal one. It cannot also diagnose this type error from those
inputs alone. Check validity before merging or retain a separate witness.
There is a precise issue even when both calls are valid. Lean's
heterogeneous equality (`HEq`) relates values across types. At fixed
universe levels, its preservation by arbitrary dependent application
is equivalent to the following principle. If two dependent function
types over the same domain are equal and inhabited, then their output
families are equal. [happ_iff](../Hstar/KernelQuote/Subtype.lean) proves
the equivalence. Whether to assume either side is a separate question.

For computational sharing we instead compare values **within a type**.
The [Boolean subtype example](../scripts/kernel_quote.lean) inspects
constructor applications and an explicit transport wrapper. It proposes
a bit and a proof that the original value projects to that bit. Kernel
replay checks this claim at the requested subtype before returning the
literal. The predicates constantly `True` and constantly `True ∧ True`
produce identical restriction syntax by computation. The kernel still
rejects an unchanged constructor at the other type, and rejects false
with a bogus proof of membership in the true-only subtype. This is
a checked example for those expression forms. It does not justify a
global congruence for arbitrary Lean expressions.

[SubtypeCompiler.extract](../Hstar/KernelRun/SubtypeCompiler.lean) also
tries a closed function from a Boolean subtype to Booleans. For each
input it computes the answer under a hypothetical membership proof or
uses a supplied refutation. The kernel checks one certificate relating
the original function to both answers. On this path `compare` constructs
and rechecks a Lean equality when the tables coincide. A symbolic branch
can prevent extraction until it is refuted. `lower` then falls back to
the existing nameless quotation when possible.

At fixed evidence, `exact` proves that syntax and provable equality of
the short programs identify exactly those tables agreeing off the
refuted inputs. Later refutations can change identity `I` to constant
true `K K`. Apply `update` to the old result (`update_run`) without
equating those two programs globally. These short programs can reveal
differences on inputs with unknown membership. If a client needs signed
evidence, use the [shared restriction](kernel-literals.md#preserving-an-unresolved-question).
The kernel validates individual certificates. We have no proof that the
expression recognizer succeeds on every representable function.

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
lake build Hstar.KernelRun.Uniform Hstar.KernelRun.Accelerate Hstar.Diffusion.LeafEdit
lake build Hstar.KernelRun.LeanEquality Hstar.KernelRun.Trials Hstar.KernelQuote.Boolean
lake build Hstar.KernelRun.SubtypeCompiler
lake env lean scripts/kernel_quote.lean
```

The script replays a polymorphic list proof and the proof of
`Native.checks_itself`. It checks binder renaming, distinguishes the
two projections, rejects malformed inputs and tests the machine
compiler separately on a two-state program. It also exercises application
cuts, proof transport, [short function literals](kernel-literals.md)
and [proof-controlled exclusion](kernel-literals.md#compiling-from-evidence-of-exclusion).

The transport uses a leaf for composition and carries quoted data trees
directly. The permissive reader for raw combinators is shared with the
signed checker. Always use `program.check` at the input boundary to
exclude alternate spellings. This replaces the old format. Regenerate
stored buffers from the source declarations. The example list request
shrank from 554,025 to 54,349 bits with the same input ordering.
Binding later imports on the outside reduced it to 52,757 bits.
This change targets reuse. The effect on distinct subterm counts can go
in either direction. Buffer size alone says little about saturation.
