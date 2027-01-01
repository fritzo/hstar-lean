# Literal functions and finite proof tests

We can erase a function's syntax entirely when its chosen calls
identify the required class. A separate [sampling method](#two-questions-four-possible-programs)
keeps only the answers to selected questions about any proof. Sampling
uses the host checker to compute those answers.

## Literal functions

[Cases](../Hstar/KernelQuote/Cases.lean) gives a direct compiler for
functions with a finite input type. A case program accepts a literal
argument and returns its branch by reduction. Branches may be arbitrary
programs, including quotations. Thus we can lower an input without
first lowering the rest of the theorem.

* `exists_iff` characterizes finite types by a single finite template
  capable of selecting **arbitrary independent** branches. Every input
  must occur in the template. This imposes no bound on what an individual
  program on an infinite type can compute.
* `pi` builds another case program for dependent functions with finite
  input and finite fibers. It calls the function at each input and
  branches on the answers. This works recursively at higher types.
  `piWith` allows any fixed implementation per function value.
  `canonicalize` compiles a program that recovers that implementation
  from any other one reducing correctly on the literal arguments.
* `restrict` uses the answers on the input literals to rebuild a table.
  Two restrictions are provably equal exactly when the corresponding
  calls are provably equal. The analogous laws hold for semantic equality
  and order. In a nontrivial extension of the four separation rules,
  `interchangeable` recovers actual Lean equality of the implemented
  functions. This concerns Lean values with correct implementations.
  Relating arbitrary quoted expressions requires separate proofs.

For example, represent the single value of `Unit` by identity `I`.
Both `I` and the constant function `K I` implement the identity on
that input. An untyped caller can distinguish them. Restricting to
`Unit` sends both to `K I`.

The [executable Boolean example](../scripts/kernel_quote.lean) uses
`K` and `K I` for true and false. A higher-order caller accepts the
short representatives. These counts measure applications in the raw
expanded program. They exclude the case analysis in callers and do
not measure saturation.

| Lean function on Booleans | Table | Chosen implementation | Applications |
| --- | ---: | --- | ---: |
| Identity or double negation | 11 | `I` | 2 |
| Conjunction with false | 14 | `K (K I)` | 4 |
| Disjunction with true | 8 | `K K` | 1 |
| Negation | 11 | Table | 11 |

## Which inputs can disappear?

A subtype can share its parent’s data literals. A function may still
need to remember which inputs are possible. [Cases.subtype](../Hstar/KernelQuote/Subtype.lean)
drops the predicate and its proof from each value. Its case tree fills
excluded branches with divergence (`BOT`). On the true-only Boolean
subtype, projection and constant true are equal. On all Booleans they
differ. Sharing both function representations across these types would
equate true and false (`cannot_share_both`).

Write `r(P)` for the restriction to predicate `P` on a finite case type.
The order of these programs is exactly implication of predicates
(`subtype_order`). This compares the entire untyped programs.
Applying two restrictions in succession computes intersection.
In any sound theory containing the four [separation rules](self-checking-rules.md),
we get both signs of inclusion.

* `subtype_inclusion` tests inclusion of `P` in `Q` by the single equation
  `r(P) (r(Q) (K I)) = r(P) (K I)`. Here `K I` returns identity.
* `subtype_negative` derives negative order between the restrictions
  exactly when some input belongs to `P` alone.

### Recovering inputs from an equality

Start instead with an equivalence on all tables over a finite input type.
Each input can have a different output type. Two sets of calls answer
different questions in [Exclusion](../Hstar/KernelRun/Exclusion.lean).

* **Needed to decode.** An input is needed if changing only that answer
  can change the class. A set of calls determines the class exactly when
  it includes all needed inputs (`minimal`). Change the omitted entries
  one by one. None of those changes can leave the class.
* **Safe to expose.** Retain a varying answer if every pair of equivalent
  tables agrees there. Constant answers carry no distinguishing information.
  Every retained call is needed. The converse can fail. To recover the
  parity of two Boolean answers we need both, yet either answer can change
  while parity stays fixed.

The sets coincide if equality survives every transformation that uses
the input and just its own answer. For if an identified change at an input
could cross a class boundary elsewhere, a transformation could reproduce
that change there and fix every other answer. This would break equality.
In fact this stability is equivalent to equality being exactly agreement
on retained calls (`pointwise_iff`). Compare the [general decoder](#when-do-the-calls-suffice).

### Compiling from evidence of exclusion

A compiler can erase a branch as soon as it finds a proof that the
branch is irrelevant. Pick two tables differing only there, when possible.
For a pointwise equivalence, any such pair suffices (`discarded`).
This test uses equality in the **source**. Failing to find a proof
never counts as a refutation.

Let `t x` converge exactly for excluded inputs `x`. Before tabulating an
implementation `f`, change its answer to `DIV (t x) ⊔ f x`. Here `⊔` is
nondeterministic join and `DIV` maps divergence to itself and any success
to maximal information (`TOP`). We use the nine computation rules plus
one certified two-variable law, `p ≰ BOT` implies `DIV p ⊔ y = TOP`.
On excluded branches both sides become `TOP`. On remaining branches
one can lift an equality under the common join without proving the test
diverges. The latter fact is only needed semantically to read the answer.

**Scope of `realizes_iff`.** Fix finite case representations for the input
and each output. Vary the source relation with a natural parameter. Require
one finite program that accepts any implementation reducing correctly on
retained calls. Equality of the resulting behaviors and equality proved
by the ten rules must each coincide with the source relation. This is
possible exactly for pointwise equivalences with semidecidable equality
in the parameter for every fixed table pair. Semidecidable means a search
can recognize every yes answer and need never terminate on a no answer.
The result holds in every sound finite extension of these rules.

### Which proofs can the compiler supply?

The distinction between computing a call and proving its equation is
essential. In [Domain](../Hstar/KernelRun/Domain.lean), the domain varies
with the parameter on a fixed finite input type. Conditions are per input.

| Uniform requirement | Exact condition |
| --- | --- |
| Implement the whole `BOT`-padded restriction semantically (`program_iff`) | Membership semidecidable |
| Preserve valid calls semantically and lift provable branch equations (`Exclusion.bounds_iff`) | Exclusion semidecidable |
| Also prove every valid call equation, allowing arbitrary padding (`calls_iff`) | Membership decidable |
| Implement `BOT` padding and preserve and reflect derivability of branch equations (`compiler_iff`) | Membership decidable |

The first two constructions give one closed program. The last two
characterize computable generation of finite terms. For the last two
any sound finite native theory containing the four separation rules
suffices. The second uses the ten rules. The lower bounds use enumeration
of actual Horn proofs without a size bound. Compare a table true at one
input alone with constant false. Their equality detects exclusion.
Proving the two calls when that input is present gives negative order
between the tables. Searching for both signs decides membership.

For example, admit true always and false just when a machine halts.
Even one fixed pair of functions, identity and constant true, yields
a true restricted equation missed by each sound finite native theory
(`missed`). The machine can depend on the theory and compiler. This
does not exhibit an untranslatable Lean proof.

### Proving a call from evidence

A compiler can wait for evidence of membership and leave other calls
unproved. Write `M` for existence of a membership proof at the disputed
input and `N` for existence of a refutation. These two searches may both
run forever. This avoids the decision procedure in `calls_iff`, which
needed a call proof at **every** unrefuted input.

On the source side, [refute and assemble](../Hstar/KernelRun/Membership.lean)
convert between an equality on a subtype and refutations at precisely
the arguments where the ambient functions differ. Only assembly needs
decidable equality of the two answers. These are Lean proof transformations.
A fixed signature, fuel and depth budget for replay need not be closed
under them. `Domain.equality` separately shows that a test finding the
specified refutations gives exactly this agreement relation, for both
program equality and provable equality, assuming literal answers on
unrefuted inputs.

Two alternatives extend the ten rules above by one law each.

* **Independent searches.** Let `p` search for membership and `q` for
  exclusion at one point. For strict `p`, meaning `p BOT = BOT`, the
  equation `p (DIV q) = BOT` expresses disjointness. Indeed every
  nonbottom program applied to `TOP` is nonbottom. Even `K BOT` is
  bottom in this model. [Membership.restore](../Hstar/KernelRun/Membership.lean)
  uses the equation and `NLESS p BOT` to derive `J (DIV q) = I`.
  One table equation covers all inputs. Proving it can require real
  consistency strength. Installing it preserves all existing-language
  deductions exactly when it was already derivable
  ([conservative_assume](../Hstar/Oracle/WorkConservation.lean)).
* **Joint search.** [JointSearch.answers](../Hstar/KernelRun/JointSearch.lean)
  runs both searches in [finite rounds](../Hstar/KernelRun/FiniteSearch.lean).
  On disjoint evidence it reduces to the literal program `BOT` for
  membership and identity `I` for exclusion. Without a witness it
  diverges. The only addition is the ground equation `J (DIV BOT) = I`.
  A membership proof now supplies the finite reduction needed for a call.
  Disjointness is a hypothesis of correctness outside the searched
  theory. `resolves_iff` shows it is necessary and sufficient. `self`
  discharges it for opposite claims in the eleven rules themselves.

### Preserving an unresolved question

A true call equation can remain unprovable. We can deliberately preserve
that gap, even under the full deduction relation of a fixed theory.

[GuardedEquality.pair_iff](../Hstar/KernelRun/GuardedEquality.lean) fixes
a sound finite native theory containing the nine computation rules.
For data with the project's tree quotation, one closed program can
represent two predicates exactly by **provable** equality to `BOT` and
**provable** non-inclusion in `BOT` if and only if the predicates are
disjoint and semidecidable on the quoted inputs. This works for the
original input, without a second copy of the source proof. It also
applies to pairs of disjoint replay requests, conditional on agreement
with the fixed kernel driver (`replay`).

The program constructs its own syntax. Alongside the refutation search,
it looks for a deduction of its own equality to `BOT`. If this deduction
won, the test would return identity and the deduction would be false.
Soundness rules that out. A membership proof can still win and reduce
the test to `BOT`. With neither proof, the test denotes bottom yet the
rules cannot prove it. `gap` instantiates both requests with the impossible
claim `NLESS BOT BOT`, producing a specific true equation whose addition
strictly strengthens the given theory. Changing the theory changes which
deductions the program needs to watch.

**What survives application?** In the eleven rules, use the shared
operation `fill z x = J (DIV z) x`, where `z` is a test. Watch a single
pattern of deductions, allowing arbitrary programs `c`, `x` and `y`.
[Mask.contextual](../Hstar/KernelRun/GuardedEquality.lean) proves

```text
provable NLESS (c (fill z x)) (c (fill z y))
    iff M and provable NLESS (c x) (c y).
```

A winning deduction of this form would make both arguments `TOP`,
so the same soundness argument applies even when the context duplicates
its argument. There is no requirement to decide membership or to install
the disjointness equation.

**One condition for many calls.** Let `A` be a finite case representation
and mark any block of inputs optional. The result type may depend on
the input. The [closed combinator](../Hstar/KernelRun/SubtypeCompiler.lean)
`Optional.restrict` uses `f` on the compulsory inputs. At every optional
input it calls the **same** masked function `fill z (A.restrict f)`.
The inner restriction makes equality on the finite domain sufficient
for equality of payloads. If the compulsory answers agree, the rest
of the table is a common program context for this one mask. Even a
comparison using several optional calls together must pass through it.

For example, always admit true and make false optional. Compare
projection and constant true in the [checked example](../scripts/kernel_quote.lean)
`Example.self`. These answers concern the restricted implementations.

| Evidence at false | Same behavior | Equality proved | Either direction of `NLESS` proved | Original answer at false proved |
| --- | --- | --- | --- | --- |
| Membership | No | No | Both | Yes |
| Exclusion | Yes | Yes | Neither | No |
| Neither | No | No | Neither | No |

For any two implementations reducing to their literals at **all**
ambient inputs, `Optional.equal` characterizes equality by refutations
at every differing input. `Optional.signed` characterizes non-inclusion
by a membership witness at some differing input. The script includes
a table returning a Boolean at one input and a function at the other.
It does not follow that every proof of inequality in an arbitrary
source logic supplies such a witness.

`Optional.calls` characterizes provability of a call returning its
literal answer by membership when the result type has two distinct
values. The script's `singletonTop` shows why some qualification is
needed. A singleton type can use `TOP` as its literal, so even an
excluded call can return the original answer. None of these theorems
handles a separate independent unknown predicate at every input.

**What if the theory changes?** Adding a true ground fact preserves
the use of a single program to recognize all theorems by convergence
exactly when the addition is conservative (`GuardedEquality.reuse_iff`).
Convergence is already recognized completely by the nine rules. In the
table example, sound extensions preserve exactly the old equalities
between fixed compiled programs (`Optional.stable`). A new exclusion
can require recompiling the restriction. Growing the search budget
under unchanged axioms does not change unbounded derivability.

**Cost.** These are existence and proof results. A search round bounds
both witness depth and machine steps. The number of trees through depth
zero is one. Each successor squares the count and adds one, reaching
210,066,388,901 at depth six. The compiled program can share subterms
and skip work on success. The raw search space still makes direct
replay a poor strategy. The [checked short compiler](kernel-quotation.md#which-questions-survive-a-merge)
can use supplied evidence instead.

The optional spelling audit counts ordinary syntactic applications
for the eleven rules. The two searches share the same verifier. The
self-referential version also watches `Mask.probe` and constructs its
own quotation. The last two rows exclude the pair of input goals.

| Program | Fully expanded | Distinct applications |
| --- | ---: | ---: |
| Boolean restriction with `S` standing in for the shared test | 1,114 | 86 |
| Ordinary verifier | 835,965 | 1,622 |
| Joint search engine before supplying the two initializers | 839,706 | 1,760 |
| Driver composed with the diagonal program | 1,484,321 | 2,069 |
| Same program applied to its quoted code | 670,543,541 | 8,651 |

Run `lake env lean --run scripts/kernel_quote.lean` after building
`Hstar.KernelRun.SubtypeCompiler` and `Hstar.Diffusion.LeafEdit`.
The script computes quotation sizes from shared subterms and checks
the method against direct expansion on five smaller inputs. These are
separate syntax counts before rewriting. They say nothing about how
many classes a saturated graph needs to find a proof.

## When do the calls suffice?

[Trials.recoverable](../Hstar/KernelRun/Trials.lean) connects this
compiler to the [general quotient](kernel-quotation.md#when-can-application-be-literal).
Choose finitely many valid arguments, possibly from an infinite type.
Consider all valid functions for which those applications are valid.
The table stores the **class** of each answer.

The full function class is recoverable from the table exactly when
agreement on the calls implies source equality. Necessity holds even
for an unrestricted decoder. Sufficiency uses one finite program.
Enumerate possible functions, retaining each one whose answers match
at every selected argument. All checks use the same candidate. The join
of the **classes** of the survivors is precisely the desired class.
This includes equivalent spellings on which a chosen call is ill typed.

`relabel_proved` replaces answer classes by a short implementation with
an adapter when each literal result names the right class. `restore_literal`
recovers the original behavior. `replace` preserves derivability of every
positive convergence test. The decoder can be expensive, and we do not
infer a Horn proof of the full decoder equation from semantic equality.

**Even testing every numeral can miss a distinction.** Consider the
total Boolean function reporting whether a machine has halted on input
zero within the given number of steps. [Boolean.missed](../Hstar/KernelQuote/Boolean.lean)
proves that any sound enumerable proof search for equality to constant
false misses some true instance. Otherwise nonhalting would be enumerable.

`off_domain` shows the consequence if equality of program behaviors
must imply provability. For some machine, all numeral calls agree yet
an argument outside the numeral image distinguishes the programs.
`probe_off_domain` obtains a related obstruction from a computable
translation and a sound positive test accepting the constant false
program. Neither theorem requires this distinction when only derivable
target equalities must reflect source proofs.

## Two questions, four possible programs

Fix two tests on closed programs. Use the first projection `K` for
success on the first test, and the second projection `K I` for success
on the second, where `I` is identity. Take their join for two successes
or divergence for none. The resulting order is exactly inclusion of the
answer sets. A new test distinguishing inputs with equal answers
cannot be recovered from those two bits. The full
[nameless program](kernel-quotation.md) remains available for re-testing.

## What is proved

Every fixed finite selection has an executable compiler. For each
successful question include the corresponding projection of the entire
argument list. To read a bit, supply identity at that position and
divergence elsewhere. The order is subset inclusion.

* [Table.kernel_sample](../Hstar/KernelQuote/Literal.lean) gives both
  directions of proof checking on a selected goal. `Table.sample_check`
  covers arbitrary surrounding frames. These results have **no**
  recursive enumerability premise. Sampling calls the kernel when making
  the literal, so this alone cannot replace the kernel.
* [Table.meaning and Table.proved](../Hstar/KernelQuote/Literal.lean)
  identify semantic and derivable equality with answer agreement for
  the same ordered selection. Equal answers produce exactly the same
  syntax. Unequal answers separate by application.
* [Table.permute](../Hstar/KernelQuote/Literal.lean) drops, repeats or
  reorders questions by application alone. `Table.shift` wraps a frame
  if the source selection contains the corresponding prefixed questions.

## Can the two selectors represent every classical Boolean?

**A computable compiler must sometimes lose the distinction between a
question and its negation if settled answers are literally the selectors.**
Consider the question “Does machine `c` return zero on input zero?” Compile
it and its negation separately to finite programs. Require only that a
return value of zero gives `K` and `K I`, respectively, and a return value
of one gives the reverse. [Boolean.collapse](../Hstar/KernelQuote/Boolean.lean)
proves there is a machine for which both translations denote `BOT`
(divergence). Even the single question must sometimes denote `BOT`
by `Boolean.forced_bottom`. This rules out the literal conditional law
`b K K = K` on all such translations.

The proof races two probes. By sequentiality, any program `b` other than
`BOT` converges on at least one of `b TOP BOT` and `b BOT TOP`, where
`TOP` is the greatest program. Each selector converges on just its own
side. A machine can observe its own translations and return the answer
contradicting the first successful probe. At a computability fixed point,
none of the four probes can succeed.

The collision matters even if the Horn calculus cannot prove it.
`Boolean.no_comparison` rules out any Boolean comparison acting on the
two behaviors. It would have to return true for a question compared
with itself and false for that question compared with its negation.
When both behaviors are `BOT`, those calls have identical inputs.

**A separate partial selector works.** Given an effectively enumerable
equivalence on finite trees and two inequivalent trees for truth and
falsehood, [Boolean.realize](../Hstar/KernelQuote/Boolean.lean) preserves
the equivalence exactly as program equality. The finite program
`selectorOf` reads the two distinguished trees from the equivalence
class. It returns `K`, `K I`, or `BOT` when neither tree occurs. The
original program still distinguishes unrelated unresolved questions.
This assumes the source equivalence and its enumerability. It does not
establish those hypotheses for a translation of the Lean kernel.

## Which operations survive erasure?

[Table.implements](../Hstar/KernelQuote/Selection.lean) gives a necessary
and sufficient condition for a new program to compute desired finite
program outputs from a literal. On all attainable inputs, inclusion of
answer sets must imply information order of outputs. `Table.transport`
specializes this to changing the selection. `Table.additional` specializes
it to a new success test `NLESS (f x) BOT`, meaning the result of applying
`f` to `x` does not lie below divergence.

The proof uses one representative of each attainable pattern.
[Table.emit](../Hstar/KernelQuote/Selection.lean) joins the outputs of
all representatives whose positive requirements hold. The current
pattern occurs and monotonicity bounds every other contribution. This
is an executable construction given a covering list. The existence
proof does not compute that list for an infinite input domain. Worst
case size is exponential in the number of selected questions.

## Allowing both operands to vary

[Signed comparisons](kernel-matrix.md) can recover any property
constant on the retained answer patterns. A negative comparison
between two monotone programs can detect a missing bit.
