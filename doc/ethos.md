# Programs as a foundation for mathematical discovery

We want a small, strong theory of programs that helps people discover
mathematics. We grow a body of deductions, study regularities and gaps,
seek proofs or counterexamples, and revise the axioms. **How much of
Lean's kernel can we replace with ordinary program equality and application
while retaining the ability to verify proofs and export useful laws?**

## Three goals

Choose experiments that connect compression to proof discovery.

1. **Seek the coarsest faithful representation.** Let many descriptions
   share one program. Specify which distinctions each use needs first.
2. **Find limits on erasure.** For each proposed identification, prove
   that substitution is safe or exhibit a context that breaks it. State
   exactly which representations and observations a counterexample rules out.
3. **Expand self-hosting.** Turn a useful Lean-proved shortcut into a
   deduction from the existing Horn rules. A Horn rule derives one
   conclusion from a conjunction of facts. If every use can be eliminated,
   adding the shortcut can speed discovery without increasing strength.

## What must a quotient preserve?

A quotient groups terms we agree to treat as interchangeable. Fix the
environment, allowed contexts and observations. The coarsest safe grouping
identifies terms that give the same answers in every such context.

| Fidelity | What must survive? | Where we stand |
| --- | --- | --- |
| Syntactic | Recover a canonical statement and proof for kernel replay. | [Nameless quotation](kernel-quotation.md) erases binder names, visibility and metadata. For checked declarations we can also [replay after substitution](kernel-quotation.md#when-can-a-definition-disappear) of local bindings and selected definitions. |
| Logical | Preserve and reflect what the source theory proves. | At fixed type, retaining all predicates permits exactly provable equality. [One comparison](kernel-literals.md#preserving-an-unresolved-question) can preserve both sides of a proof search, including gaps. [Literal application](kernel-quotation.md#when-can-application-be-literal) across the kernel remains open. |
| Observational | Preserve the answers that clients of the representation can obtain. | [Contextual order](quoted-search.md#contexts-and-finite-questions) handles positive tests under closed application. For signed rules, [mutual local derivability](self-checking-rules.md#how-far-may-we-identify-rules) exactly preserves all deductions under future extensions. |

The logical bound follows from asking “is this equal to the original
term?” Reflexivity gives one direction and equality substitution gives
the other. Fewer questions may permit more erasure. Replaying a particular
proof can require distinctions that theoremhood alone forgets.

**Keep proof checking separate from search.** Lean proves that `True`
equals `True ∧ True`. Its kernel rejects the unchanged proof `True.intro`
at the second goal. [A search](kernel-quotation.md#which-questions-survive-a-merge)
may share these goals if proofs can be transported. Use the original
quotation when replaying a particular input requires more information.
Even logically safe merges need [extra checks](self-checking-rules.md#how-far-may-we-identify-rules)
when coincident premises create new contrapositives in a signed rule.

## Strength and self-hosting

Keep semantic truth, existence of a deduction and discovery at a finite
budget separate. Our minimum strength target is full second-order
arithmetic. The [annihilator theory](working-theory.md) translates proofs
from our [formalized source calculus](source-arithmetic.md). Interpreting
[stronger set theories](program-foundations.md) addresses strength. We
still need a way to translate Lean proofs and recover native program facts.

[Finite signed Horn theories containing the nine computation rules](self-checking-rules.md)
can check their own deductions, assuming soundness. Signed facts include
positive and negative judgments.
The [exporter](self-checking-rules.md#exporting-actual-lean-equations)
checks completed program laws against Lean declarations and separately
certifies eight equations and a separation rule over the nine rules.
With three further [order rules](self-checking-rules.md#signed-order-exports)
we can eliminate simultaneous monotonicity for any application expression.
Full application monotonicity itself would strengthen the nine rules.
The [general kernel reduction](quoted-search.md#checked-boundary) still
requires agreement with Lean's external checker. A Lean proof of semantic
validity alone gives no certificate of conservativity.

## Design constraints

Prefer finite programs in the untyped calculus of substitution `S`,
constant formation `K`, join `J` and application (SKJ). Its observational
equality is called H*. The definable combinator `A` collects admissible
retraction pairs. Use `EQUAL` for equality, `LESS` for inclusion of
successful observations and `NLESS` for failure of inclusion. A comparison
can remain open in the Horn theory even when its semantic answer is fixed.

Prefer Scott-continuous operations, which are monotone and preserve
directed suprema. A directed family is nonempty and every pair has an
upper bound in the family. A constant from the [completion](completed-observations.md)
can supply continuous but noncomputable behavior. Explain how the rules
would expose its answers. Before proposing discontinuity or a new
noncomputable relation, seek a necessity proof and try changing the
representation. Never store a function as a binary relation. For new
many-to-many relations, check that the relation or its complement is
sparse and measure inference cost.

## What counts as progress?

Maximize useful discoveries at a fixed budget of equivalence classes.
An equivalence graph stores many ways to construct each class. Choose the
next class by the total probability of its descriptions under a learned
grammar. Saturate all available nodes and facts over the current classes
before growing again. Compare the first budget at which common goals
appear, intermediate classes, merges, time and memory. [Proof width](narrow-proofs.md)
and syntax size guide experiments. Full saturation tests their value.

**Current limit.** For [finite tables](kernel-literals.md#which-inputs-can-disappear)
stable under pointwise processing, we can compile equality by searching
for refutations. Proving every semantically valid call would force
decidability. Requiring evidence for calls changes the problem. On a
[finite dependent table](kernel-literals.md#preserving-an-unresolved-question)
one shared condition can govern a whole block of inputs. We preserve
equality and signed separation exactly, and also calls with nontrivial
result types. The construction searches for proofs about its own
output. It is expensive and tied to the target rule list.

**Next question.** How much of the proof search can we remove while
preserving the gaps? Start with one shared restriction and the short
[compiler outputs](kernel-quotation.md#which-questions-survive-a-merge).
Treat ordinary equations as candidates for acceleration. Check which
ones follow from the core and which silently decide an open question.
