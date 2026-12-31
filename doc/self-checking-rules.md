# Checking the signed rules with their own programs

A finite signed Horn theory containing the [nine computation rules](quoted-search.md)
can express its own derivability by one negative order judgment. For a
sound theory, that judgment and the original fact have exactly the same
deductions in the sense below. This is a theorem about finite proofs.
It gives no general rule for inferring a statement from a claim of truth.

## Two instances and the general theorem

[Native.checks_itself](../Hstar/KernelRun/Reflection.lean) specializes to the
nine rules alone. [Native.checks_arithmetic](../Hstar/KernelRun/Reflection.lean)
adds the annihilator core for second-order arithmetic, with either setting
of the projection flag. Both are exact for *every* signed ground claim.
The second instance uses the original core, before the engineering
shortcuts in the larger working menu.

For precision, let `L` be any finite list of first-order program rules.
Write `base L` for their ordinary signed interpretation, `p` for a claim
and `B` for any sound checking theory containing the nine rules. A
claim is an equation, either sign of order, or either sign of any of
the six unary predicates in [Work.Claim](../Hstar/Oracle/WorkFacts.lean).
The following are equivalent by [Native.reflect, search and replay](../Hstar/KernelRun/Reflection.lean).

* `base L` derives `p`.
* `B` derives `lookup L p`, testing membership in a single archive.
* `B` derives `query L p`, running a search specialized to that claim.
* For some finite certificate `w`, `B` derives `check L p w`.

Each of the last three is just `NLESS program BOT`, where `BOT` means
divergence and `NLESS` negates information order. The program uses only
substitution (`S`), constant formation (`K`), join (`J`) and application.
No new relation, discontinuous operation or completed oracle is needed.

The checking theory needs soundness. The theory under examination
can even be inconsistent. The nine rules can verify deductions of a
much stronger theory because the result means *there is a deduction*.
Export back to a native claim in the checking theory requires a further
argument, for example inclusion of the source rules. There is no
inference here that the nine rules prove every arithmetic theorem in
the original arithmetic interpretation.

## What the checker does

[Horn.checker](../Hstar/KernelRun/Compiler.lean) is a finite tree machine.
An instruction supplies a rule number and a shared substitution.
Pop the current goal, compare it structurally with the instantiated
conclusion and push the instantiated premises. Finish only with an
empty stack and empty certificate. Default projections on malformed
trees give total substitutions. No assumption about well-formed
certificates enters [soundness](../Hstar/KernelRun/Compiler.lean).

[Horn.complete](../Hstar/KernelRun/Compiler.lean) builds certificates for
all derivations. [Horn.model](../Hstar/KernelRun/Compiler.lean) identifies
the compiled program with the exact join of all derived trees, using
[proof erasure](quoted-search.md#the-whole-archive). This also works for arbitrary
finite lists of tree rules outside the signed fragment.

[Native.has_iff](../Hstar/KernelRun/Reflection.lean) connects the tree
machine to the actual inductive deduction relation. Eighteen structural
rules implement equational logic and transport. The compiler adds
the forward orientation and each permitted contrapositive. If several
premises become the same fact under a substitution, a reverse step may
discharge *all* those occurrences. Two [auxiliary clauses](../Hstar/KernelRun/Atoms.lean)
implement “this is the discharged fact or it has a proof”. Equality has
no negative partner. There is no closed-world negation.

## Acceleration and limits

[Native.install](../Hstar/KernelRun/Reflection.lean) turns successful
lookup into a conservative ground shortcut. Adding it preserves all
consequences, including signed ones, even after arbitrary future rules
are added. The proof eliminates each use of the shortcut. This is
stronger than showing that the shortcut holds in the intended model.

```sh
lake build Hstar.KernelRun.Uniform Hstar.KernelRun.Erasure Hstar.KernelRun.Monotonicity
lake env lean scripts/host_rules.lean
```

The script executes the tree machine for the nine rules, with 32 tree
clauses after expansion. It checks identity applied to join and a
failure of order between two constant functions using contraposition.
Their certificate trees occupy 189 and 3,137 bits in preorder. Seven
altered requests are rejected. These are syntax measurements and
machine tests. They give no saturation or database performance estimate.

## Exporting actual Lean equations

[The exporter](../scripts/host_rules.lean) checks two different claims.
First, the original Lean theorem establishes the rule on all completed
arguments. Second, an independent argument shows when adding that rule
to a given signed theory preserves its deductions. Only the second
argument justifies using Lean as a proof optimizer for that theory.

`export_rule` takes a monomorphic theorem and a list of definitions to
unfold. It [replays a reduced statement and proof](kernel-quotation.md#when-can-a-definition-disappear),
then reads program parameters followed by premises and one conclusion.
It recognizes application, embedded finite terms, equality and either
sign of order. The kernel checks the original theorem at the reconstructed
meaning of the whole clause. All occurrences of a parameter share one
assignment. The definition of the rule is independent of that proof.

The table counts certificate instructions for the same left-to-right
search with the nine computation rules alone and with earlier equations
available in table order. The last column counts bits in the latter
certificate tree. All theorem names are relative to `Completion`.

| Theorem | Nine rules | With earlier rules | Bits |
| --- | ---: | ---: | ---: |
| `comp_apply` | 503 | 503 | 112,159 |
| `tran_apply` | 507 | 507 | 119,641 |
| `copy_apply` | 117 | 117 | 15,659 |
| `Horn.pair_at` | 507 | 507 | 117,329 |
| `identity_apply` | 3 | 3 | 203 |
| `Cut.OpenModel.hd_pair` | 889 | 9 | 3,799 |
| `Cut.OpenModel.tl_pair` | 887 | 13 | 4,257 |
| `Cut.OpenModel.push_at` | unresolved | 5 | 3,833 |

For example, projecting the first component uses argument exchange,
identity, the pair equation and constant application. Distributing
application into a pair uses substitution and composition. The direct
search for the last row failed to reach the target within its strategy
and 128-step bound. The shorter certificates assume the earlier rules
are already available. These are marginal proof costs. They exclude the
cost of proving dependencies and do not predict saturation time.

`Export.all_safe` checks the series by kernel reduction. [Native.admit_series](../Hstar/KernelRun/Erasure.lean)
allows each proof to cite earlier entries. `admit_member` then permits
installing even a single entry on its own. A spelling of composition
with local definitions produces the identical rule and reuses its
certificate. Tests reject a certificate for the wrong goal and one
with missing dependencies.

## How far may we identify rules?

The answer depends on what clients observe. [Erasure.lean](../Hstar/KernelRun/Erasure.lean)
gives three precise tests.

* **Ground syntax.** Fix the parameter slots and premise order. Fold
  each closed application subtree into one constant. By `Law.compact_iff`
  two results coincide exactly when every ground substitution produces
  the same literal rule. Two substitutions suffice for the proof. In one
  all parameters are the same primitive. In the other each is a different
  marked application. Closed parts stay fixed.
* **Signed deductions.** Fix a background theory and allow all future
  extensions. By `interchangeable_iff`, two bundles give the same answers
  exactly when each derives all orientations of the other from their
  respective premises. By `probes_iff`, any difference between finite
  presentations can be witnessed with just finitely many extra ground
  hypotheses and a goal. Each side of this comparison is one `NLESS`
  question in the nine rules. This does not decide failure of derivability.
* **Provably equal replacements.** Apply a single map to the ground
  terms of each literal after instantiation. Assume the background proves
  every term equal to its representative. By `Rewrite.preserve`, all old
  deductions survive. By `Rewrite.safe_iff`, the only extra checks needed
  are reverse steps where distinct premises merge. For each such step,
  prove the reversed conclusion in the old theory with the entire merged
  group discharged. This test is necessary and sufficient.

For the last point, write `TOP` for the greatest program and `STRICT f`
for `f BOT = BOT`. Consider the rule

```text
STRICT TOP, STRICT (I TOP)  implies  LESS TOP BOT
```

Both spellings are sound because the first premise is false.
The nine rules prove `I TOP = TOP` and `NLESS TOP BOT`. Replacing
`I TOP` by `TOP` permits discharging both strictness premises at once
and deriving `NSTRICT TOP`, the negation of strictness. In the original
theory a reverse step still needs the other strictness fact. Neither
sign has a first derivation. See `Collision.sound` and `Collision.distinct`.
This example depends on the formal calculus's syntactic duplicate test.
An implementation that identifies premises by equivalence class may
already contract them.

### When can a proof forget an intermediate fact?

Two consecutive rules can be combined freely when their external
premises stay disjoint and the intermediate fact has an opposite.
Write `A` and `B` for lists of premises, `m` for the intermediate
fact and `z` for the final conclusion.

```text
A implies m       m, B implies z       proposed shortcut A, B implies z
```

[`Cut.conservative_iff`](../Hstar/KernelRun/Erasure.lean) gives the
exact condition. For each shared parameter assignment, check only
reversible premises common to both lists. For each such premise `p`,
derive its opposite from the opposite of `z` and all premises other
than `p`. Equality as the intermediate fact is outside this result
because equality has no signed opposite.

If `p` occurs only in `A`, reverse the second step to refute `m`,
then reverse the first. If it occurs only in `B`, first prove `m`
and reverse the second step. If it occurs in both, neither argument
works automatically. The [strictness example](../Hstar/Oracle/WorkContraction.lean)
exhibits this difficulty. Distinct schematic premises may coincide
after substitution, so inspecting the two source lists alone can miss it.

## Signed order exports

A useful rule can be a genuine strengthening of one basis and a
conservative shortcut over another. [Monotonicity.lean](../Hstar/KernelRun/Monotonicity.lean)
checks both judgments for `Completion.app_mono`.

* The nine rules alone suffice for `Export.separatePoint` below.
  They do not suffice for simultaneous monotonicity of application.
  In the countermodel for `Argument.changes`, join always returns
  `TOP` and order means equality or having `TOP` on the right.
  Application preserves that order in function position. In argument
  position the function sending `x` to `fun f => f x` separates
  `BOT` and `TOP` into incomparable results.
* Add reflexivity, transitivity and monotonicity in argument position.
  `Argument.certified` checks this basis in the intended model.
  `Argument.conservative` proves the simultaneous monotonicity rule
  for **every finite application expression** eliminable over it.
  If several inputs carry the comparison being discharged, abstract all
  of them together. Use transitivity for the other inputs, then reverse
  argument monotonicity once. This handles even repeated premises.

`Export.byContext` guesses the common expression from the lower endpoint.
The kernel must match the entire rule, including signs, premises and upper
endpoint. Both `Completion.app_mono` and `Completion.comp_mono` pass.
So does `Export.repeatOrder`, where each side uses a local binding to
compute a self-application and then applies that result to itself.
This method eliminates a family of rules directly. It does not require
a proof stream for each expression or translate arbitrary Lean proofs.

The script prints axiom dependencies. The meaning proof for composition
uses classical choice, propositional extensionality and quotient soundness.
The audited elimination proofs use only the latter two. These dependencies
give no lower bound on the strength of any other proof.

### An open export

[`Completion.top_le_of_top_le_comp`](../Hstar/Oracle/CompletedOrder.lean)
is a useful next test. If the composition of `f` with `g` is at least
`TOP` and `g BOT` is at most `BOT`, conclude `TOP` is below `f`.
The direct export stops at the embedded greatest behavior. The parser
expects the denotation of a finite term. A separate checked experiment
recovered the meaning proof by restating the endpoints with `Term.top`
and `Term.bottom`, then rewriting with `Behavior.denote_top` and
`Behavior.denote_bottom`. Automating this conversion and discharging
the signed rule over an explicit basis remain open. In particular, the
source proof uses `top_of_bot`, which is absent from the twelve rules.

The two premises also give a small test for the difference between
syntax and observation. As finite terms, `TOP` ends in an application
to `J`, whereas `g BOT` ends in an application to `BOT`. No assignment
can make the premises literally identical. In the completion take
`f = BOT` and `g = TOP`. Then `g BOT = TOP` and the composition is
`BOT`, so both premises become the same false comparison. Thus even
this example requires specifying which equality governs discharge.

## Rules with parameters

A proof for a list of ground instances would cover only that list.
[Plan.instantiate](../Hstar/KernelRun/Accelerate.lean) uses fresh formal
parameters, which can be interpreted by any simultaneous assignment
of closed programs. This generalization works because every operation
of the signed proof checker preserves the
interpretation, including equality and the helper for repeated premises.
No semantic completeness assumption is required.

For a forward orientation, add each premise as a temporary fact.
For a reverse orientation, assume the opposite of the conclusion.
Every premise can be used in the helper relation that allows an
exception for the discharged fact. This is enough for soundness. It
can be stricter than an optimal certificate search, since the helper
alone does not assert a distinct premise unconditionally.

### What acceleration guarantees

[Law.accelerate](../Hstar/KernelRun/Accelerate.lean) eliminates uses of
the added rule in all deductions. [Native.program_iff](../Hstar/KernelRun/Accelerate.lean)
equates existence of the proof streams with derivability of finitely
many ordinary program tests. [Horn.checked](../Hstar/KernelRun/Compiler.lean)
replaces the machine's traversal of equality tasks by a direct tree
comparison and preserves acceptance on every input.

[Two examples](../Hstar/KernelRun/Accelerate.lean) are checked by
kernel reduction. Write `I` for identity and `NLESS` for negated program
order. The base is the nine computation rules.

* `I x = x` uses three instructions, transitivity followed by the
  substitution and constant equations.
* `NLESS (f x) (g x)` implies `NLESS f g`. Its reverse orientation
  is monotonicity in function position. Supplying only the forward
  certificate fails validation.

These tests give a sufficient condition for conservative installation,
without claiming that every conservative extension has these finite
parameter proofs. They say nothing about how quickly a finite engine
will find the streams.

```sh
lake env leanchecker Hstar.KernelRun.Erasure Hstar.KernelRun.Monotonicity
```
