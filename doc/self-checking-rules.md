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
lake build Hstar.KernelRun.Uniform Hstar.KernelRun.Accelerate
lake env lean scripts/host_rules.lean
```

The script executes the tree machine for the nine rules, with 32 tree
clauses after expansion. It checks identity applied to join and a
failure of order between two constant functions using contraposition.
Their certificate trees occupy 189 and 3,137 bits in preorder. Seven
altered requests are rejected. These are syntax measurements and
machine tests. They give no saturation or database performance estimate.

## Exporting actual Lean equations

[The replay script](../scripts/host_rules.lean) checks two claims for
each export. The original Lean theorem proves the proposed equation
on all completed arguments. A separate proof shows that installing the
equation on finite programs preserves every signed deduction, even
alongside arbitrary future rules. Run the same command above.

| Source theorem on completed programs | Equation | Proof instructions | Certificate bits |
| --- | --- | ---: | ---: |
| `Completion.comp_apply` | `B f g x = f (g x)` | 503 | 112,159 |
| `Completion.tran_apply` | `C f g x = f x g` | 507 | 119,641 |
| `Completion.copy_apply` | `W f x = f x x` | 117 | 15,659 |

Here `B` composes functions, `C` exchanges arguments and `W` duplicates
one argument. The lower-case letters range over programs.

The elaborator `equation%` replays the [nameless quotation](kernel-quotation.md)
and reads the checked statement. It opens the binders and matches the
arguments to existing Horn rule slots. It handles unconditional
application equations with embedded constants and composition.
Lean checks the original proof against the reconstructed meaning
of each proposed rule. The elaborator has no authority to add rules.

The proof generator uses only the equation. It tries up to 128 reductions
by substitution and constant application, recording congruence and
transitivity. Lean's kernel checks the generated stream by reduction
of `Native.validate`. The three `Export` theorems ending in `_safe`
apply `Native.admit_rule`. The script also rejects the composition
certificate for exchange. Failure to generate a certificate leaves
derivability open. These are three independently re-proved consequences,
with no general transfer from Lean proofs to native consequences.

An axiom audit with `#print axioms` on the six `Export` theorems
shows a difference. The meaning proofs depend on `Classical.choice`,
propositional extensionality (`propext`) and quotient soundness
(`Quot.sound`). The conservativity proofs use just the last two.
The latter concern derivations on finite programs. This audit gives
no lower bound on the strength needed for the completed model.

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
lake build Hstar.KernelRun.Accelerate
lake env leanchecker Hstar.KernelRun.Accelerate
```
