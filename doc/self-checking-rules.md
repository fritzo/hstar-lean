# Checking the signed rules with their own programs

A finite signed Horn theory containing the [nine computation rules](quoted-search.md)
can express its own derivability by one negative order judgment. For a
sound theory, that judgment and the original fact have exactly the same
deductions in the sense below. This is a theorem about finite proofs.
It gives no general rule for inferring a statement from a claim of truth.

## Two instances and the general theorem

[Native.checks_itself](../Hstar/KernelRun/Hosting.lean) specializes to the
nine rules alone. [Native.checks_arithmetic](../Hstar/KernelRun/Hosting.lean)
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

[Horn.checker](../Hstar/KernelRun/Check.lean) is a finite tree machine.
An instruction supplies a rule number and a shared substitution.
Pop the current goal, compare it structurally with the instantiated
conclusion and push the instantiated premises. Finish only with an
empty stack and empty certificate. Default projections on malformed
trees give total substitutions. No assumption about well-formed
certificates enters [soundness](../Hstar/KernelRun/Stack.lean).

[Horn.complete](../Hstar/KernelRun/Compiler.lean) builds certificates for
all derivations. [Horn.model](../Hstar/KernelRun/Compiler.lean) identifies
the compiled program with the exact join of all derived trees, using
[proof erasure](theorem-archive.md). This also works for arbitrary
finite lists of tree rules outside the signed fragment.

[Native.has_iff](../Hstar/KernelRun/Program.lean) connects the tree
machine to the actual inductive deduction relation. Eighteen structural
rules implement equational logic and transport. The compiler adds
the forward orientation and each permitted contrapositive. If several
premises become the same fact under a substitution, a reverse step may
discharge *all* those occurrences. Two [auxiliary clauses](../Hstar/KernelRun/Except.lean)
implement “this is the discharged fact or it has a proof”. Equality has
no negative partner. There is no closed-world negation.

## Acceleration and limits

[Native.install](../Hstar/KernelRun/Reflection.lean) turns successful
lookup into a conservative ground shortcut. Adding it preserves all
consequences, including signed ones, even after arbitrary future rules
are added. The proof eliminates each use of the shortcut. This is
stronger than showing that the shortcut holds in the intended model.

```sh
lake build Hstar.KernelRun.Hosting
lake env lean scripts/host_rules.lean
```

The script executes the tree machine for the nine rules, with 32 tree
clauses after expansion. It checks identity applied to join and a
failure of order between two constant functions using contraposition.
Their certificate trees occupy 189 and 3,137 bits in preorder. Seven
altered requests are rejected. These are syntax measurements and
machine tests. They give no saturation or database performance estimate.
