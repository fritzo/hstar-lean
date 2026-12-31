# From checked deductions to reusable Horn rules

A finite list of proof streams can justify adding a universally
quantified rule to a signed theory, even in the presence of arbitrary
future extensions. The proof checks each usable orientation separately.

## Why parameters matter

A proof for a list of ground instances would cover only that list.
[Plan.instantiate](../Hstar/KernelRun/Local.lean) uses fresh formal
parameters, which can be interpreted by any simultaneous assignment
of closed programs. This generalization works because every operation
of the [signed proof checker](self-checking-rules.md) preserves the
interpretation, including equality and the helper for repeated premises.
No semantic completeness assumption is required.

For a forward orientation, add each premise as a temporary fact.
For a reverse orientation, assume the opposite of the conclusion.
Every premise can be used in the helper relation that allows an
exception for the discharged fact. This is enough for soundness. It
can be stricter than an optimal certificate search, since the helper
alone does not assert a distinct premise unconditionally.

## What acceleration guarantees

[Law.accelerate](../Hstar/KernelRun/Accelerate.lean) eliminates uses of
the added rule in all deductions. [Native.program_iff](../Hstar/KernelRun/Certificates.lean)
equates existence of the proof streams with derivability of finitely
many ordinary program tests. [Horn.checked](../Hstar/KernelRun/Fast.lean)
replaces the machine's traversal of equality tasks by a direct tree
comparison and preserves acceptance on every input.

[Two examples](../Hstar/KernelRun/Shortcuts.lean) are checked by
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
lake build Hstar.KernelRun.Shortcuts
lake env leanchecker Hstar.KernelRun.Shortcuts
```
