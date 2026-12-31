# From one executable to one verifier

A finite binary tape program has **one** finite combinator that checks
all its requests. This gives an existence proof for a fixed operational
implementation of the Lean kernel. The translation from tape programs
onwards is checked in Lean. Identifying a linked implementation with
Lean's opaque mathematical constant remains a separate trust boundary.

## The statement

Fix the environment, the checker's resource limits and its executable.
A request contains a proposed theorem header (name, universe parameters
and type) and a candidate expression. It cannot supply declarations for
the environment. Success means adding that theorem succeeded. Names,
budget failures and the contents of the chosen environment matter here.

Write `q` for the tree quotation, `f` for the compiled verifier and
`BOT` for divergence. `NLESS a b` says that program `a` does not lie
below `b` in information order. In the [nine rules](quoted-search.md)
and every sound extension, the following tests are exact.

* `NLESS (f (q g) (q p)) BOT` says that proof `p` checks for header `g`.
  Malformed candidate trees cannot succeed.
* `NLESS (search f (q g)) BOT` says some proof checks for `g`.
  Both the checker and search are finite programs made from substitution
  (`S`), constant formation (`K`), join (`J`) and application.

The equivalence concerns unbounded deductions. A finite database may
contain neither the proof nor the intermediate programs. The positive
answer records a successful check. Concluding a native equation from a
checked theorem requires an additional argument about that theorem.

## Existence for an executable

This is the ordinary mathematical part of the argument. Use deterministic
execution with the kernel and runtime linked, fixed initial environment,
no cancellation or external input beyond one request, and fixed conventions
for errors and resource accounting. Only a successful return accepts.
Define success operationally by a finite run. No termination theorem
for the kernel is needed.

1. Serialize one tree in preorder with a zero for a leaf and a one for
   an internal node. Starting with one slot, consume a slot at each bit
   and add two for a node. Stop at zero slots. The remaining blank tape
   is never part of the request. [Wire.prefix_free](../Hstar/KernelRun/Wire.lean)
   proves the needed uniqueness. For finite buffers the host additionally
   checks the exact end, including trailing zeros.
2. A fixed linked program can be simulated with a finite instruction
   controller and work tapes. Keep the program counter and fixed-width
   registers in finite control. Initialize the work area from the fixed
   image. For memory use a sequence of address and byte records. Scan
   to load a byte, update or append to store. Empty memory has a fixed
   default. Branches and arithmetic on machine words are finite tables.
   Heap management, stacks and larger numbers use ordinary instructions.
   The input pass can keep its slot counter in unary on a work tape.
   This describes a simulation independent of request length. For a
   physical runtime with bounded addresses, reproduce its limits as well.
3. Use a single tape with tracks for symbols, marked head positions and
   endpoints. A sweep reads the marked symbols into finite control.
   The next sweep updates symbols and moves each mark by at most one,
   extending the used interval when necessary. Encode this fixed
   alphabet by fixed-width bit blocks with blank all zero. The original
   binary input can be copied to the unused left half, growing leftwards
   in blocks while consuming the self-delimiting request on the right.
   Repeatedly shuttle between the ends using a sentinel at the origin
   and an all-zero consumed gap with a moving one marking the next read
   position just behind it. The first input bit can be read into control
   before writing a sentinel. Block offsets and sweep phases are finite.
   Each simulated step takes finitely many transitions, and only the
   simulated success exit enters an accepting state.

Thus the operational checker has a finite binary controller, however
impractical its size. [Controller.executable](../Hstar/KernelRun/Uniform.lean)
and `Controller.search_iff` finish the argument for that controller.
This proof does not extract a transition table for a particular binary.
It also does not prove that any implementation correctly implements
dependent type theory.

## Checked boundary

[Wire.driver_iff](../Hstar/KernelRun/Driver.lean) covers every finite
input buffer. [Controller.simulates](../Hstar/KernelRun/Control.lean)
reduces the two tape stacks and control table to a finite program of
tree operations. [Block.live](../Hstar/KernelRun/Execution.lean)
proves that its least fixed point succeeds exactly on finite accepting
runs, including the reverse implication for divergent computations.
[Machine.verify](../Hstar/KernelRun/Machine.lean) and `Machine.prove`
can also be used directly, bypassing the tape.

For the Lean constant `Lean.Kernel.Environment.addDeclCore`, the theorem
`Hstar.KernelRun.uniform` explicitly takes a hypothesis that a controller
agrees with [the driver](../Hstar/KernelRun/Driver.lean) on all trees.
The constant is supplied by foreign code. No such agreement theorem was
assumed as an axiom. [Boundary.signature_insufficient](../Hstar/KernelRun/Opacity.lean)
exhibits a function of the same type defeating every finite checker.
It labels a candidate by the competing checker and answers the opposite
of its deduction on that very request. This explains why the type alone
cannot finish a verification of the foreign implementation.

```sh
lake build Hstar.KernelRun.Uniform Hstar.KernelRun.Opacity
lake env lean scripts/kernel_run.lean
```

The script runs the actual host on a polymorphic proof by list induction
and four negative controls. A separate two-state test executes the
compiled combinator by head reduction.
