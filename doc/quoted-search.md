# From a checker to proof search

One ordinary negative order fact suffices to express success. For the
[quoted kernel inputs](kernel-quotation.md) the remaining obligation is a
uniform effective checker. The result here isolates that obligation exactly.

## The nine rules

Every successful finite computation has a deduction. Write `f x` for
application, `x ⊔ y` for program join and `BOT` and `TOP` for the
least and greatest programs. `NLESS x y` means that `x` does not lie
below `y` in the information order. `LESS` is the corresponding positive
comparison. `S`, `K` and `J` are substitution, constant and join.

[Head.rules](../Hstar/KernelQuote/HeadRules.lean) adds five laws to
[Spine.rules](../Hstar/Oracle/SpineOrder.lean), over equational reasoning.

```text
S f g x = f x (g x)                K x y = x
LESS f g  implies LESS (f x) (g x)
NLESS TOP BOT

TOP x = TOP                        BOT x = BOT
LESS x (x ⊔ y)                     LESS y (x ⊔ y)
LESS x y and NLESS x BOT  implies NLESS y BOT
```

[Head.computes](../Hstar/KernelQuote/Convergence.lean) proves that a
finite program `t` converges exactly when `NLESS t BOT` is derivable.
The proof replays one successful head computation. It needs only one
branch at a join. The converse uses soundness in the completion.
`Head.stable` gives the same derivable answers in every sound extension.
There is no such claim here for arbitrary inequalities or for saturation
at a fixed finite budget.

## One goal, one candidate at a time

[search_iff](../Hstar/KernelQuote/Search.lean) eliminates an existential
quantifier without adding any symbols to the program algebra. For every
finite checker `f` and goal `g`, the following judgments are equivalent.

* Derive `NLESS (search f g) BOT`.
* For some finite tree `w`, derive `NLESS (f g (quote w)) BOT`.

The [generator](../Hstar/KernelQuote/Generator.lean) is an executable
closed program. In the following recursion `r` is the recursive call,
`k` is a continuation, and `node` is the quoted binary constructor.

```text
r k = k leaf ⊔ r (fun a => r (fun b => k (node a b)))
```

Join the answers only after applying the continuation. Feeding it the
join of candidates could mix fields from different proofs. The stronger
[Generate.all_le](../Hstar/KernelQuote/Enumeration.lean) identifies the
answer with the exact supremum even for observers that duplicate inputs.

## Exactly what is missing for Lean

[kernel_criterion](../Hstar/KernelQuote/Criterion.lean) proves an
equivalence for each fixed kernel environment and resource budget.

1. On numbered request pairs, a recursively enumerable set agrees with
   canonical replay under the fixed interface. A request pairs a closed statement program with **any**
   finite tree. The tree must be a canonical proof program and its
   theorem declaration must pass the host checker. Off this input domain
   the set is unconstrained.
2. One finite program verifies exactly those requests by the nine rules
   and by every sound extension of them.

For the forward implication [Numbering.read_tree](../Hstar/KernelQuote/Numbering.lean)
recovers a numerical index from a structural quotation inside the program
algebra. The existing compiler for partial recursive functions handles
the index. This is a finite existence argument with classical choice of
representatives. It would make a very poor evaluator. The reverse implication
uses the existing enumeration of successful head computations.

`kernel_reduction` gives both supplied-proof checking and existential
search using that same program, **conditional on item 1**. Lean's
opaque host kernel call gives no proof of item 1. The theorem does not
identify resource-bounded acceptance with unbounded logical provability.
No special oracle, assumed kernel correctness axiom or extra relation
is used in either implication.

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
assumed as an axiom.

The interface fixes the declaration name, universe parameters and
import list. The two programs being checked encode only type and proof.
See [nameless quotation](kernel-quotation.md) for the exact erasures.

## The whole archive

[Archive.theorem_iff](../Hstar/KernelRun/Theorems.lean) represents the
host's accepted statement and proof pairs as a join in the completion,
without an effectiveness hypothesis. [Archive.exact_index](../Hstar/KernelRun/Index.lean)
constructs the exact join by one finite program from a recognizer that
returns identity or divergence. Given an executable, `uniform_archive`
yields a single finite program `x` answering both kinds of question.

* `x BOT K` is the join of exactly the provable statements.
* `x BOT (match g)` is the join of exactly the proofs of statement `g`.

Here `match g` returns identity on that quoted tree and divergence on
other trees. Application preserves joins in function position. The
two operations therefore work on the whole archive with no extra
binder or membership predicate. Joining the fields independently before
checking could combine a statement with a proof of a different statement.

## Contexts and finite questions

[Contextual order](../Hstar/KernelQuote/Context.lean) is the greatest
preorder compatible with application on both sides and preserving the
chosen positive answers. Its probes are lists of application frames
ending in a goal. [The bounds](../Hstar/KernelQuote/Frontier.lean)
distinguish preservation by derivable equality from preservation by
semantic order. These are contexts of closed programs. Local binding
is handled inside their functions.
