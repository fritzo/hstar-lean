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
   acceptance by Lean. A request pairs a genuine goal header with **any**
   finite tree. The tree must be a canonical proof expression and its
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

[Compiling a finite controller](uniform-kernel.md) discharges the
condition for every binary tape program and explains the remaining
interface to the external kernel.

## Choosing which syntax to keep

[Contextual observations](kernel-context.md) bound what can safely
be erased. [Finite selection](kernel-matrix.md) turns that question
into an executable search on a fixed collection of requests.
