# Particular A-generated types are already closures

For each named type t below there is a finite generator `G_t` with
`t = A G_t`, and the raw expression is already a closure: `V t = t`.
Here A is the [uniquely characterized type constructor](a-characterizations.md),
and V is the least-closure operator. Equivalently, `I ⊑ t` and
`t ∘ t = t`, where I is identity, `⊑` is observational order, and `∘` is
composition. Thus closure is a proved property of these A instances.

| Type t | Finite generator `G_t` | Exact bridge and closure theorem |
| --- | --- | --- |
| DIV | `Term.k` | `aConstructor_k`, `closure_div` |
| SEMI | `Term.semiTransport` | `rawSemi_eq_semiCandidate`, `closure_semiCandidate` |
| BOOOL | `Term.booolTransport` | `closure_rawBoool` |
| BOOX | `Term.booxTransport` | `closure_rawBoox` |
| MAAYBE | `Term.maaybeTransport` | `closure_rawMaaybe` |
| SUUM | `Term.suumTransport` | `closure_rawSuum` |
| PROOD | `Term.proodTransport` | `closure_rawProod` |

`Term` denotes `Hstar.Term`; theorem names are in
`Hstar.Observation.Behavior`. In Lean, `closure` implements V. The type
labels are the project's identifiers. The DIV and SEMI bridges are in
`BasicTypes.lean`; their independent closure results are `closure_div`
and `closure_semiCandidate`. BOOX is reviewed in [tuple types](tuple-types.md);
the remaining four instances are reviewed below.

The raw BOOOL, MAAYBE, SUUM, and PROOD casts are closures in the concrete
H* semantics. Their V wrappers are redundant. All four casts also preserve
binary joins. The proofs use the verified finite `Term.aConstructor` and
the corrected operational definition of V, without added calculus axioms.
These are now exact instances of a uniform finite polynomial family, rather
than the limit of the closure theorem: [generic type closures](generic-type-closures.md)
proves the result for every finite constructor signature and describes the
compiled type-code grammar. Arbitrary callbacks `A G` can still fail closure.

## Exact targets

The final wrapper equalities are:

```text
Hstar.Observation.Behavior.closure_rawBoool
Hstar.Observation.Behavior.closure_rawMaaybe
Hstar.Observation.Behavior.closure_rawSuum
Hstar.Observation.Behavior.closure_rawProod
```

Each states `closure rawType = rawType`. `Boool.lean` contains the Boolean
result, and `AlgebraicTypes.lean` contains the other three, together with
`rawMaaybe_idempotent`, `rawSuum_idempotent`, `rawProod_idempotent`, and
corresponding `preservesJoin` and `is_closure` theorems.

The justified Pomagma equations are:

```text
EQUAL BOOOL ABIND r s FUN f FUN x FUN y APP r APP APP f APP s x APP s y
EQUAL MAAYBE ABIND r s FUN f FUN x FUN y APP r APP APP f APP s x COMP s y
EQUAL SUUM ABIND r s FUN e FUN f FUN g APP r APP APP e COMP s f COMP s g
EQUAL PROOD ABIND r s FUN p FUN f APP r APP p FUN x FUN y APP s APP APP f x y
```

The sibling theory file has not been edited. These results concern these
four raw ABIND casts; they do not remove the intersection operator P from
the disambiguated types.

`A/Applications.lean::aConstructor_head_le_iff` derives exact elimination
through head contexts from `Completion.aConstructor_eq_A`. The proof does
not replace the specified supremum by a least upper bound restricted to
definable upper bounds, and it does not assume that arbitrary functions
preserve joins in their arguments.

## BOOOL

`Term.rawBoool` is exactly

```text
A (λr s f x y. r (f (s x) (s y))).
```

`Boool.lean` proves that its range and fixed points are exactly BOT, K, F,
J, and TOP. `falseSelector = K I` denotes F.

1. Diagonalization turns Boolean transport into unary conjugation. Its
   diagonal is below I exactly when the source is below J. SEMI raises
   every source outside that bound to TOP.
2. `BinarySelectors.lean::selector_split` proves that every f below J has
   `f x y = f x BOT ⊔ f BOT y`. The finite proof reflects eta comparison
   through a map merging the two head variables, with singleton fibers at
   argument slots; Böhm density extends it to arbitrary definable f.
3. SEMI repairs each nonzero slice to I. This determines whether K, F,
   both, or neither occur in the raw output, giving its whole range and
   idempotence.

## Shared polynomial argument

The payload-bearing casts use a common constructor signature. A handler
with arity n accepts n arbitrary payloads before returning the abstract
answer. De Bruijn index zero names the last handler:

| Type | Handler arities in application order | Proper envelope H | Erasure E(f) z |
| --- | --- | --- | --- |
| MAAYBE | 0, 1 | `K ⊔ INR TOP` | `f z (K z)` |
| SUUM | 1, 1 | `INL TOP ⊔ INR TOP` | `f (K z) (K z)` |
| PROOD | 2 | `PAIR TOP TOP` | `f (K (K z))` |

`AlgebraicCasts.lean` proves `E(f) ≤ I` iff `f ≤ H`, and
`E(T[r,s] f) = r ∘ E(f) ∘ s`. SEMI therefore sends every source outside H
to TOP. The raw cast preserves H on the remaining inputs.

The structural proof inside H has four parts:

1. **Answer-spine inversion**, in `Polynomial/Shape.lean`. A surviving
   finite branch names an original handler. Its number of head arguments
   is the handler's payload arity plus the number of answer binders. After
   its payload arguments, each argument is uniformly below the matching
   answer variable. Rigid substitution erases payload slots, and existing
   head-spine inversion recovers these bounds. Constant-spine arity
   separation checks the argument count even for nonlinear payloads.
2. **One exact transport**, in `Polynomial/Rounding.lean`. Compose one
   exact generated pair with a stack of lower/raise pairs. Its retraction
   removes the answer binders; its section absorbs the residual arguments.
   Result cancellation leaves the constructor with all of its payloads
   still using that same section.
3. **Payload density and finite joins**. Exact generated sections
   approximate TOP in every finite context, including all duplicated
   occurrences. `le_of_exact_sections` rounds the whole payload observation
   to its value in the all-TOP environment. Induction through joins and
   binders gives a finite natural constructor join v with
   `T[r,s] b ≤ v ≤ rawType b` for every admissible pair and finite valid b.
   Joins are bounded before applying a retraction, using monotonicity of
   the section; no nonlinear retraction is distributed over a join.
4. **Arbitrary inputs**, in `Polynomial/Closure.lean`. The head-context
   supremum rule reduces output naturality to each source transport.
   Contextual Böhm approximation supplies one finite source for the whole
   observation. The finite rounding theorem bounds it by a natural v
   below the raw output. This proves naturality of the raw output on every
   valid source. Naturality implies that every further admissible transport
   is bounded by that output, giving idempotence. The SEMI rejection
   theorem handles invalid sources, and V leastness removes the wrapper.

The common interface `Polynomial.Cast` requires the head-context supremum
law, not only a definable least-upper-bound property. Its three concrete
instances in `AlgebraicTypes.lean` are proved from the actual finite A term.

The generic theorems are `Polynomial.round_closed`,
`Polynomial.raw_natural`, `Polynomial.Cast.idempotent`,
`Polynomial.Cast.closure_eq`, and `Polynomial.Cast.preservesJoin`.

For example, the checked payload normalization

```text
rawMaaybe (λx y. y x) = INR TOP
```

is `AlgebraicCasts.lean::rawMaaybe_continuation`. The final generic proof
extends this shared-section argument to arbitrary finite branches and then
all definable sources.

## Review commands and scope

```sh
lake build
lake env leanchecker Hstar.AlgebraicTypes
lake env leanchecker --fresh Hstar.AlgebraicTypes
lake env lean --stdin <<'LEAN'
import Hstar.AlgebraicTypes
#print axioms Hstar.Observation.Behavior.closure_rawBoool
#print axioms Hstar.Observation.Behavior.closure_rawMaaybe
#print axioms Hstar.Observation.Behavior.closure_rawSuum
#print axioms Hstar.Observation.Behavior.closure_rawProod
#print axioms Hstar.Observation.Behavior.rawMaaybe_preservesJoin
#print axioms Hstar.Observation.Behavior.rawSuum_preservesJoin
#print axioms Hstar.Observation.Behavior.rawProod_preservesJoin
LEAN
```

The final statements depend only on `propext`, `Classical.choice`, and
`Quot.sound`. Kernel replay uses Lean's kernel. Equality is contextual H*
equality of definable behaviors; comparison with a specified Scott/D∞
model and application on arbitrary completed elements remain the separate
semantic questions described in the A review guide.
