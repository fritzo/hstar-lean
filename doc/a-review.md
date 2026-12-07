# A definability review guide

`Completion.aConstructor_eq_A` identifies the denotation of the finite
SKJ term `Term.aConstructor` with the specified supremum of admissible
pairs in the complete observation order.

```lean
Hstar.Observation.Completion.aConstructor_eq_A :
  Completion.embed (Algebra.denote Term.aConstructor) = Completion.A
```

## Review order

1. `ObservationCompletion.lean` defines `Completion.A` and gives
   `mem_A`, the admissible-pair trace characterization.
2. `GenericABind/Complete.lean` gives `dominance` from concrete
   admissible runs to generic runs. `GenericABind/Approximation.lean`
   gives `callback_planned_approximation` by replaying a run with one
   exact packed pair. The shared replay proof is parameterized by the
   binder and the inclusion of its available pairs. The flat callback
   proof can interpret the binder as TOP.
3. `GenericABind/Basis.lean` combines the two directions trace by trace
   in `A_eq_sSup_plannedPairs`. This proof works directly in the
   completion before A has a concrete representative.
4. `A/ConstructorProbes.lean` proves exactness of width instances whenever the
   embedded recursive argument lies below A. It also shows that every
   behavior containing its own width instances bounds A, for any section
   packing (`A_le_embed_of_packed`, with the `Packing` interface of
   `A/BindPacking.lean`).
5. `A/ConstructorProgram.lean` compiles the width loop and uses the
   operational least fixed point for forwarding. `embed_widths_le_iff`
   identifies the upper bounds of the width loop in the completion.
   Induction on finite unfoldings proves soundness of the outer fixed
   point, and coverage of the planned pairs proves completeness.
6. `A/SimpleIdentity.lean` proves `term_eq_A` for the identity-seeded
   recursive term of [a-simple.md](a-simple.md). Its packing rejects wider
   sections by a decoding field check instead of an arity test.
   `A/Simple.lean` proves the same for the type-raising seed, using the
   nested sections of `A/SimplePacking.lean`. `A/Definable.lean` provides
   the identity-seeded term as the canonical SKJ term behind an opaque
   wrapper. `A/Applications.lean` derives the callback head rule and
   `GenericABind/ConcreteAdequacy.lean` proves closed-program adequacy,
   including nested and higher-order uses of A.

The historical [certificate implementation](quoted-enumerator.md) can
be reviewed at revision `a96feb6`. `A_eq_sSup_adaptivePairs` remains
an independent density theorem.

## Reproduction

```sh
lake test
lake env leanchecker --fresh Hstar
lake env lean --run scripts/paper_stats.lean
python3 scripts/module_graph.py
lake env lean --stdin <<'LEAN'
import Hstar
#print axioms Hstar.Observation.Completion.aConstructor_eq_A
#print axioms Hstar.GenericABind.closed_adequacy
LEAN
```

Replay uses Lean's kernel. The scope is the concrete contextual
observation quotient and its union completion. For the extension to completed
pairs, replay `lake env leanchecker --fresh Hstar.A.CompletedPairs`.
`Completion.aConstructor_eq_sSup_completedPairs` identifies the same witness
when both fields range over the completion.
