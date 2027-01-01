# First six hours of proof-erased Lean projection

Aim for three checked Horn deductions and four measured statements in
`Hstar.Observation.Completion`, the completed order of observable program
behaviors. The first question is where typed equality can safely become
a program equation.

## First lemma

Prove `arrow_eq_iff` for Scott closures `a, b` (extensive idempotent
programs) and arbitrary completed programs `f, g`. Juxtaposition means
application. The function cast satisfies `ARROW a b f x = b (f (a x))`.

```text
ARROW a b f = ARROW a b g   ↔   ∀ x, a x = x → b (f x) = b (g x)
```

Use [arrow_apply](../Hstar/Pomagma/CompletedTypes.lean) and idempotence.
Drop the result casts when both outputs are fixed by `b`. Export the
equation only when the comparison covers every fixed input. Every closure
fixes `TOP`, the error value. For a smaller domain use an
[observer or explicit guard](family-lowering.md). Test this distinction
on [the one-point counterexample](dependent-binding.md).

## Six-hour budget

Use one small typed syntax, one projection and one rule list throughout.
Keep raw Scott encodings in applications. Erase proofs while retaining
assumptions, shared variables and dependent indices.

| Elapsed minutes | Work | Evidence to retain |
| --- | --- | --- |
| 0–45 | Prove the arrow lemma. Define the fragment and its interpretation. | Conditions for export and a rejected unrestricted equation. |
| 45–90 | Project all four statements. Check literal bridges and falsehood. | Initial counts and soundness for arbitrary completed assignments. |
| 90–155 | Replay list map composition from constructor equations and induction. | First checked trace and its correspondence with Lean lists. |
| 155–225 | Replay addition commutativity on finite Scott numerals. | Derive the zero and successor laws for the opposite argument, then the universal conclusion. |
| 225–290 | Replay lookup after vector map by induction on length and cases on the position. | A shared bound for vector and position, including the impossible empty case. |
| 290–320 | Compare cast placements and audit intermediate terms. | Four size comparisons. Attempt descent for the arithmetic landmark only if the core traces pass. |
| 320–360 | Pin theorems, build changed modules, run kernel replay and `lake test`. | Reviewed rules, commands to reproduce counts and deductions, and explicit open obligations. |

## Benchmarks

Prove the meaning of each projection under its input encodings. Quantify
over all displayed inputs. For element functions `f : α → β` and
`g : β → γ` between arbitrary types, state how their programs act on
encoded elements. Write `∘` for composition.

| Lean statement | Reference or scope |
| --- | --- |
| `(xs.map f).map g = xs.map (g ∘ f)` for `xs : List α` | `List.map_map` |
| `m + n = n + m` for natural numbers `m, n` | `Nat.add_comm` |
| `(v.map f).get i = f (v.get i)` for `v : Vector α n`, `i : Fin n` | `Vector.getElem_map` with the proof that position `i` is below length `n` |
| `q ≠ 0 → p * p ≠ 2 * (q * q)` for natural numbers `p, q` | Universal arithmetic form of irrationality of the square root of two. Size required, replay optional. |

Reuse [Scott lists](observed-lists.md), [vector representations](lean-vectors.md)
and [the numeral guard](../Hstar/Oracle/NatGuard.lean).
[Variance.map_comp](../Hstar/Oracle/VarianceReplay.lean) is a useful size
comparison. Its fold passes the folded tail where a Scott constructor
passes the tail itself. Reusing that deduction requires a proof of
agreement on encoded inputs.

## Acceptance checks

Check the actual projected goals and every rule used to derive them.

- Give the unary judgment `LVALID` a fresh semantics requiring a well-formed
  formula true in every admitted environment. Prove semantic failure and
  underivability for projected `False`. Prove both directions for literal
  equality, observational order and its explicit negation.
- Record each rule's premises, conclusion, variables and soundness theorem
  over **all** completed assignments. Include required guards as premises.
  [Finite substitutions alone](native-validity.md) are insufficient.
- Add no binary functions. Limit conditional rules and negative order facts
  to two free variables. Factor or specialize `natGuard_induct` before use.
  Abstract extra variables in unconditional equations and positive order laws.
  Flag and measure each sparse exception individually. Allow only positive
  sparse transitivity or pairing, or substitution with every target guarded
  by a sparse unary predicate. Require a measured need for a binary relation.
- Prefer finite SKJ terms built from substitution (`S`), constant formation
  (`K`), join (`J`) and application. Justify any extra completed constant
  by measured savings, a continuous interpretation and separation laws.
- Use [checked replays](working-replays.md) with explicit seeds and verified
  premises. Exclude the goal and equivalents from seeds. Per-input Lean
  induction leaves the universal Horn deduction open.
- Compare guarded export with pervasive casts using the same vocabulary.
  Count leaves and [distinct applications](../scripts/row_spelling.lean)
  before merging, both with named and expanded definitions. Record steps
  and extra applications beyond the seeds and goal. Discovery within a
  finite budget requires a separate experiment.

## Decision at six hours

Advance to coherence once all three traces pass, all four projections
are measured and the soundness checks hold. If a deduction stalls, retain
the last checked step and isolate the first missing rule or counterexample.

The next theorem should show that under related environments, local
operations preserve the [callable-set representation](program-foundations.md)
and both interpretations agree on formula truth. Use this to transfer
proofs from the Calculus of Inductive Constructions at fixed finite
universe depth, including impredicative propositions, choice and quotients.
Syntactic reflection and source proof replay are outside scope.
