module

public import Hstar.PolynomialTypes
public import Hstar.PolynomialClosure
import Hstar.ExactArityClashes
import Hstar.ArityJoin
import Hstar.PolynomialErasure
import Hstar.PolynomialData
import Hstar.AApplications
public import Hstar.TypeClosure
public import Hstar.TypeIntersection
import Hstar.CastComposition

/-!
# Constructor compatibility for composition of polynomial casts

A signature arity : Fin m → Nat assigns a payload count to each of m
handler slots. An actual constructor v selects slot i and passes exactly
the list xs of payloads to that handler. For the same handler count and
slot, a polynomial cast fixes v exactly when the payload count matches;
otherwise it rejects v to top. Payloads are arbitrary concrete behaviors.
For equal handler counts, the result lifts through arbitrary outputs:
composition is a closure, equals intersection, and commutes. Partial
signatures and unequal handler counts remain separate steps.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

theorem constant_comm (n k : Nat) (x : Behavior) :
    constant n (constant k x) = constant k (constant n x) := by
  simp only [constant, ← Function.iterate_add_apply, Nat.add_comm]

theorem valid_constructor_iff {m : Nat} (arity : Fin m → Nat) (v : Behavior)
    (i : Fin m) (xs : List Behavior)
    (heval : ∀ env : Fin m → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    Valid arity v ↔ xs.length = arity i := by
  constructor
  · intro hv
    have hc (x : Behavior) : constant (arity i) x ≤ constant xs.length x := by
      have h := hv (constant xs.length x)
      rw [heval, constant_comm] at h
      change applyList ((app raise)^[xs.length] (constant (arity i) x)) xs ≤ _ at h
      rw [raise_iterate_applyList _ _ xs rfl] at h
      exact h
    exact (constant_spine_arity_eq (arity i) xs.length hc).symm
  · intro h z
    rw [heval]
    change applyList ((app raise)^[arity i] z) xs ≤ z
    rw [raise_iterate_applyList _ _ xs h]

theorem Cast.fixed_constructor {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (v : Behavior) (i : Fin m) (xs : List Behavior) (hlen : xs.length = arity i)
    (heval : ∀ env : Fin m → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    app cast.raw v = v := by
  apply cast.fixed_of_natural
  intro s env
  rw [heval, heval]
  change applyList (app (post (arity i) s) (env i)) xs ≤ _
  rw [post_apply _ _ _ xs hlen]

theorem Cast.constructor_dichotomy {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (v : Behavior) (i : Fin m) (xs : List Behavior)
    (heval : ∀ env : Fin m → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    app cast.raw v = if xs.length = arity i then v else ⊤ := by
  split
  · next h => exact cast.fixed_constructor v i xs h heval
  · next h =>
      exact cast.rejects_invalid v
        (fun hv => h ((valid_constructor_iff arity v i xs heval).mp hv))

theorem Cast.bot {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) : app cast.raw ⊥ = ⊥ :=
  cast.fixed_of_natural (Natural.bot arity)

/-- Casts with the same handler count send finite constructor joins to
fixed points of the source cast: incompatible constructors become TOP. -/
theorem Cast.fixes_cast_constructorJoin {m : Nat} {a b : Fin m → Nat}
    (ca : Cast a) (cb : Cast b) {v : Behavior} (hv : ConstructorJoin b v) :
    app cb.raw (app ca.raw v) = app ca.raw v := by
  induction hv with
  | bot => rw [ca.bot, cb.bot]
  | @head v i xs hlen heval =>
    rw [ca.constructor_dichotomy v i xs heval]
    split
    · exact cb.fixed_constructor v i xs hlen heval
    · exact cb.top
  | @sup v w hv hw ihv ihw =>
    rw [ca.preservesJoin_all, cb.preservesJoin_all, ihv, ihw]

private theorem app_le_of_constructor_joins {m : Nat} (a : Fin m → Nat)
    (f g z : Behavior) (hf : Valid a f)
    (h : ∀ v, ConstructorJoin a v → v ≤ app (raw a) f → app g v ≤ z) :
    app g (app (raw a) f) ≤ z := by
  induction g using Quotient.inductionOn with | h g
  exact context_le_of_constructor_joins (cast a)
    (fun args => aConstructor_head_trace_iff (Algebra.denote (generator a)) [f] args)
    hf (.appRight g .hole) h

theorem raw_fixes_cast {m : Nat} (a b : Fin m → Nat) (f : Behavior) :
    app (raw b) (app (raw a) (app (raw b) f)) = app (raw a) (app (raw b) f) := by
  by_cases hf : Valid b f
  · apply le_antisymm ?_ (raw_extensive b _)
    have h := app_le_of_constructor_joins b f (Algebra.comp (raw b) (raw a))
      (app (raw a) (app (raw b) f)) hf ?_
    · simpa only [Observation.Behavior.comp_apply] using h
    intro v hv hl
    rw [Observation.Behavior.comp_apply]
    change app (cast b).raw (app (cast a).raw v) ≤ _
    rw [(cast a).fixes_cast_constructorJoin (cast b) hv]
    exact app_mono le_rfl hl
  · have hb : app (raw b) f = ⊤ := (cast b).rejects_invalid f hf
    have ha : app (raw a) ⊤ = ⊤ := (cast a).top
    have ht : app (raw b) ⊤ = ⊤ := (cast b).top
    rw [hb, ha, ht]

/-- Any two total polynomial signatures with the same handler count
compose to a closure, even when payload counts differ. -/
theorem raw_comp_isClosure {m : Nat} (a b : Fin m → Nat) :
    TypeConstruction.IsClosure (Algebra.comp (raw a) (raw b)) := by
  apply TypeConstruction.isClosure_of_extensive_idempotent
  · intro f
    rw [Observation.Behavior.comp_apply]
    exact (raw_extensive b f).trans (raw_extensive a _)
  · intro f
    simp only [Observation.Behavior.comp_apply, raw_fixes_cast, raw_idempotent]

theorem raw_comp_eq_intersection {m : Nat} (a b : Fin m → Nat) :
    Algebra.comp (raw a) (raw b) = intersection (raw a) (raw b) :=
  ((show TypeConstruction.IsClosure (raw a) from raw_closure a).comp_isClosure_iff
    (raw_closure b)).mp (raw_comp_isClosure a b)

theorem raw_comp_comm {m : Nat} (a b : Fin m → Nat) :
    Algebra.comp (raw a) (raw b) = Algebra.comp (raw b) (raw a) := by
  rw [raw_comp_eq_intersection, raw_comp_eq_intersection, intersection, intersection, sup_comm]

end Hstar.Polynomial
