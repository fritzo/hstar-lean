module

public import Hstar.Polynomial.Types
public import Hstar.Polynomial.Closure
import Hstar.ExactArityClashes
import Hstar.ArityJoin
import Hstar.Polynomial.Data
import Hstar.A.Applications
public import Hstar.TypeClosure
public import Hstar.TypeIntersection
import Hstar.CastComposition
import Hstar.StrictPairCompleteness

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

/-- When a one-handler constructor is fed two constant handlers, its
payloads and the extra handler consume one more binder. This necessary
arity equation decides several unequal-handler-count shortcuts. -/
theorem valid_one_handler_at_two_handlers (arity : Fin 2 → Nat) (v : Behavior)
    (xs : List Behavior) (heval : ∀ h, app v h = applyList h xs)
    (hv : Valid arity v) : arity 1 = xs.length + 1 := by
  have hbound (x : Behavior) : constant (arity 1) x ≤ constant (xs.length + 1) x := by
    have h := hv (constant (xs.length + 1) x)
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append] at h
    change app (app v (constant (arity 1) (constant (xs.length + 1) x)))
      (constant (arity 0) (constant (xs.length + 1) x)) ≤ _ at h
    rw [heval, constant_comm (arity 1)] at h
    have happ (f y : Behavior) : app (applyList f xs) y = applyList f (xs ++ [y]) :=
      (applyList_append f xs [y]).symm
    rw [happ] at h
    rw [show constant (xs.length + 1) (constant (arity 1) x) =
      (app raise)^[xs.length + 1] (constant (arity 1) x) from rfl,
      raise_iterate_applyList _ _ _ (by simp)] at h
    exact h
  exact constant_spine_arity_eq _ _ hbound

/-- A two-handler constructor can pass a one-handler erasure only if its
payload count is one more than that erasure's arity. A constructor selecting
the second handler is always rejected. This is a necessary condition only. -/
theorem valid_two_handlers_at_one_handler (arity : Fin 1 → Nat) (v : Behavior)
    (i : Fin 2) (xs : List Behavior)
    (heval : ∀ env : Fin 2 → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs)
    (hv : Valid arity v) : xs.length = arity 0 + 1 := by
  have hvalid (z : Behavior) : app v (constant (arity 0) z) ≤ z := by
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, applyList] using hv z
  have he (f g : Behavior) : app (app v f) g =
      applyList ((Fin.cases g (Fin.cases f Fin.elim0) : Fin 2 → Behavior) i) xs := by
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, applyList,
      Fin.cases_zero, Fin.cases_succ] using
      heval (Fin.cases g (Fin.cases f Fin.elim0))
  cases i using Fin.cases with
  | zero =>
    have h := app_mono (hvalid ⊥) (le_refl (⊤ : Behavior))
    simp only [constant_bot, he, Fin.cases_zero, applyList_top, bot_apply] at h
    exact False.elim (_root_.top_ne_bot (h.antisymm _root_.bot_le))
  | succ i =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    symm
    apply constant_spine_arity_eq
    intro x
    have hc : app v (constant (arity 0) (constant xs.length x)) =
        constant 1 (constant (arity 0) x) := by
      apply ext
      intro y
      simp only [he, Fin.cases_succ, Fin.cases_zero]
      rw [constant_comm]
      change applyList ((app raise)^[xs.length] (constant (arity 0) x)) xs = _
      rw [raise_iterate_applyList _ _ xs rfl]
      exact (k_apply _ _).symm
    have h := hvalid (constant xs.length x)
    rw [hc] at h
    simpa only [constant, Function.iterate_succ_apply', Function.iterate_zero_apply] using h

/-- Identity is incompatible with a two-handler constructor family whose
first handler is nullary. The last handler's arity is unrestricted. -/
theorem two_handler_constructor_not_le_identity (arity : Fin 2 → Nat)
    (hfirst : arity 1 = 0) (v : Behavior) (i : Fin 2) (xs : List Behavior)
    (hlen : xs.length = arity i)
    (heval : ∀ env : Fin 2 → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    ¬ v ≤ Algebra.denote .identity := by
  intro h
  cases i using Fin.cases with
  | zero =>
    let env : Fin 2 → Behavior := Fin.cases ⊤ (Fin.cases ⊥ Fin.elim0)
    have hh := applyList_mono h (List.ofFn env).reverse
    rw [heval] at hh
    change applyList ⊤ xs ≤ app (app (Algebra.denote .identity) ⊥) ⊤ at hh
    rw [applyList_top] at hh
    change (⊤ : Behavior) ≤ app (app (Algebra.denote .identity) ⊥) ⊤ at hh
    rw [Observation.Behavior.identity_apply, bot_apply] at hh
    exact _root_.top_ne_bot (hh.antisymm _root_.bot_le)
  | succ i =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hx : xs = [] := List.length_eq_zero_iff.mp (hlen.trans hfirst)
    subst xs
    let env' : Fin 2 → Behavior := Fin.cases ⊥ (Fin.cases (Algebra.denote .identity) Fin.elim0)
    have hh' := applyList_mono h (List.ofFn env').reverse
    rw [heval] at hh'
    change (Algebra.denote .identity : Behavior) ≤
      app (app (Algebra.denote .identity) (Algebra.denote .identity)) ⊥ at hh'
    rw [Observation.Behavior.identity_apply, Observation.Behavior.identity_apply] at hh'
    have ht := app_mono hh' (le_refl (⊤ : Behavior))
    rw [Observation.Behavior.identity_apply, bot_apply] at ht
    exact _root_.top_ne_bot (ht.antisymm _root_.bot_le)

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

/-- A strict error-preserving function which rejects every constructor
absorbs a polynomial cast to DIV. Constructor density handles arbitrary
inputs, so no finite constructor classification of the whole input is needed. -/
theorem Cast.comp_eq_div_of_rejects_constructors {m : Nat} {arity : Fin m → Nat}
    (cast : Cast arity) (g : Behavior) (hbot : app g ⊥ = ⊥) (htop : app g ⊤ = ⊤)
    (hreject : ∀ v i xs, xs.length = arity i →
      (∀ env : Fin m → Behavior,
        applyList v (List.ofFn env).reverse = applyList (env i) xs) → app g v = ⊤) :
    Algebra.comp g cast.raw = div := by
  apply ext
  intro f
  rw [Observation.Behavior.comp_apply]
  by_cases hb : f = ⊥
  · rw [hb, cast.bot, hbot, div_bot]
  · rw [div_eq_top_of_ne_bot hb]
    by_cases hf : Valid arity f
    · by_contra hn
      have hh : app cast.raw f ≤ ⊥ := by
        apply cast.le_of_constructor_joins hf
        intro v hv hl
        induction hv with
        | bot => exact le_rfl
        | @head v i xs hlen heval =>
          have h := app_mono (le_refl g) hl
          rw [hreject v i xs hlen heval] at h
          exact False.elim (hn (_root_.le_top.antisymm h))
        | sup hv hw ihv ihw =>
          exact sup_le (ihv (le_sup_left.trans hl)) (ihw (le_sup_right.trans hl))
      exact hb (((cast.extensive f).trans hh).antisymm _root_.bot_le)
    · rw [cast.rejects_invalid f hf, htop]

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
