module

public import Hstar.Oracle.SeededTerms
import Hstar.Oracle.OrbitData
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure

/-! # Contextual order and closure in the completed model

Comparison is exact for every assumption, including assumptions that
quantify over predicates. Dropping that assumption can make the exported
order false on the very step used for induction.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded
open DataTerms (value)
open Shallow LocalData Sequent Guarded.Induction
open Shallow.Basis (concrete hd_pair tl_pair)
open Reflection.Finite (Alphabet)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "BOT" => embed (⊥ : Behavior)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Z" => value a.z
local notation "S" => value a.s

theorem eval_join (x y : U) :
    evaluate h (plus a x y) = evaluate h x ⊔ evaluate h y :=
  Quotient.inductionOn₂ (s₁ := Finite.conversion (tags a)) (s₂ := Finite.conversion (tags a))
    x y value_join

theorem below_at (x y : U) (e : Completion) :
    Truth h (below (plus a) x y) e ↔ app (evaluate h x) e ≤ app (evaluate h y) e := by
  rw [below, eqTruth, eval_join, sup_app, sup_eq_right]

theorem sub_at (x y : U) (e : Completion) :
    app (evaluate h ((B).sub x y)) e = app (app (evaluate h x) e) (app (evaluate h y) e) := by
  have u : evaluate h ((B).sub x y) = concrete.sub (evaluate h x) (evaluate h y) :=
    Finite.run_sub (tags_valid h) x y
  rw [u]
  exact subs_apply _ _ _

theorem closure : Closure (LocalData.Entails h) (term a .closure) (plus a) := by
  intro e m
  have k := (below_at h ..).mp m
  rw [sub_at] at k
  apply (eqTruth h ..).mpr
  rw [sub_at, evaluateDot, comp_apply]
  exact closure_fixed k

theorem test_at (f : U) (w : Completion) :
    Truth h (test f) w ↔
      app (app (evaluate h f) (app concrete.tl w)) (app concrete.hd w) = BOT := by
  have left : evaluate h (B).hd = concrete.hd := Finite.run_hd _
  have right : evaluate h (B).tl = concrete.tl := Finite.run_tl _
  have b : evaluate h ((B).ap (B).k (B).bot) = app (embed (Algebra.denote Term.k)) BOT := by
    change value (Term.app .k .bottom) = _
    rw [DataTerms.value_app, DataTerms.value_bot]
    rfl
  rw [test, zeros, eqTruth, sub_at, evaluateDot, comp_apply, left, right, b, k_apply]

theorem test_iff (p : Cell U) (f g : U) :
    LocalData.Entails h (localTest (domain a) p f) (test g) ↔
      ∀ e, Truth h p e → ∀ i, app (app (evaluate h f) e) (Generation.run Z S i) = BOT →
        app (app (evaluate h g) e) (Generation.run Z S i) = BOT := by
  have pull (u : Cell U) (x : U) (w : Completion) :
      Truth h (u.pull x) w ↔ Truth h u (app (evaluate h x) w) := Finite.pull_at _ _ _ _
  have data (w : Completion) :
      Truth h (domain a) w ↔ ∃ i, Generation.run Z S i = w := domain_at h _
  have left : evaluate h (B).hd = concrete.hd := Finite.run_hd _
  have right : evaluate h (B).tl = concrete.tl := Finite.run_tl _
  change (∀ w, Truth h (localTest (domain a) p f) w → Truth h (test g) w) ↔ _
  simp only [localTest, meetTruth, pull, left, right, data, test_at]
  constructor
  · intro u e hp i
    have k := u (pair (Generation.run Z S i) e)
    rw [tl_pair, hd_pair] at k
    exact fun t => k ⟨hp,⟨i,rfl⟩,t⟩
  rintro u w ⟨hp,⟨i,hi⟩,t⟩
  rw [← hi] at t ⊢
  exact u _ hp i t

theorem compare_iff (p : Cell U) (f g : U) :
    LocalData.Entails h (localTest (domain a) p f) (test g) ↔
      LocalData.Entails h p (below (plus a) ((B).dot (term a (normal a)) g)
        ((B).dot (term a (normal a)) f)) := by
  rw [test_iff]
  change _ ↔ ∀ e, Truth h p e → Truth h _ e
  simp only [below_at, evaluateDot, comp_apply,
    show evaluate h (term a (normal a)) = value (normal a) from rfl,
    (normalizes h).app_order]

theorem compare :
    Compare (LocalData.Entails h) (domain a) (term a (normal a)) (plus a) :=
  fun p f g => (compare_iff h p f g).mp

include h in
/-- The step restriction cannot simply be exported as a global comparison.
The zero set containing just the seed violates that comparison. -/
theorem not_unconditional : ¬ value (step a) ≤ value (normal a) := by
  intro e
  obtain ⟨p, hp⟩ := h.toOrbitSplit.represent (fun n => n = 0)
  have u := app_mono e (le_refl p)
  rw [step_eq, comp_apply, (normalizes h).app_order] at u
  have z : app p (Generation.run Z S 0) = BOT := (congrFun hp 0).mpr rfl
  have t := u 0 z
  rw [Orbit.shift_at] at t
  exact Nat.one_ne_zero ((congrFun hp 1).mp t)

end Hstar.Observation.Completion.Reflection.Seeded
