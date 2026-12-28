module

public import Hstar.Oracle.BoundPairs
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.ChurchInduction

/-! # Principal ideals as polymorphic types

Application has an exact right adjoint in its function argument.
Universal types use intersections. These upper bounds alone say nothing
about termination. In particular the least element belongs to every type.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Principal

local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "J" => embed (Algebra.denote Term.j)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "D" => embed (Algebra.denote boundPairs)

/-- This arrow is a bound on functions, distinct from a cast on functions. -/
def arr (a b : Completion) := annihilator a ⊔ app K b

theorem arr_iff (f a b : Completion) : f ≤ arr a b ↔ app f a ≤ b := by
  constructor
  · intro h
    refine (app_mono h (le_refl a)).trans ?_
    rw [arr, sup_app, annihilator_apply_of_le le_rfl, k_apply]
    exact sup_le (embed_bot_le _) le_rfl
  intro h
  apply le_of_app_le
  intro x
  rw [arr, sup_app, k_apply]
  by_cases hx : x ≤ a
  · exact ((app_mono le_rfl hx).trans h).trans le_sup_right
  rw [annihilator_apply_of_not_le hx]
  exact (le_embed_top _).trans le_sup_left

theorem maps_iff (f a b : Completion) :
    f ≤ arr a b ↔ ∀ x, x ≤ a → app f x ≤ b := by
  rw [arr_iff]
  exact ⟨fun h _ hx => (app_mono le_rfl hx).trans h,fun h => h a le_rfl⟩

/-- An arrow judgment needs just the two negative names. -/
theorem negative_iff (f a b : Completion) :
    f ≤ arr a b ↔ comp (annihilator b) f ≤ annihilator a := by
  rw [le_annihilator_iff, comp_apply, annihilator_apply_eq_bot, arr_iff]

theorem neg_arr (a b : Completion) :
    annihilator (arr a b) = comp (annihilator b) (app (app C I) a) := by
  apply ext_app
  intro f
  rw [comp_apply, tran_apply, identity_apply]
  by_cases h : f ≤ arr a b
  · rw [annihilator_apply_of_le h, annihilator_apply_of_le ((arr_iff _ _ _).mp h)]
  rw [annihilator_apply_of_not_le h, annihilator_apply_of_not_le (mt (arr_iff _ _ _).mpr h)]

def all (t : Completion → Completion) := ⨅ x, t x

theorem all_iff (c : Completion) (t : Completion → Completion) : c ≤ all t ↔ ∀ x, c ≤ t x :=
  le_iInf_iff

theorem neg_all {t : Completion → Completion} {f : Completion}
    (h : ∀ x, app (app f (annihilator x)) x = annihilator (t x)) :
    annihilator (all t) = app D f :=
  (boundPairs_inf f t h).symm

/-- Identify a greatest bound by its downset. -/
theorem identify {x y : Completion} (h : ∀ c, c ≤ x ↔ c ≤ y) : x = y :=
  le_antisymm ((h x).mp le_rfl) ((h y).mpr le_rfl)

theorem all_id : all (fun a => arr a a) = I := by
  apply identify
  intro c
  simp only [all_iff, arr_iff]
  exact ⟨fun h => le_of_app_le fun x => (h x).trans_eq (identity_apply _).symm,
    fun h x => (app_mono h le_rfl).trans_eq (identity_apply x)⟩

theorem all_const : all (fun a => all fun b => arr a (arr b a)) = K := by
  apply identify
  intro c
  simp only [all_iff, arr_iff]
  exact ⟨fun h => le_of_app_le fun x => le_of_app_le fun y =>
      (h x y).trans_eq (k_apply _ _).symm,
    fun h x y => (app_mono (app_mono h le_rfl) le_rfl).trans_eq (k_apply x y)⟩

theorem all_choice : all (fun a => arr a (arr a a)) = J := by
  apply identify
  intro c
  simp only [all_iff, arr_iff]
  constructor
  · intro h
    apply le_of_app_le
    intro x
    apply le_of_app_le
    intro y
    rw [j_apply]
    exact (app_mono (app_mono le_rfl le_sup_left) le_sup_right).trans (h _)
  intro h x
  exact (app_mono (app_mono h le_rfl) le_rfl).trans_eq ((j_apply x x).trans (sup_idem x))

theorem all_subs :
    all (fun a => all fun b => all fun d =>
      arr (arr a (arr b d)) (arr (arr a b) (arr a d))) = S := by
  apply identify
  intro c
  simp only [all_iff, arr_iff]
  constructor
  · intro h
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro g
    apply le_of_app_le
    intro x
    rw [subs_apply]
    have hf : f ≤ arr x (arr (app g x) (app (app f x) (app g x))) := by
      rw [arr_iff, arr_iff]
    have hg : g ≤ arr x (app g x) := (arr_iff _ _ _).mpr le_rfl
    exact (app_mono (app_mono (app_mono le_rfl hf) hg) le_rfl).trans (h _ _ _)
  intro h a b d
  refine (app_mono (app_mono (app_mono h le_rfl) le_rfl) le_rfl).trans ?_
  rw [subs_apply]
  exact (maps_iff _ _ _).mp ((arr_iff _ _ _).mp le_rfl) _ ((arr_iff _ _ _).mp le_rfl)

theorem all_iterator : all (fun a => arr (arr a a) (arr a a)) = V := by
  apply identify
  intro c
  rw [← Church.test_iff, Church.induction_iff]
  simp only [all_iff, arr_iff]
  exact ⟨fun h f x hx => (app_mono (app_mono le_rfl ((arr_iff _ _ _).mpr hx))
    le_rfl).trans (h x), fun h x => h _ x ((arr_iff _ _ _).mp le_rfl)⟩

theorem all_fixed : all (fun a => arr (arr a a) a) = Y := by
  apply identify
  intro c
  rw [← Church.const_le_V, ← all_iterator]
  simp only [all_iff, arr_iff, comp_apply, k_apply]

theorem all_intersection :
    all (fun a => arr (arr a a) (arr (arr a a) (arr a a))) = P := by
  apply identify
  intro c
  simp only [all_iff, arr_iff]
  constructor
  · intro h
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro g
    apply le_of_app_le
    intro x
    rw [intersection_apply]
    let y := app (app V (f ⊔ g)) x
    have hy : app f y ⊔ app g y ≤ y := (sup_app f g y).ge.trans (map_closure_le _ _)
    have hf := (arr_iff f y y).mpr (le_sup_left.trans hy)
    have hg := (arr_iff g y y).mpr (le_sup_right.trans hy)
    exact (app_mono (app_mono (app_mono le_rfl hf) hg) (le_closure _ _)).trans (h y)
  intro h a
  refine (app_mono (app_mono (app_mono h le_rfl) le_rfl) le_rfl).trans ?_
  rw [intersection_apply, sup_idem]
  exact closure_le le_rfl ((arr_iff _ _ _).mp le_rfl)

end Hstar.Observation.Completion.Principal
