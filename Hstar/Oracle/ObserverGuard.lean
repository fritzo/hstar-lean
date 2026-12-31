module

public import Hstar.Oracle.ObserverType
public import Hstar.Oracle.SparseBound
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.ComplementMask

/-! # Guarded fixed points as observer types -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)

theorem dichotomy (b : D ◆ p = p) (x : Completion) : p ⋅ x = BOT ∨ p ⋅ x = TOP := by
  by_cases h : p ⋅ x = BOT
  · exact .inl h
  have i := congrArg (fun y => y ⋅ x) b
  rw [comp_apply,(Reflection.Complement.div_top _).mpr h] at i
  exact .inr i.symm

theorem binary_of (i : ∀ x, p ⋅ x = BOT ∨ p ⋅ x = TOP) : D ◆ p = p := by
  apply ext_app
  intro x
  rw [comp_apply]
  rcases i x with h|h
  · rw [h,Reflection.Complement.div_zero]
  rw [h]
  exact (Reflection.Complement.div_top _).mpr (Ne.symm (fun e =>
    Behavior.bot_ne_top (embedding.injective e)))

theorem has_restrict : Has (restrict c p) x ↔ p ⋅ x = BOT ∧ c ⋅ x = x := by
  rw [Has,at_point,at_point,bot_apply,identity_apply,sup_eq_left.mpr (embed_bot_le _)]
  exact and_congr_right fun h => by rw [h,sup_eq_right.mpr (embed_bot_le _)]

theorem restrict_code (i : V ⋅ c = c) (j : D ◆ p = p) (e : p ◆ c ≤ p) :
    Code (restrict c p) := by
  have b : restrict c p ⋅ BOT = p := by
    apply ext_app
    intro x
    rw [at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]
  refine ⟨?_,by rw [b,j],?_⟩
  · apply closure_of_extensive
    · intro f
      apply le_of_app_le
      intro x
      rw [at_point]
      exact (app_mono le_rfl (extensive i x)).trans le_sup_right
    intro f
    apply le_of_app_le
    intro x
    simp only [at_point,idempotent i]
    have k := app_mono e (le_refl x)
    rw [comp_apply] at k
    exact sup_le le_sup_left (sup_le_sup k le_rfl)
  rw [b]
  apply ext_app
  intro f
  apply ext_app
  intro x
  simp only [at_point,identity_apply]
  rcases dichotomy j x with h|h
  · simp only [h,sup_eq_right.mpr (embed_bot_le _)]
  simp only [h,sup_eq_left.mpr (le_embed_top _)]

def guard (c p : Completion) := restrict c (p ◆ c)

theorem guarded (i : V ⋅ c = c) (j : D ◆ p = p) : Code (guard c p) := by
  apply restrict_code i
  · apply binary_of
    intro x
    rw [comp_apply]
    exact dichotomy j _
  apply le_of_app_le
  intro x
  simp only [comp_apply,idempotent i,le_refl]

theorem has_guard : Has (guard c p) x ↔ c ⋅ x = x ∧ p ⋅ x = BOT := by
  rw [guard,has_restrict,comp_apply,and_comm]
  exact and_congr_right fun h => by rw [h]

theorem capped (i : V ⋅ c = c) (a : Sparse.Names u p) (k : c ⋅ u = u) :
    Code (restrict c p) := by
  apply restrict_code i (Sparse.names_iff.mp a).2.2
  rw [a.check,comp_apply,k,a.zero]

theorem has_cap (a : Sparse.Names u p) :
    Has (restrict c p) x ↔ c ⋅ x = x ∧ x ≤ u := by
  rw [has_restrict,a.zero,and_comm]

end Domain
end Dependent
end Hstar.Observation.Completion
