module

public import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedInduction

/-! # Absorption under iteration from an increasing seed -/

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
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

/-- The observation need not preserve joins. Every stage after the first
is already above the seed. -/
theorem absorb (e : x ≤ c ⋅ x) (h : f ◆ c ≤ f) : f ⋅ (V ⋅ c ⋅ x) = f ⋅ x := by
  refine le_antisymm ?_ (app_mono le_rfl (le_closure _ _))
  let step := J ⋅ x ◆ c
  have k : V ⋅ c ⋅ x = Y ⋅ step := by
    unfold step
    approximate_completion
    rw [Behavior.leastFixedPoint_apply]
    exact Behavior.closure_apply _ _
  rw [k]
  apply app_Y_le
  have d (y : Completion) : step ⋅ y = x ⊔ c ⋅ y := by
    rw [comp_apply,j_apply]
  intro n
  induction n with
  | zero => exact app_mono le_rfl (embed_bot_le _)
  | succ n ih =>
    rw [iter,d]
    cases n with
    | zero =>
      apply le_trans (b := f ⋅ (c ⋅ x))
      · exact app_mono le_rfl (sup_le e (app_mono le_rfl (embed_bot_le x)))
      exact (comp_apply ..).ge.trans (app_mono h le_rfl)
    | succ n =>
      have a : x ≤ iter step (n+1) := by rw [iter,d]; exact le_sup_left
      rw [sup_eq_right.mpr (e.trans (app_mono le_rfl a))]
      exact (comp_apply ..).ge.trans ((app_mono h le_rfl).trans ih)

theorem closure_closed (c : Completion) : V ⋅ (V ⋅ c) = V ⋅ c :=
  closure_of_extensive (le_closure c) fun _ => (closure_fixed (map_closure_le _ _)).le

theorem iteration (i : I ≤ c) : V ⋅ (restrict c p) = guard (V ⋅ c) p := by
  apply ext_app
  intro f
  have e (x : Completion) : x ≤ c ⋅ x := (identity_apply _).ge.trans (app_mono i le_rfl)
  have k (x : Completion) : guard (V ⋅ c) p ⋅ f ⋅ x =
      p ⋅ (V ⋅ c ⋅ x) ⊔ f ⋅ (V ⋅ c ⋅ x) := by rw [guard,at_point,comp_apply]
  apply le_antisymm
  · apply closure_le
    · apply le_of_app_le
      intro x
      rw [k]
      exact (app_mono le_rfl (le_closure _ _)).trans le_sup_right
    apply le_of_app_le
    intro x
    rw [at_point,k,k]
    have u : V ⋅ c ⋅ (c ⋅ x) ≤ V ⋅ c ⋅ x :=
      closure_le ((app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _))
        (map_closure_le _ _)
    exact sup_le ((app_mono le_rfl (le_closure _ _)).trans le_sup_left)
      (sup_le_sup (app_mono le_rfl u) (app_mono le_rfl u))
  have a := map_closure_le (restrict c p) f
  rw [at_arg,sup_le_iff] at a
  apply le_of_app_le
  intro x
  rw [k,← absorb (e x) a.2]
  exact sup_le (app_mono a.1 le_rfl) (app_mono (le_closure _ _) le_rfl)

end Domain
end Dependent
end Hstar.Observation.Completion
