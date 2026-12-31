module

public import Hstar.Oracle.ObserverSectionClosure
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.ObserverOrbit
import Hstar.Oracle.UniqueProjection

/-! # The least program inhabiting a dependent family of pre-fixed points -/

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
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem pre_iff (f x : Completion) : V ⋅ f ⋅ x = x ↔ f ⋅ x ≤ x :=
  ⟨fun k => by have i := map_closure_le f x; rwa [k] at i,closure_fixed⟩

theorem pre_fibers (r d : Completion) : Fibers r (V ◆ d) := by
  intro x _
  rw [comp_apply,closure_closed]

theorem pre_section (a : Code r) (d f : Completion) :
    (r ◆ S ⋅ (V ◆ d)) ⋅ f = f ↔ r ⋅ f = f ∧
      ∀ x, Has r x → d ⋅ x ⋅ (f ⋅ x) ≤ f ⋅ x := by
  rw [section_iff a (pre_fibers r d)]
  simp only [comp_apply,pre_iff]

theorem pre_least (a : Code r) (d : Completion) :
    IsLeast {f | r ⋅ f = f ∧ ∀ x, Has r x → d ⋅ x ⋅ (f ⋅ x) ≤ f ⋅ x} (r ⋅ (Y ◆ d)) := by
  have h : S ⋅ (V ◆ d) ⋅ BOT = Y ◆ d := by
    apply ext_app
    intro x
    rw [subs_apply,comp_apply,comp_apply,bot_apply,UniqueFix.closure_bot]
  simpa only [h,comp_apply,pre_iff] using section_least a (pre_fibers r d)

theorem section_all (d : Completion) (k : ∀ x, V ⋅ (d ⋅ x) = d ⋅ x) :
    V ⋅ (S ⋅ d) = S ⋅ d := by
  have e : I ◆ S ⋅ d = S ⋅ d := by
    apply ext_app
    intro z
    rw [comp_apply,identity_apply]
  rw [← e]
  exact section_closed whole (fun x _ => k x)

theorem principal_Y : IsLeast {f | ∀ x, x ⋅ (f ⋅ x) ≤ f ⋅ x} Y := by
  have i : Y ◆ I = Y := by
    apply ext_app; intro z; rw [comp_apply,identity_apply]
  simpa only [i,identity_apply,true_and,has_whole,forall_const] using pre_least whole I

theorem dependent_Y :
    pi I TOP (L ◆ V) = L ⋅ (S ⋅ V) ∧
    IsLeast {f | Has (pi I TOP (L ◆ V)) f} Y := by
  have e : I ◆ S ⋅ V = S ⋅ V := by
    apply ext_app; intro z; rw [comp_apply,identity_apply]
  rw [lifted_pi,e]
  refine ⟨rfl,?_⟩
  have k (f : Completion) : Has (L ⋅ (S ⋅ V)) f ↔ ∀ x, x ⋅ (f ⋅ x) ≤ f ⋅ x := by
    rw [has_lift]
    constructor
    · intro h x
      have l := congrArg (fun v => v ⋅ x) h
      rw [subs_apply] at l
      exact (pre_iff ..).mp l
    intro h
    apply ext_app
    intro x
    rw [subs_apply,pre_iff]
    exact h x
  simpa only [k] using principal_Y

end Domain
end Dependent
end Hstar.Observation.Completion
