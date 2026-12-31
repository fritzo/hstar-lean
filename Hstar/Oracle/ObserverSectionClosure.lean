module

public import Hstar.Oracle.ObserverQuantifier
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverLift

/-! # No dual parameter for closure-valued families -/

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
variable {f g h x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

def Fibers (r d : Completion) := ∀ x, Has r x → V ⋅ (d ⋅ x) = d ⋅ x

theorem direct (k : Sparse.Names (r ⋅ BOT) q) (d : Completion) :
    product r q (L ◆ d) = L ⋅ (r ◆ S ⋅ d) := by
  have i : fails q (L ◆ d) = BOT := by
    apply ext_app
    intro f
    rw [fails,comp_apply,bot_apply,k.zero]
    apply le_of_app_le
    intro x
    rw [subs_apply,tran_apply,comp_apply,lift_at,comp_apply,bot_apply]
    exact embed_bot_le _
  rw [product,i,raw,lift_eq]

variable (a : Code r) (k : Fibers r d)
include a k

theorem section_closed : V ⋅ (r ◆ S ⋅ d) = r ◆ S ⋅ d := by
  rw [← raw]
  exact (lifted a k).closed

theorem section_iff : (r ◆ S ⋅ d) ⋅ f = f ↔
    r ⋅ f = f ∧ ∀ x, Has r x → d ⋅ x ⋅ (f ⋅ x) = f ⋅ x := by
  rw [← raw,(lifted a k).fix]
  simp only [comp_apply,lift_at,identity_apply]

theorem section_lam : (r ◆ S ⋅ d) ⋅ (r ⋅ f) = r ⋅ f ↔
    ∀ x, Has r x → d ⋅ x ⋅ (f ⋅ x) = f ⋅ x := by
  rw [section_iff a k,idempotent a.closed,and_iff_right rfl]
  exact forall_congr' fun x => forall_congr' fun j => by rw [j.eval a]

theorem section_least :
    IsLeast {f | r ⋅ f = f ∧ ∀ x, Has r x → d ⋅ x ⋅ (f ⋅ x) = f ⋅ x} (r ⋅ (S ⋅ d ⋅ BOT)) := by
  have c := section_closed a k
  refine ⟨(section_iff a k).mp ?_,?_⟩
  · rw [← comp_apply r (S ⋅ d),idempotent c]
  intro f h
  exact (comp_apply ..).ge.trans ((app_mono le_rfl (embed_bot_le _)).trans_eq
    ((section_iff a k).mpr h))

end Domain
end Dependent
end Hstar.Observation.Completion
