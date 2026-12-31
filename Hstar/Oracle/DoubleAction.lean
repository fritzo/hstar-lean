module

public import Hstar.Oracle.DoubleName
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.SparseSeeds

/-! # Computing inside the double annihilator image

Though no term decodes, two short composition patterns implement every
program action and application on representations.
-/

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
namespace Sparse
variable {f g h k x y p q : Completion}
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def act (u v : Completion) := u ◆ B ⋅ v ◆ B

theorem act_at (u v k : Completion) : act u v ⋅ k = u ⋅ (v ◆ B ⋅ k) := by
  rw [act,comp_apply,comp_apply]
  rfl

theorem map (f x : Completion) : box ⋅ (f ⋅ x) = box ⋅ x ◆ C ⋅ B ⋅ f := by
  apply ext_app
  intro k
  rw [comp_apply,tran_apply,box_at,box_at]
  change _ = D ⋅ ((k ◆ f) ⋅ x)
  rw [comp_apply]

theorem act_box (f x : Completion) : act (box ⋅ f) (box ⋅ x) = box ⋅ (f ⋅ x) := by
  apply ext_app
  intro k
  rw [act_at,box_at,comp_apply,box_at,box_at]
  change D ⋅ (D ⋅ ((k ◆ f) ⋅ x)) = _
  rw [comp_apply]
  have w := congrArg (fun z => z ⋅ k) (binary (f ⋅ x))
  rwa [comp_apply,box_at] at w

/-- Acting by a raw program on a test is precomposition on its callbacks. -/
def call (u v : Term) := u ∙ (Term.b ▹ v) ∙ Term.b

theorem call_at (u v : Term) : value (call u v) = act (value u) (value v) := by
  rw [call,value_comp,value_comp,value_app]
  rfl

def wrap (t : Term) := ((Term.app .b .div) ∙ (.c ▹ .identity)) ▹ t

theorem wrap_at (t : Term) : value (wrap t) = box ⋅ value t := by
  rw [wrap,value_app,term]

theorem call_wrap (t u : Term) : value (call (wrap t) (wrap u)) = value (wrap (t ▹ u)) := by
  rw [call_at,wrap_at,wrap_at,act_box,wrap_at,value_app]

theorem unbox_le (t u : Term) : value (wrap t) ≤ value (wrap u) ↔ value t ≤ value u := by
  rw [wrap_at,wrap_at,order]

theorem unbox_eq (t u : Term) : value (wrap t) = value (wrap u) ↔ value t = value u := by
  rw [wrap_at,wrap_at]
  exact injective.eq_iff

theorem box_hit (x k : Completion) : box ⋅ x ⋅ k = BOT ↔ k ⋅ x = BOT := by
  rw [box_at,name_bot.zero]
  exact ⟨fun h => le_antisymm h (embed_bot_le _),fun h => h.le⟩

end Sparse
end Dependent
end Hstar.Observation.Completion
