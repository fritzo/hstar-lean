module

public import Hstar.Oracle.DoubleAction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TestBand

/-! # Independent choice loses sharing under double annihilation -/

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

def challenge := C ⋅ (S ⋅ I ⋅ (C ⋅ (C ⋅ I ⋅ BOT) ⋅ I)) ⋅ BOT

theorem challenge_at (x : Completion) :
    challenge ⋅ x = x ⋅ (x ⋅ BOT ⋅ I) ⋅ BOT := by
  simp only [challenge,tran_apply,subs_apply,identity_apply]

theorem choice_gap : box ⋅ K ⊔ box ⋅ (K ⋅ I) < box ⋅ (K ⊔ K ⋅ I) := by
  refine lt_of_le_not_ge (sup_le (order.mpr le_sup_left) (order.mpr le_sup_right)) ?_
  intro h
  have e := app_mono h (le_refl challenge)
  have l : box ⋅ K ⋅ challenge = BOT := (box_hit ..).mpr (by rw [challenge_at,k_apply,k_apply])
  have r : box ⋅ (K ⋅ I) ⋅ challenge = BOT :=
    (box_hit ..).mpr (by rw [challenge_at,k_apply,identity_apply])
  rw [sup_app,l,r,sup_idem] at e
  have i := (box_hit ..).mp (le_antisymm e (embed_bot_le _))
  simp only [challenge_at,sup_app,k_apply,identity_apply,sup_eq_right.mpr (embed_bot_le _)] at i
  exact bot_ne_id (le_antisymm (embed_bot_le _) (le_sup_left.trans_eq i))

/-- Joining inside the representation uses ordinary application twice. -/
theorem combine (x y : Completion) :
    act (act (box ⋅ J) (box ⋅ x)) (box ⋅ y) = box ⋅ (x ⊔ y) := by
  rw [act_box,act_box,j_apply]

end Sparse
end Dependent
end Hstar.Observation.Completion
