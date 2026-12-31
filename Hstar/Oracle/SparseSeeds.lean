module

public import Hstar.Oracle.SparseBound
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.KernelBinder
import Hstar.Oracle.Certificates

/-! # Seeds and structural rules for sparse duality -/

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
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
open Reflection.Complement (div_zero div_top)

theorem name_bot : Names BOT D := by
  apply ext_app
  intro x
  by_cases h : x ≤ BOT
  · rw [annihilator_apply_of_le h,le_antisymm h (embed_bot_le _),div_zero]
  rw [annihilator_apply_of_not_le h,(div_top _).mpr (fun k => h k.le)]

theorem name_top : Names TOP BOT := by
  apply ext_app
  intro x
  rw [bot_apply,annihilator_apply_of_le (le_embed_top _)]

theorem name_id : Names I (Y ◆ SEMI) := Kernel.identity_test

theorem unit : Adj I I := by
  intro x y
  rw [identity_apply,identity_apply]

theorem constants : Adj K (C ⋅ I ⋅ BOT) := by
  intro x y
  rw [tran_apply,identity_apply]
  constructor
  · intro h
    exact (k_apply x BOT).ge.trans (app_mono h le_rfl)
  intro h
  apply le_of_app_le
  intro z
  rw [k_apply]
  exact h.trans (app_mono le_rfl (embed_bot_le _))

theorem evaluate_top : Adj (C ⋅ I ⋅ TOP) K := by
  have a := evaluation.mpr name_top
  have k : J ⋅ BOT ◆ K = K := by
    apply ext_app
    intro x
    rw [comp_apply,j_apply,sup_eq_right.mpr (embed_bot_le _)]
  rwa [k] at a

theorem Names.arrow (a : Names x p) (b : Names y q) :
    Names (p ⊔ K ⋅ y) (q ◆ (C ⋅ I ⋅ x)) := by
  have e := (evaluation.mpr a).pull b
  rwa [comp_apply,j_apply] at e

theorem Names.inf (a : Names x p) (b : Names y q) : Names (x ⊓ y) (p ⊔ q) := by
  rw [Names,annihilator_inf,a,b]

theorem Names.join (a : Names x p) (b : Names y q) (z : Completion) :
    z ≤ p ⊔ q ↔ ∀ w, w ≤ x → w ≤ y → z ⋅ w = BOT := by
  rw [a.pi]
  constructor
  · exact fun h w i j => le_antisymm ((h w i).trans_eq (b.zero.mpr j)) (embed_bot_le _)
  intro h w i
  by_cases j : w ≤ y
  · rw [h w i j]
    exact embed_bot_le _
  rw [b.reject.mpr j]
  exact le_embed_top _

theorem Names.post (a : Adj f g) (b : Names h p) : Names (g ◆ h) (p ◆ (B ⋅ f)) :=
  a.post.pull b

theorem Names.pre (a : Adj f g) (b : Names h p) :
    Names (h ◆ f) (p ◆ (C ⋅ B ⋅ g)) := by
  have e := a.pre.pull b
  rw [tran_apply] at e
  exact e

theorem Adj.name_right (a : Adj f g) : Names g (Y ◆ SEMI ◆ (B ⋅ f)) := by
  have h := Names.post a name_id
  rw [show g ◆ I = g by apply ext_app; intro z; rw [comp_apply,identity_apply]] at h
  rwa [show Y ◆ SEMI ◆ B ⋅ f = (Y ◆ SEMI) ◆ B ⋅ f by
    apply ext_app; intro z; simp only [comp_apply]]

theorem Adj.name_left (a : Adj f g) : Names f (Y ◆ SEMI ◆ (C ⋅ B ⋅ g)) := by
  have h := Names.pre a name_id
  rw [show I ◆ f = f by apply ext_app; intro z; rw [comp_apply,identity_apply]] at h
  rwa [show Y ◆ SEMI ◆ C ⋅ B ⋅ g = (Y ◆ SEMI) ◆ C ⋅ B ⋅ g by
    apply ext_app; intro z; simp only [comp_apply]]

theorem Names.double (a : Names x p) : Names p (D ◆ C ⋅ I ⋅ x) := by
  have k := a.arrow name_bot
  have h : K ⋅ BOT = BOT := by
    apply ext_app; intro z; rw [k_apply,bot_apply]
  rwa [h,sup_eq_left.mpr (embed_bot_le _)] at k

end Sparse
end Dependent
end Hstar.Observation.Completion
