module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.SparseAdjoint
import Hstar.Oracle.Certificates
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.HeightLimit
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.TestBand

/-! # Double annihilation embeds information but has no program decoder -/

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

def box := B ⋅ D ◆ C ⋅ I

theorem term : value ((Term.app .b .div).comp (.c ▹ .identity)) = box := by
  simp only [value_comp,value_app]
  rfl

theorem box_at (x f : Completion) : box ⋅ x ⋅ f = D ⋅ (f ⋅ x) := by
  rw [box,comp_apply]
  change (D ◆ C ⋅ I ⋅ x) ⋅ f = _
  rw [comp_apply,tran_apply,identity_apply]

theorem double (x : Completion) : box ⋅ x = annihilator (annihilator x) := by
  rw [box,comp_apply]
  exact Names.double (x := x) (p := annihilator x) rfl

theorem order : box ⋅ x ≤ box ⋅ y ↔ x ≤ y := by
  rw [double,double,annihilator_le_iff,annihilator_le_iff]

theorem injective : Function.Injective (app box) := fun _ _ h =>
  le_antisymm (order.mp h.le) (order.mp h.ge)

theorem binary (x : Completion) : D ◆ (box ⋅ x) = box ⋅ x :=
  (names_iff.mp (show Names (annihilator x) (box ⋅ x) from double x)).2.2

theorem strict_of_zero (a : f ⋅ x = BOT) : f ⋅ BOT = BOT :=
  le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans_eq a) (embed_bot_le _)

theorem no_cast (a : f ⋅ x = BOT) (k : D ◆ p = p) : f ⋅ p ≠ I :=
  fun b => bot_ne_id ((strict_test (strict_of_zero a) k b.le).symm.trans b)

theorem no_decoder : ¬ ∃ r, ∀ x, r ⋅ (box ⋅ x) = x := by
  rintro ⟨r,k⟩
  exact no_cast (k BOT) (binary I) (k I)

theorem no_retraction : ¬ ∃ r, r ◆ box = I := by
  rintro ⟨r,k⟩
  exact no_decoder ⟨r,fun x => by rw [← comp_apply,k,identity_apply]⟩

theorem no_right : ¬ Adj box f :=
  fun h => by
    have i : box ⋅ BOT ≤ BOT := (h ..).mpr (embed_bot_le _)
    have j := (name_bot.reject (y := I)).mpr (fun k => bot_ne_id (le_antisymm (embed_bot_le _) k))
    have l := app_mono i (le_refl (K ⋅ I))
    rw [box_at,k_apply,bot_apply,j] at l
    exact bot_ne_top (le_antisymm (embed_bot_le _) l)

theorem no_left : ¬ Adj f box := by
  intro a
  apply no_decoder
  refine ⟨f,fun x => le_antisymm ((a ..).mpr le_rfl) ?_⟩
  exact order.mp ((a ..).mp le_rfl)

end Sparse
end Dependent
end Hstar.Observation.Completion
