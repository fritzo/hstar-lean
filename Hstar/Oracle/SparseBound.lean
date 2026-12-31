module

public import Hstar.Oracle.SparseAdjoint
import Hstar.Oracle.Certificates
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Negative names as the evaluation instances of adjunction -/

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

def Names (x p : Completion) := p = annihilator x

theorem Names.dual (a : Names x p) (b : Names y q) : x ≤ y ↔ q ≤ p := by
  rw [a,b,annihilator_le_iff]

theorem Names.left (a : Names x p) (b : Names y p) : x = y :=
  le_antisymm ((a.dual b).mpr le_rfl) ((b.dual a).mpr le_rfl)

theorem Names.right (a : Names x p) (b : Names x q) : p = q :=
  Eq.trans a (Eq.symm b)

theorem Names.zero (a : Names x p) : p ⋅ y = BOT ↔ y ≤ x := by
  rw [a,annihilator_apply_eq_bot]

theorem Names.reject (a : Names x p) : p ⋅ y = TOP ↔ ¬ y ≤ x := by
  rw [a]
  refine ⟨fun h k => ?_,annihilator_apply_of_not_le⟩
  exact Behavior.bot_ne_top (embedding.injective ((annihilator_apply_of_le k).symm.trans h))

theorem Names.check (a : Names x p) : f ≤ p ↔ f ⋅ x = BOT := by
  rw [a,le_annihilator_iff]

theorem Names.pi (a : Names x p) (f g : Completion) :
    f ≤ p ⊔ g ↔ ∀ y, y ≤ x → f ⋅ y ≤ g ⋅ y := by
  constructor
  · intro h y k
    have t := app_mono h (le_refl y)
    rwa [sup_app,a.zero.mpr k,sup_eq_right.mpr (embed_bot_le _)] at t
  intro h
  apply le_of_app_le
  intro y
  rw [sup_app]
  by_cases k : y ≤ x
  · exact (h y k).trans le_sup_right
  rw [a.reject.mpr k]
  exact (le_embed_top _).trans le_sup_left

theorem evaluation : Adj (C ⋅ I ⋅ x) (J ⋅ p ◆ K) ↔ Names x p := by
  have a : Adj (C ⋅ I ⋅ x) (J ⋅ (annihilator x) ◆ K) := by
    intro f y
    rw [tran_apply,identity_apply,comp_apply,j_apply]
    exact (Principal.arr_iff f x y).symm
  refine ⟨fun b => ?_,fun b => by rw [b]; exact a⟩
  have k := congrArg (fun v => v ⋅ BOT) (b.right a)
  have z : K ⋅ BOT = BOT := by
    apply ext_app; intro y; rw [k_apply,bot_apply]
  simpa only [Names,comp_apply,j_apply,z,sup_eq_left.mpr (embed_bot_le _)] using k

theorem Adj.pull (a : Adj f g) (b : Names x p) : Names (g ⋅ x) (p ◆ f) := by
  apply ext_app
  intro y
  rw [comp_apply]
  by_cases k : y ≤ g ⋅ x
  · rw [b.zero.mpr ((a ..).mpr k),annihilator_apply_of_le k]
  rw [b.reject.mpr (mt (a ..).mp k),annihilator_apply_of_not_le k]

theorem adj_names : Adj f g ↔ ∀ x p, Names x p → Names (g ⋅ x) (p ◆ f) := by
  refine ⟨fun a _ _ => a.pull,fun h x y => ?_⟩
  rw [← (h y _ rfl).zero,comp_apply,annihilator_apply_eq_bot]

open Reflection.Complement (div_zero div_top)

theorem names_iff : Names x p ↔ p ⋅ x = BOT ∧ I ≤ K ⋅ x ⊔ p ∧ D ◆ p = p := by
  constructor
  · intro a
    refine ⟨a.zero.mpr le_rfl,?_,?_⟩
    · rw [sup_comm,a.pi]
      intro y k
      rwa [identity_apply,k_apply]
    apply ext_app
    intro y
    rw [comp_apply]
    by_cases k : y ≤ x
    · rw [a.zero.mpr k,div_zero]
    exact ((div_top _).mpr (mt a.zero.mp k)).trans (a.reject.mpr k).symm
  rintro ⟨i,j,k⟩
  apply ext_app
  intro y
  by_cases h : p ⋅ y = BOT
  · have e := app_mono j (le_refl y)
    rw [identity_apply,sup_app,k_apply,h,sup_eq_left.mpr (embed_bot_le _)] at e
    exact h.trans (annihilator_apply_of_le e).symm
  have l := congrArg (fun r => r ⋅ y) k
  rw [comp_apply,(div_top _).mpr h] at l
  exact l.symm.trans (annihilator_apply_of_not_le (fun w =>
    h (le_antisymm ((app_mono le_rfl w).trans_eq i) (embed_bot_le _)))).symm

end Sparse
end Dependent
end Hstar.Observation.Completion
