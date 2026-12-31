module

public import Hstar.Oracle.ObserverType
public import Hstar.Oracle.SparseBound
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.TestBand

/-! # Membership as comparison with a singleton -/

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
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I
open Sparse

def single (x : Completion) := restrict (J ⋅ x) (annihilator x)

theorem join_closed (x : Completion) : V ⋅ (J ⋅ x) = J ⋅ x := by
  apply closure_of_extensive
  · intro y
    rw [j_apply]
    exact le_sup_right
  intro y
  rw [j_apply,j_apply,← sup_assoc,sup_idem]

theorem single_code (x : Completion) : Code (single x) := by
  apply capped (join_closed _) (u := x) rfl
  rw [j_apply,sup_idem]

theorem single_iff : Has (single x) y ↔ y = x := by
  rw [single,has_cap (u := x) rfl,j_apply,sup_eq_right]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem at_single : f ≤ single x ⋅ g ↔ f ⋅ x ≤ g ⋅ x := by
  rw [(single_code _).upper]
  simp only [single_iff,forall_eq]

theorem Code.single_le (a : Code r) : r ≤ single x ↔ Has r x := by
  rw [a.subtype (single_code _)]
  simp only [single_iff,forall_eq]

theorem criterion : f ≤ single x ↔ C ⋅ f ⋅ x ≤ E ⋅ x := by
  rw [← least_U (single_code _),(classify_code _).single_le,apply_U,has_hull]

theorem single_at (x f : Completion) : single x ⋅ f = annihilator x ⊔ K ⋅ (f ⋅ x) := by
  apply le_antisymm
  · exact (Principal.arr_iff ..).mpr (Has.eval (single_code _) (single_iff.mpr rfl) f).le
  rw [at_single,sup_app,annihilator_apply_of_le le_rfl,k_apply,sup_eq_right.mpr (embed_bot_le _)]

theorem discrete : single x ≤ single y ↔ y = x :=
  (single_code x).single_le.trans single_iff

theorem no_single : ¬ ∃ g, ∀ x, g ⋅ x = single x := by
  rintro ⟨g,h⟩
  have k := app_mono (le_refl g) (embed_bot_le I)
  rw [h,h,discrete] at k
  exact bot_ne_id k.symm

theorem singleton_law : Names x p ↔ restrict (J ⋅ x) p = single x := by
  refine ⟨fun k => by rw [k]; rfl,fun k => ?_⟩
  have i (q : Completion) : restrict (J ⋅ x) q ⋅ BOT = q := by
    apply ext_app; intro y; rw [at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]
  exact ((i p).symm.trans (congrArg (fun z => z ⋅ BOT) k)).trans (i _)

end Domain
end Dependent
end Hstar.Observation.Completion
