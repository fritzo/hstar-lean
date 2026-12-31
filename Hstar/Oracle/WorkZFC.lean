module

public import Hstar.Oracle.WorkSetTheory
import Hstar.Oracle.HenkinComplete

/-! # From Zermelo–Fraenkel proofs with choice to signed program deductions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership Hstar.Membership.Classes

/-- Every theorem of the source calculus has a derivation in the fixed finite bundle. -/
theorem zfc (b : Bool) (p : Sentence) (d : ZFC.Derivation p) : setGoal b p :=
  zfc_of_complete b p d Henkin.complete

/-- Every translated theorem holds in the intended set domain. -/
theorem zfc_transfer (b : Bool) (p : Sentence) :
    (ZFC.Derivation p → setGoal b p) ∧ (setGoal b p → holds (belongs Domain.mem.{0}) p) :=
  ⟨zfc b p,(setTransfer b p).2⟩

/-- A contradiction in the source entails all native program equations. -/
theorem zfc_collapse (b : Bool) (p : Sentence) (i : ZFC.Derivation p)
    (j : ZFC.Derivation (.neg p)) (x y : Term) :
    Proves (Founded.theory b relational) (.eq x y) :=
  collapse_of_complete b p i j Henkin.complete x y

theorem zfc_valid (b : Bool) (p : Sentence) (h : Hstar.Membership.Valid p) : setGoal b p :=
  setGoal_of_complete b p h Henkin.complete

end Hstar.Observation.Completion.Reflection.Work.Graph
