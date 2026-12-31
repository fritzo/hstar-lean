module

public import Hstar.Oracle.ClassDomain
public import Hstar.Oracle.IndexedSelection
import Hstar.Oracle.SelectionModel
public import Hstar.Oracle.StageFormula
import Hstar.Oracle.StageModel
import Hstar.Oracle.IndexedZFC

/-! # From the eight laws to set theory and observer induction -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
namespace Selection
variable {A : Type}

open Work (Certified Proves)
def premise : Form 0 := (conditions stockLaws).ex

def withStages : Form 0 := ((conditions stockLaws).meet Clock.existsStages).ex

theorem weaker (o : Ops A) (z : A) (k : (conditions stockLaws).holds o (single z)) :
    Witness o z := by
  obtain ⟨i,t⟩ := (conditions_iff ..).mp k
  exact ⟨i,(laws_iff ..).mpr ((iff ..).mp t).universeOf⟩

theorem entails (o : Ops A) (i : premise.true o) : Indexed.premise.true o := by
  obtain ⟨z,k⟩ := (Form.holds_ex ..).mp i
  exact (premise_iff _).mpr ⟨z,weaker o z k⟩

theorem entails_stages (o : Ops A) (i : withStages.true o) : Clock.premise.true o := by
  obtain ⟨z,k,l⟩ := (Form.holds_ex ..).mp i
  exact (Clock.premise_iff _).mpr ⟨z,weaker o z k,(Clock.exists_iff ..).mp l⟩

theorem sound (b : Bool) : Certified (theory b premise) := by
  obtain ⟨z,i,_,g⟩ := intended
  exact certified.mpr ((Form.holds_ex ..).mpr ⟨z,(conditions_iff ..).mpr ⟨i,g.1⟩⟩)

theorem stages_ok (b : Bool) : Certified (theory b withStages) := by
  obtain ⟨z,i,a,g⟩ := intended
  have d := (conditions_iff ..).mpr ⟨i,g.1⟩
  exact certified.mpr ((Form.holds_ex ..).mpr ⟨z,d,
    (Clock.exists_iff ..).mpr (realize_stages (weaker concrete z d) a)⟩)

theorem zfc (b : Bool) (p : Sentence) :
    let goal := Proves (theory b premise) (claim (conclusion p))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  refine ⟨fun d => transfer (core_in b _) (fact_in b _) ?_,fun d => ?_⟩
  · intro A _ o k
    exact (conclusion_iff o _).mpr ⟨entails o k,fun _ m => d.valid _ m.zfc⟩
  obtain ⟨z,m,_,k⟩ := Indexed.intended
  exact (k p).mp (((conclusion_iff concrete p).mp (claim_iff.mp (d.sound (sound b)))).2 z m)

theorem stages (b : Bool) : Proves (theory b withStages) (claim Clock.premise) :=
  transfer (core_in b _) (fact_in b _) entails_stages

end Selection
end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
