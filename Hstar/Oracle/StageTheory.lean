module

public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.IndexedZFC
public import Hstar.Oracle.StageFormula
import Hstar.Oracle.StageModel

/-! # A single existence assertion for sets and observable recursion -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Clock
open Hstar.Membership Hstar.Membership.Classes
open Work (Proves Certified Bundle)
variable {b : Bool} {s : Bundle} {p : Sentence}

theorem sound (b : Bool) : Certified (theory b premise) := by
  obtain ⟨z,m,d,_⟩ := intended
  exact certified.mpr ((premise_iff _).mpr ⟨z,m,realize_stages m d⟩)

theorem weaker (h : Work.core b ⊆ s) (m : fact premise ∈ s) :
    Proves s (claim Indexed.premise) := by
  apply transfer h m
  intro A _ o k
  obtain ⟨z,i,_⟩ := (premise_iff o).mp k
  exact (Indexed.premise_iff o).mpr ⟨z,i⟩

theorem translate (h : Work.core b ⊆ s) (m : fact premise ∈ s) (d : ZFC.Derivation p) :
    Proves s (claim (conclusion p)) :=
  derive h (weaker h m) fun o i => (conclusion_iff o _).mpr ⟨i,fun _ j => d.valid _ j.zfc⟩

theorem zfc (b : Bool) (p : Sentence) :
    let goal := Proves (theory b premise) (claim (conclusion p))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  refine ⟨translate (core_in b _) (fact_in b _),fun d => ?_⟩
  obtain ⟨z,m,_,k⟩ := intended
  exact (k p).mp (((conclusion_iff concrete p).mp (claim_iff.mp (d.sound (sound b)))).2 z m)

local notation "v" i => Exp.var i
local notation "Y" => Term.leastFixedPoint

def inductionLaw : Form 0 := .all (.all
  (.imp (.all (.imp (holdsAt 1 (v 0)) (holdsAt 1 (.ap (v 2) (v 0)))))
    (holdsAt 0 (.post Y (v 1)))))

theorem inductionLaw_iff {A : Type} (o : Ops A) : inductionLaw.true o ↔ Induction o := by
  simp only [inductionLaw,Form.true,Form.holds,Form.holds_imp]
  rfl

theorem derive_induction (h : Work.core b ⊆ s) (m : fact premise ∈ s) :
    Proves s (claim inductionLaw) :=
  transfer h m fun o i => (inductionLaw_iff o).mpr (induction o i)

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Clock
