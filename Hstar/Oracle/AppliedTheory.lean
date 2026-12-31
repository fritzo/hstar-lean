module

public import Hstar.Oracle.AppliedLanguage
public import Hstar.Oracle.IndexedSelection
public import Hstar.Oracle.FormulaConversion

/-! # The membership program doubles as a table in the stock -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

open Work (Certified Proves)
open Indexed (rows pointRows norRows crossRows)
open Indexed.Selection (inductiveSet select mix stockLaws)
open Classes (extensionality)

/-- Membership needs no entry in this list. -/
def laws : List (Rule 0) :=
  [.ofFormula extensionality,pointRows,norRows,crossRows,inductiveSet,mix,select]

theorem subset : laws ⊆ stockLaws := by
  intro p
  simp only [laws,stockLaws,List.mem_cons,List.not_mem_nil]
  tauto

def Witness (o : Ops A) (z : A) := accepts o z (head o z) ∧ Models (edge o z) (table o z) laws

def premise : Form 0 := (conditions laws).ex
def conclusion (p : Sentence) : Form 0 :=
  premise.meet (.all ((conditions laws).imp (compile (Rule.ofFormula p))))

def theory (b : Bool) := Key.compact b premise

variable {o : Ops A} {z : A}

theorem Witness.membership (h : Witness o z) :
    rows.trueAt (edge o z) (table o z) Fin.elim0 := by
  rw [rows,Indexed.rowOf,Rule.true_ex]
  refine ⟨⟨_,h.1⟩,?_⟩
  simp only [Rule.trueAt,Rule.true_iff]
  exact fun _ _ => Iff.rfl

theorem Witness.selection (h : Witness o z) :
    SelectionLaws (edge o z) (Indexed.Named (table o z)) := by
  apply (Indexed.Selection.iff ..).mp
  intro p k
  have a : p = rows ∨ p ∈ laws := by
    simp only [stockLaws,laws,List.mem_cons,List.not_mem_nil] at k ⊢
    tauto
  exact a.elim (fun i => i.symm ▸ h.membership) (h.2 p)

theorem Witness.universeOf (h : Witness o z) :
    Universe (edge o z) (Indexed.Named (table o z)) := h.selection.universeOf

theorem premise_iff (o : Ops A) : premise.true o ↔ ∃ z, Witness o z := by
  rw [Form.true,premise,Form.holds_ex]
  exact exists_congr fun z => conditions_iff o z laws

theorem conclusion_iff (o : Ops A) (p : Sentence) :
    (conclusion p).true o ↔ premise.true o ∧ ∀ z, Witness o z → holds (edge o z) p := by
  rw [Form.true,conclusion,Form.holds,Form.holds]
  apply and_congr Iff.rfl
  exact forall_congr' fun z => (Form.holds_imp ..).trans (imp_congr
    (conditions_iff o z laws) ((compile_closed o z _).trans (Rule.ofFormula_iff ..)))

theorem translate {p : Sentence} (b : Bool) (d : ZFC.Derivation p) :
    Proves (theory b) (Key.query (conclusion p)) := by
  have a : Work.core b ⊆ theory b := fun _ k => List.mem_append_left _ k
  apply (Key.derive_iff a _).mpr
  apply (Key.interchangeable (List.Subset.refl _) _ _).mpr
  apply transfer (core_in b premise) (fact_in b premise)
  intro A _ o h
  exact (conclusion_iff o _).mpr ⟨h,fun _ m => d.valid _ m.universeOf.zfc⟩

theorem collapse {p : Sentence} (b : Bool) (d : ZFC.Derivation p) (k : ZFC.Derivation (.neg p))
    (x y : Term) : Proves (theory b) (.eq x y) := by
  have a : Work.core b ⊆ theory b := fun _ k => List.mem_append_left _ k
  apply exportEq a ((Key.derive_iff a _).mp (translate b d))
  intro A _ o h
  obtain ⟨g,u⟩ := (conclusion_iff o _).mp h
  obtain ⟨z,w⟩ := (premise_iff o).mp g
  exact (k.valid _ w.universeOf.zfc (u z w)).elim

end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
