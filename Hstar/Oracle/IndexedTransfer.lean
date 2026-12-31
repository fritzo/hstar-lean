module

public import Hstar.Oracle.FirstOrderMeaning
public import Hstar.Oracle.ZFCSource
public import Hstar.Oracle.IndexedTheory

/-! # Transfer from ordinary set-theoretic derivations

The target quantifies directly over sets. A second, external observer
on the same data supplies the stock needed for the two schemas.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership
open Work (Proves Certified)
variable {A : Type} {b : Bool} {p : Sentence}

def conditions : List (Rule 0) → Form 1
  | [] => guard (.var 0) (point (build 1) (.var 0))
  | a :: t => a.compile.meet (conditions t)

def premise := (conditions laws).ex
def conclusion (p : Sentence) :=
  premise.meet (.all ((conditions laws).imp (Rule.ofFormula p).compile))

def Witness (o : Ops A) (z : A) :=
  accepts o z (point o z) ∧ Models (edge o z) (table o z) laws

def single (z : A) : Fin 1 → A := Fin.cases z Fin.elim0

theorem compile_closed (o : Ops A) (z : A) (p : Rule 0) :
    p.compile.holds o (single z) ↔ p.trueAt (edge o z) (table o z) Fin.elim0 := by
  rw [← Rule.compile_iff]
  have k : single z = Rule.env o z Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    change z = Rule.env o z Fin.elim0 (Fin.last 0)
    rw [Rule.env,Fin.snoc_last]
  rw [k]

theorem conditions_iff (o : Ops A) (z : A) (t : List (Rule 0)) :
    (conditions t).holds o (single z) ↔ accepts o z (point o z) ∧ Models (edge o z) (table o z) t := by
  induction t with
  | nil =>
    simp only [conditions,Models,List.not_mem_nil,false_implies,implies_true,and_true]
    rfl
  | cons p t ih =>
    rw [conditions,Form.holds,compile_closed,ih]
    simp only [Models,List.forall_mem_cons]
    exact and_left_comm

theorem premise_iff (o : Ops A) : premise.true o ↔ ∃ z, Witness o z := by
  rw [Form.true,premise,Form.holds_ex]
  exact exists_congr fun z => conditions_iff o z laws

theorem conclusion_iff (o : Ops A) (p : Sentence) :
    (conclusion p).true o ↔ premise.true o ∧ ∀ z, Witness o z → holds (edge o z) p := by
  rw [Form.true,conclusion,Form.holds,Form.holds]
  apply and_congr Iff.rfl
  exact forall_congr' fun z => (Form.holds_imp ..).trans (imp_congr
    (conditions_iff o z laws) ((compile_closed o z _).trans (Rule.ofFormula_iff ..)))

theorem Witness.zfc {o : Ops A} {z : A} (m : Witness o z) : ZFC (edge o z) :=
  ((laws_iff _ _).mp m.2).zfc

theorem translate (b : Bool) (d : ZFC.Derivation p) :
    Proves (theory b premise) (claim (conclusion p)) := by
  apply transfer (core_in b premise) (fact_in b premise)
  intro A _ o h
  exact (conclusion_iff o _).mpr ⟨h,fun _ m => d.valid _ m.zfc⟩

theorem collapse (b : Bool) (i : ZFC.Derivation p) (j : ZFC.Derivation (.neg p))
    (x y : Term) : Proves (theory b premise) (.eq x y) := by
  apply exportEq (core_in b premise) (translate b i)
  intro A _ o h
  obtain ⟨k,a⟩ := (conclusion_iff o _).mp h
  obtain ⟨z,m⟩ := (premise_iff o).mp k
  exact (j.valid _ m.zfc (a z m)).elim

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
