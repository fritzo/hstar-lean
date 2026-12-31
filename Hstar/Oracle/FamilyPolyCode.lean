module

public import Hstar.Oracle.FamilyPolyNormal
public import Hstar.Oracle.RestrictionCap
public import Hstar.Oracle.SingletonMaximum
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.RestrictionOperations

/-! # Canonical polymorphic endomorphisms form a small type -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
namespace Observer
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "L" => (Term.c ▹ Term.b)
local notation "E" => (Term.c ▹ Term.identity)
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
variable {r t v w : Term} {g a c : Ty} {x y z : A}


namespace Normal
local infixl:70 " •ₑ " => Exp.ap

def mem (r x : Exp n) : Form n := Collection.le (Restriction.Four.comp (.post E x) r) (.post E x)

def endo (f : Exp n) : Form n :=
  let r : Exp (n + 1) := .var 0
  let x : Exp (n + 2) := .var 0
  let a : Exp (n + 2) := .var 1
  .all (.imp (.eq (.post U r) r) (.all
    (.imp (mem a x) (mem a (f.rename (fun i => i.succ.succ) •ₑ a •ₑ x)))))

def description (r : Exp n) : Form n :=
  .meet (.eq (.post U r) r)
    (.all (.iff (mem (r.rename Fin.succ) (.var 0))
      (.meet (endo (.var 0)) (.eq (.post normal (.var 0)) (.var 0)))))

def smallEndos : Form 0 := .ex (description (.var 0))

def representative := U ▹ Restriction.capTerm Dependent.Domain.Spell.maximumName tighten

def Describes (o : Ops A) (r : A) := o.post U r = r ∧
  ∀ f, Restriction.At o r f ↔ Endo o f ∧ o.post normal f = f

section
variable (d : Restriction.Base b s) (m : Interprets o s)
include d m

theorem mem_iff (r x : Exp n) (v : Fin n → A) :
    (mem r x).holds o v ↔ Restriction.At o (r.run o v) (x.run o v) :=
  ((d.model m).at_criterion (d.collection.interpret m) (f := r.run o v) (x := x.run o v)).symm

theorem endo_at (f : Exp n) (v : Fin n → A) :
    (endo f).holds o v ↔ Endo o (f.run o v) := by
  simp only [endo,Form.holds,Form.holds_imp,mem_iff d m,Exp.run,Exp.run_rename]
  rfl

theorem describes (r : Exp n) (v : Fin n → A) :
    (description r).holds o v ↔ Describes o (r.run o v) := by
  simp only [description,Form.holds,Form.holds_iff,mem_iff d m,endo_at d m,Exp.run,Exp.run_rename]
  rfl

theorem exists_code : ∃ r, Describes o r := by
  obtain ⟨r,k,h⟩ := d.exists_cap m (o.const maximum) (o.const tighten)
  refine ⟨r,k,fun f => ?_⟩
  rw [h,m.point,characterize d m]

theorem represents (i : Collection.Name o (o.const maximum)
    (o.const Dependent.Domain.Spell.maximumName)) :
    Describes o (o.const representative) := by
  have a := d.model m
  rw [representative,m.ap,m.point,Restriction.Base.cap_term m]
  refine ⟨a.idempotent _,fun f => ?_⟩
  rw [a.at_iff,d.has_cap m,(i f).1,m.point,characterize d m]

end

theorem proof (d : Restriction.Base b s) : Proves s (claim smallEndos) := by
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  obtain ⟨r,i⟩ := exists_code d m
  rw [Form.true,smallEndos,Form.holds_ex]
  exact ⟨r,(describes d m ..).mpr i⟩

theorem explicit : Describes concrete (DataTerms.value representative) := by
  have d := Restriction.supports false
  have m := certified_interpretation (Restriction.sound false)
  apply represents d m
  intro y
  have k := Dependent.Domain.Spell.maximum_name
  have j : DataTerms.value maximum =
      Completion.comp (app (app (embed (Algebra.denote Term.c))
        (embed (Algebra.denote I))) (embed (Algebra.denote I))) Dependent.Domain.U := by
    simp only [maximum,DataTerms.value_app,DataTerms.value_comp,
      Dependent.Domain.Spell.classifier_value]
    rfl
  rw [Ordered.concrete_le]
  change (app _ y = DataTerms.value BOT ↔ y ≤ DataTerms.value maximum) ∧
    (app _ y = DataTerms.value TOP ↔ ¬ y ≤ DataTerms.value maximum)
  rw [DataTerms.value_bot,Merge.value_top,j]
  exact ⟨k.zero,k.reject⟩

end Normal
end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
