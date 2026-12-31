module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.SectionLimit
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteReflection
import Hstar.Oracle.UniversalRecursion

/-! # A finite counterexample to reflection of fiberwise uniqueness -/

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
open Generation
namespace Infinite
variable (A : DataPrograms ℕ) (s : Completion)
open DataTerms (value value_app value_comp shift)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def reader (a : DataTerms) := shift a.test ∙ (selectorTerm ▹ a.enum)
def path (a : DataTerms) (t : Term) := shift (selectorTerm ▹ a.enum) ∙
  (Term.c ▹ .b) ∙ (Term.s ▹ (Term.c ∙ a.test ∙ t))
def sectionTerm (r b : Term) := shift r ∙ (Term.s ▹ b)

theorem reader_at {a : DataTerms} (j : a.Spells A) : value (reader a) = A.restrict := by
  simp only [reader,shift,value_comp,value_app,j.test,j.enum]
  rfl

theorem path_at {a : DataTerms} (j : a.Spells A) (t : Term) :
    value (path a t) = family A (value t) := by
  simp only [path,shift,value_comp,value_app,j.test,j.enum]
  rfl

theorem section_at (r b : Term) :
    value (sectionTerm r b) = (Source.image (value r)).act (value b) := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  rw [Source.act_at,Source.observe_at,keep_apply,comp_apply,sectionTerm,value_comp,
    comp_apply,shift,value_app,value_app,show value .c = C from rfl,tran_apply]
  change ((value (Term.s ▹ b) ⋅ f) ◆ value r) ⋅ x = K ⋅ I ⋅ x ⋅ (keep (value b) f ⋅ (value r ⋅ x))
  rw [comp_apply,k_apply,identity_apply,value_app]
  rfl

theorem witness {a : DataTerms} (j : a.Spells A) (t : Term) (k : Next A (value t)) :
    let r := reader a
    let b := path a t
    let x := r ▹ (Term.k ▹ .identity)
    value r ◆ value r = value r ∧ value r ⋅ value x = value x ∧
    UniqueFix (value (sectionTerm r b)) ∧ ¬ UniqueFix (value (b ▹ x)) := by
  dsimp only
  rw [section_at,value_app (path ..),value_app (reader ..),value_app,reader_at A j,path_at A j]
  exact ⟨ext_app fun x => (comp_apply ..).trans (A.restrict_idem x),A.restrict_idem _,
    global_unique A _ k,local_failure A _ k⟩

theorem finite : ∃ r b x : Term, value r ◆ value r = value r ∧ value r ⋅ value x = value x ∧
    UniqueFix (value (sectionTerm r b)) ∧ ¬ UniqueFix (value (b ▹ x)) := by
  have m := Reflection.finitePrograms
  have j := DataPrograms.iterates_mem Shallow.Splits.identity m (m.finite _) (m.finite _) (m.finite _)
  obtain ⟨e,i⟩ := j.enum
  obtain ⟨h,l⟩ := j.test
  let a : DataTerms := ⟨e,h⟩
  exact ⟨_,_,_,witness (DataPrograms.iterates Shallow.Splits.identity)
    (a := a) ⟨i,l⟩ .inr (fun _ => rfl)⟩

end Infinite
end Dependent
end Hstar.Observation.Completion
