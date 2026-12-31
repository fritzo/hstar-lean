module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.TestLimit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteReflection

/-! # Finite syntax for sections and an obstruction at finite parameters

The infinite domain in the counterexample can be given by a finite term.
Even allowing arbitrary completed recognizers cannot convert the resulting
arrow equation back to a three-valued test.
-/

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
open DataTerms
local infixl:80 " ▹ " => Term.app
namespace Code

def restrict (p f : Term) := Term.s ▹ p ▹ f

def sections (p q : Term) := Term.comp (Term.s ▹ p) (Term.s ▹ q)

theorem restrict_value (p f : Term) : value (restrict p f) = keep (value p) (value f) := by
  simp only [restrict,value_app]
  rfl

theorem sections_value (p q : Term) (f : Completion) :
    value (sections p q) ⋅ f = keep (value p) (keep (value q) f) := by
  simp only [sections,value_comp,value_app,comp_apply]
  rfl

theorem sections_iff (p q : Term) (a : Test (value p)) (f : Completion) :
    value (sections p q) ⋅ f = value p ↔
      ∀ x, Pass (value p) x → Pass (value q ⋅ x) (f ⋅ x) := by
  rw [sections_value,section_iff a]

def domain (t : DataTerms) := Term.comp .rawSemi (Term.comp t.enum (Term.c ▹ t.test))

theorem domain_value {A : DataPrograms ℕ} {t : DataTerms}
    (e : value t.enum = A.enum) (h : value t.test = A.test) :
    value (domain t) = Infinite.domain A := by
  simp only [domain,value_comp,value_app,e,h]
  rfl

theorem finite_obstruction : ∃ d : Term, Test (value d) ∧
    ¬ ∃ p, Test p ∧ ∀ f, Pass p f ↔ ∀ x, Pass (value d) x → Pass SEMI (f ⋅ x) := by
  have m := Reflection.finitePrograms
  have k := DataPrograms.iterates_mem Shallow.Splits.identity m (m.finite _) (m.finite _) (m.finite _)
  obtain ⟨e,i⟩ := k.enum
  obtain ⟨h,j⟩ := k.test
  have l := domain_value (A := DataPrograms.iterates Shallow.Splits.identity) (t := ⟨e,h⟩) i j
  refine ⟨domain ⟨e,h⟩,?_,?_⟩
  · rw [l]
    exact semi_test.pull _
  rw [l]
  rintro ⟨p,a,b⟩
  exact Infinite.no_test _ p a fun f => (b f).trans (maps_iff (semi_test.pull _)).symm

end Code
end Dependent
end Hstar.Observation.Completion
