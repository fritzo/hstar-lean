module

public import Hstar.Oracle.ObserverQuantifier
public import Hstar.Oracle.DataTerms

/-! # Finite spellings for both product constructions -/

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
namespace Spell
open DataTerms (value value_app value_comp value_bot)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp
local notation "bot" => Term.bottom
local notation "idT" => Term.identity

def restrict (a b : Term) := (.j ▹ b) ∙ (.c ▹ .b ▹ a)
def normalize (a b : Term) := a ∙ (.s ▹ (.c ▹ b ▹ idT))
def check (b x : Term) := (b ▹ x ▹ bot) ∙ (.c ▹ idT ▹ x)
def fails (z b : Term) := z ∙ (.s ▹ (.c ▹ b ▹ bot))
def pi (a x b : Term) := restrict (normalize a b) (check b x)
def product (a z b : Term) := restrict (normalize a b) (fails z b)

theorem restrict_value (a b : Term) :
    value (restrict a b) = Domain.restrict (value a) (value b) := by
  simp only [restrict,value_comp,value_app]
  rfl

theorem pi_value (a x b : Term) :
    value (pi a x b) = Domain.pi (value a) (value x) (value b) := by
  simp only [pi,restrict_value,normalize,check,value_comp,value_app,value_bot]
  rfl

theorem product_value (a z b : Term) :
    value (product a z b) = Domain.product (value a) (value z) (value b) := by
  simp only [product,restrict_value,normalize,fails,value_comp,value_app,value_bot]
  rfl

theorem nesting (a u b v : Term) (i : Family (value a) (value b))
    (k : Sparse.Names (value u) (value a ⋅ BOT))
    (l : Sparse.Names (value v) (value b ⋅ value u ⋅ BOT)) :
    Code (value (pi a u b)) ∧ Sparse.Names (value (a ▹ (.k ▹ v))) (value (pi a u b) ⋅ BOT) := by
  rw [pi_value,value_app,value_app]
  exact ⟨i.pi k,i.maximum k l⟩

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
