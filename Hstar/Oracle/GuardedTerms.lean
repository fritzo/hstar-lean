module

public import Hstar.Oracle.GuardedBool

/-! # Finite witnesses for context extension and the domain of Boolean selectors -/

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
namespace Spell
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def bitKey :=
  let i := Term.c ▹ Term.identity ▹ Term.identity
  let p := Term.rawSemi ∙ i ∙ i
  (Term.c ▹ Term.b ▹ Term.boolCast) ∙ (Term.s ▹ p)

def extendKey (r t : Term) :=
  let hd := Term.c ▹ Term.identity ▹ Term.k
  let tl := Term.c ▹ Term.identity ▹ (Term.k ▹ Term.identity)
  let x := (r ▹ Term.identity) ∙ hd
  let l := Term.c ▹ Term.b
  let m := Term.c ∙ (l ▹ Term.k)
  let p := Term.s ▹ ((Term.c ▹ (r ∙ Term.k)) ∙ hd)
    ▹ (Term.s ▹ ((m ∙ t) ∙ x) ▹ tl)
  let y := Term.s ▹ ((Term.c ▹ t ▹ Term.identity) ∙ x) ▹ tl
  (Term.s ▹ p) ∙ (l ▹ (Term.s ▹ (Term.pair ∙ x) ▹ y))

theorem bit_value : value bitKey = Two.bit := by
  simp only [bitKey,value_app,value_comp]
  rfl

theorem extend_value (r t : Term) : value (extendKey r t) = extend (value r) (value t) := by
  simp only [extendKey,value_app,value_comp]
  rfl

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
