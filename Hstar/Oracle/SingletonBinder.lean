module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.SingletonArguments
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder

/-! # Binding a singleton and its full order information with the pair binder -/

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
open DataTerms (value value_app value_comp value_bot)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def makeSingle :=
  let l := Term.c ▹ .b
  (l ▹ (l ∙ .j)) ∙ .b ∙ .j

theorem makeSingle_at (p x : Completion) :
    value makeSingle ⋅ p ⋅ x = restrict (J ⋅ x) p := by
  have h : value makeSingle = L ⋅ (L ◆ J) ◆ B ◆ J := by
    simp only [makeSingle,value_comp,value_app]
    rfl
  rw [h,comp_apply,comp_apply,tran_apply]
  change (B ⋅ (J ⋅ p) ◆ (L ◆ J)) ⋅ x = _
  rw [comp_apply,comp_apply]
  rfl

def singles := boundPairs ▹ ((Term.b ▹ (Term.c ▹ Term.identity)) ∙ makeSingle)

theorem singles_at (f : Completion) :
    value singles ⋅ f = ⨆ x : Completion, f ⋅ single x := by
  have h : value singles = embed (Algebra.denote boundPairs) ⋅ (B ⋅ E ◆ value makeSingle) := by
    simp only [singles,value_app,value_comp]
    rfl
  rw [h,boundPairs_apply,iSup_app_left]
  apply iSup_congr
  intro x
  rw [comp_apply]
  change (E ◆ value makeSingle ⋅ annihilator x) ⋅ x ⋅ f = _
  rw [comp_apply,makeSingle_at,tran_apply,identity_apply]
  rfl

theorem singles_iff : value singles ⋅ f ≤ g ↔ ∀ x, f ⋅ single x ≤ g := by
  rw [singles_at,iSup_le_iff]

def readKey := (Term.c ▹ .identity ▹ .bottom) ∙ (Term.c ▹ .identity ▹ .identity)
def supplyKey := (Term.c ▹ .b ▹ .k) ∙ (Term.c ▹ .identity ▹ .bottom)

theorem readKey_at (s : Completion) : value readKey ⋅ s = read s := by
  have e : value readKey = E ⋅ BOT ◆ E ⋅ I := by
    simp only [readKey,value_comp,value_app,value_bot]
    rfl
  rw [e,comp_apply,tran_apply,identity_apply,tran_apply,identity_apply]
  rfl

theorem supplyKey_at (s : Completion) : value supplyKey ⋅ s = s ⋅ BOT ◆ K := by
  have e : value supplyKey = L ⋅ K ◆ E ⋅ BOT := by
    simp only [supplyKey,value_comp,value_app,value_bot]
    rfl
  rw [e,comp_apply,tran_apply,tran_apply,identity_apply]
  rfl

def composeAt (a b : Term) := Term.s ▹ (Term.b ∙ a) ▹ b

theorem composeAt_at (a b : Term) (s : Completion) :
    value (composeAt a b) ⋅ s = value a ⋅ s ◆ value b ⋅ s := by
  simp only [composeAt,value_app,value_comp]
  change S ⋅ (B ◆ value a) ⋅ value b ⋅ s = _
  rw [subs_apply,comp_apply]
  rfl

def sectionsKey (t : Term) :=
  let fieldAt := fun y => Term.s ∙ (Term.c ▹ .c ▹ y) ∙ t
  let n := composeAt readKey (fieldAt .identity)
  let p := composeAt supplyKey (fieldAt .bottom)
  composeAt (Term.j ∙ p) ((Term.c ▹ .b) ∙ n)

private theorem fieldAt (y t : Term) (s : Completion) :
    value (Term.s ∙ (Term.c ▹ .c ▹ y) ∙ t) ⋅ s = S ⋅ (C ⋅ (value t ⋅ s) ⋅ value y) := by
  simp only [value_app,value_comp]
  change (S ◆ C ⋅ C ⋅ value y ◆ value t) ⋅ s = _
  rw [comp_apply,comp_apply,tran_apply]

theorem sectionsKey_at (t : Term) (s : Completion) :
    value (sectionsKey t) ⋅ s = dependent s (value t ⋅ s) := by
  dsimp only [sectionsKey]
  rw [composeAt_at,value_comp,comp_apply,value_comp,comp_apply,composeAt_at,composeAt_at,
    readKey_at,supplyKey_at,fieldAt,fieldAt,value_bot,value_app]
  rfl

def endoKey := sectionsKey (Term.k ∙ readKey)

theorem endoKey_at (s : Completion) : value endoKey ⋅ s = endos s := by
  rw [endoKey,sectionsKey_at,value_comp,comp_apply,readKey_at]
  rfl

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
