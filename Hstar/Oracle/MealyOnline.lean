module

public import Hstar.Oracle.MealyProjection
public import Hstar.Oracle.VectorTable
import Hstar.Oracle.CompletedOrder

/-! # A finite projection uses the residual program itself as machine state -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "L" => (Term.app Term.c Term.b)

open StreamOrder (bit)
open Discovery.Cantor (letter letter_at)
variable {f : Word → Word} {q : Completion}

def word (l : Word) := encode (l.map bit)
def Implements (f : Word → Word) (q : Completion) := ∀ l, q •ₐ word l = word (f l)

def derivative (b : Bool) := (B ▹ rest) ◆ (L ▹ (cons ▹ letter b))
def output (b : Bool) := head ◆ eval (literal [b])
def stream := scan output derivative

theorem one (h : Preserves f) (b : Bool) (l : Word) :
    f (b :: l) = (f (b :: l)).headD false :: residual f [b] l := by
  have k := h (b :: l)
  rw [residual,List.singleton_append,List.length_singleton]
  cases i : f (b :: l) with
  | nil => simp [i] at k
  | cons a xs => rfl

theorem word_cons (b : Bool) (l : Word) : word (b :: l) = put (bit b) (word l) := rfl

theorem advance (h : Preserves f) (j : Implements f q) (b : Bool) :
    Implements (residual f [b]) (value (derivative b) •ₐ q) := by
  intro l
  rw [derivative,value_comp,comp_apply,value_app,value_app,value_app,vc,vb,vb,value_app]
  rw [show value (letter b) = bit b from congrArg embed (letter_at b)]
  change value rest •ₐ (q •ₐ word (b :: l)) = _
  rw [j,one h b l,word_cons,rest_at]

theorem observe (h : Preserves f) (j : Implements f q) (b : Bool) :
    value (output b) •ₐ q = bit (online.out f b) := by
  rw [output,value_comp,comp_apply,eval_at,literal_value]
  change value head •ₐ (q •ₐ word [b]) = _
  rw [j,one h b [],word_cons,head_at]
  rfl

theorem project_at (h : Preserves f) (j : Implements f q) :
    Implements (project f) (value stream •ₐ q) := by
  intro l
  induction l generalizing f q with
  | nil => exact scan_nil _ _ _
  | cons b l ih =>
    change _ = word (online.out f b :: project (residual f [b]) l)
    rw [word_cons,stream,scan_cons,observe h j,← stream,ih (h.tail [b]) (advance h j b),word_cons]

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
