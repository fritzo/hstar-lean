module

public import Hstar.Oracle.WorkNames
public import Hstar.Oracle.WorkDirect

/-! # Two choices of naming for a sixteen-clause presentation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Direct
open Flat UnaryHorn Shallow Sequent
open Delta (Program code alphabet)
open Formal (push first second)
open Spell (atom)
open Raw (assign relation)
open Seeded.Clauses (put)
local infixl:70 " ▹ " => Term.app
local notation "v" => Expr.var (α := ℕ)
local notation "B" => Sequent.basis Program
variable {b : Bool} {s : Bundle}

def plain : Plan := fun _ _ => none
def small (flip : Bool) : Plan := fun c _ =>
  if c = Pairs.fixed then some flip
  else if c = Annihilator.collectRule then some false
  else none

theorem length (b : Bool) (a : Plan) : (theory b a).length = Alias.background.length + 16 := by
  rw [theory,List.length_append,List.length_map,List.length_append]
  rfl

theorem shape (b : Bool) :
    (list b).all (fun c => c.boundedBy 2 && decide (c.inputs.length ≤ 2)) = true := by
  cases b <;> rfl

theorem namedRequest (f : Bool) (σ : ℕ → Term) :
    row (small f Annihilator.collectRule) Annihilator.collectRule σ =
      ⟨[formed (σ 0)],proves (Alias.request ▹ σ 0)⟩ := by
  cases f <;> rfl

theorem namedStep (f : Bool) (σ : ℕ → Term) :
    let x := if f then σ 1 else σ 0
    let y := if f then σ 0 else σ 1
    row (small f Pairs.fixed) Pairs.fixed σ =
      ⟨[proves (Alias.premise f ▹ x ▹ y)],proves (Alias.result f ▹ x ▹ y)⟩ := by
  cases f <;> rfl

end Direct

end Hstar.Observation.Completion.Reflection.Work
