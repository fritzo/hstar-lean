module

import Hstar.Oracle.WorkAvailable
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.WorkExtension

/-! # Finite names for patterns using at most two arguments
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Alias
open Hstar.Algebra Flat UnaryHorn
open Delta (code red)
local infixl:70 " ▹ " => Term.app
local notation "E" => Expr ℕ
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

def width : E → ℕ
  | .var i => i + 1
  | .const _ => 0
  | .app f x => max (width f) (width x)

def name1 (p : E) := (p.rename (fun _ => (0 : Fin 1))).bindFin.closeFin
def name2 (flip : Bool) (p : E) :=
  let arg (i : ℕ) : Fin 2 := if decide (i = 0) == flip then 0 else 1
  (p.rename arg).bindFin.bindFin.closeFin

def spell (flip : Bool) (p : E) (σ : ℕ → Term) :=
  match width p with
  | 1 => name1 p ▹ σ 0
  | 2 => if flip then name2 true p ▹ σ 1 ▹ σ 0 else name2 false p ▹ σ 0 ▹ σ 1
  | _ => p.eval σ

theorem depends (p : E) (f g : ℕ → Audit.Open) (h : ∀ i < width p, f i = g i) :
    Algebra.eval f p = Algebra.eval g p := by
  induction p with
  | var i => exact h i (by simp [width])
  | const => rfl
  | app u w j k =>
    exact congrArg₂ CombinatoryAlgebra.app
      (j fun i d => h i (lt_of_lt_of_le d (le_max_left ..)))
      (k fun i d => h i (lt_of_lt_of_le d (le_max_right ..)))

theorem convert (flip : Bool) (p : E) (σ : ℕ → Term) :
    code (spell flip p σ) = code (p.eval σ) := by
  apply red.beta
  unfold spell
  split
  · next h =>
      rw [Audit.act,name1,Audit.close,Audit.bind,Algebra.eval_rename,Algebra.eval_substitute]
      apply depends
      intro i j
      obtain rfl : i = 0 := by omega
      rfl
  · next h =>
      cases flip <;> simp only [Bool.false_eq_true,↓reduceIte,Audit.act,name2,Audit.close,
        Audit.bind,Algebra.eval_rename,Algebra.eval_substitute] <;> apply depends <;> intro i j <;>
        obtain (rfl|rfl) : i = 0 ∨ i = 1 := by omega
      all_goals rfl
  · rfl

theorem equation {s : Bundle} {b : Bool} (d : core b ⊆ s)
    (flip : Bool) (p : E) (σ : ℕ → Term) :
    Proves s (.eq (spell flip p σ) (p.eval σ)) := equations d (convert flip p σ)

end Alias

end Hstar.Observation.Completion.Reflection.Work
