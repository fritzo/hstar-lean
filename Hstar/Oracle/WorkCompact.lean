module

public import Hstar.Oracle.WorkCoverSpec

/-! # Application equations for compact names of the logical rules
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Compact
open Flat
open Formal (push first second)
open Flat.Spell (atom deny neg imp)
open Delta (code)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "h" => first
local notation "t" => second

def statement (q : Term) :=
  let z := atom (Term.s ▹ (h ◆ t) ▹ h) (Term.k ▹ Term.bottom)
  let u := q ◆ push h ((t ◆ t) ◆ t)
  let d := every (imp u z)
  every (push (imp z d) (imp d z))

theorem spec (q : Term) : code (Cover.spec ▹ q) = code (statement q) :=
  Alias.convert false Cover.law (fun _ => q)

def left := h ◆ h
def right := t ◆ h

def invariant (p : Term) :=
  let call (x : Term) := Term.s ▹ t ▹ (x ◆ h)
  deny (push (p ◆ h) (neg (atom (call left) (call right))))

theorem pre (p b : Term) :
    code (Alias.premise false ▹ p ▹ b) = code (push (invariant p) (invariant p ◆ b)) :=
  Alias.convert false Alias.invariantBody (fun i => if i = 0 then p else b)

theorem post (p b : Term) :
    code (Alias.result false ▹ p ▹ b) =
      code (push p (atom (Term.leastFixedPoint ▹ b ◆ left) (Term.leastFixedPoint ▹ b ◆ right))) :=
  Alias.convert false Pairs.fixed.output (fun i => if i = 0 then p else b)

theorem merged (p : Term) :
    code (Alias.substitution ▹ p) =
      code (push (push (atom left right) (neg (neg (p ◆ push right t)))) (p ◆ push left t)) :=
  Alias.convert false Leibniz.substitute.output (fun _ => p)

end Compact

end Hstar.Observation.Completion.Reflection.Work
