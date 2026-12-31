module

public import Hstar.KernelQuote.Context
public import Hstar.KernelQuote.Replay

/-! # One finite representation realizes the maximal compatible order -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open Observation (Completion)
open Observation.Completion (embed embedding)
open ExprQuotient (matchTerm)

/-- A frame has a program independent of the checker and the input. -/
def push (f : Frame) : Term :=
  Expr.closeFin (v0 ⋆ .const BOT ⋆ .const (matchTerm (letter.put (.inl f)))).bindFin

def finish (g : Lean.ConstantVal) : Term := matchTerm (letter.list.put [.inr g])

theorem push_apply (f : Frame) (p : Term) :
    val (push f) ◇ val p = val (advance (letter.put (.inl f)) p) := by
  simp only [push, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

def Represents (R : Judgement) (q : Lean.Expr → Term) :=
  ∀ x, embed (val (q x)) = view R x

variable {R : Judgement} {q : Lean.Expr → Term} (h : Represents R q)
include h

theorem Represents.frame (f : Frame) (x : Lean.Expr) :
    val (q (f.fill x)) = val (push f) ◇ val (q x) := by
  rw [push_apply]
  apply embedding.injective
  change embed (val (q _)) = embed (val (advance _ _))
  rw [h,advance_value,h,view_frame]

theorem Represents.check {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (x : Lean.Expr) (g : Lean.ConstantVal) :
    Proves s (.nle (finish g ▹ q x) BOT) ↔ R x g := by
  simpa only [finish,ask,true_and] using
    profile_test letter.list (ask R) i j (x := x) (h x) [.inr g]

theorem Represents.order (x y : Lean.Expr) :
    val (q x) ≤ val (q y) ↔ ∀ w, ask R x w → ask R y w := by
  rw [← Observation.Completion.embed_le_iff,h,h,view_le]

omit h in
theorem realization (eff : Effective expr letter.list (ask R)) :
    ∃ p : Term, Represents R (fun x => p ▹ expr.term x) :=
  profile_finite _ _ _ eff

omit h in
/-- The additional assumption includes checking arbitrary surrounding syntax. -/
theorem kernel_view (env : Lean.Kernel.Environment) (fuel depth : USize)
    (eff : Effective expr letter.list (ask (fun x g => accepts env fuel depth g x = true))) :
    ∃ p : Term, Represents (fun x g => accepts env fuel depth g x = true)
      (fun x => p ▹ expr.term x) := realization eff

end Hstar.KernelQuote
