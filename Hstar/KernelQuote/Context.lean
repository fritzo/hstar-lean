module

public import Hstar.KernelQuote.Profiles
public import Hstar.KernelQuote.Replay

/-! # Observations under arbitrary application contexts -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Completion)
open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom
open Observation.Completion (embed embedding)
open ExprQuotient (matchTerm)

/-! ## Application contexts for closed programs -/

inductive Frame where
  | appFn (arg : Program)
  | appArg (fn : Program)

def Frame.fill (f : Frame) (x : Program) : Program :=
  match f with
  | .appFn y => .app x y
  | .appArg y => .app y x

abbrev Letter := Sum Frame Program

def letter : Codec Letter :=
  (natural.pair program).via
    (fun
      | .inl (.appFn y) => (1,y)
      | .inl (.appArg y) => (2,y)
      | .inr g => (0,g))
    (fun
      | (0,g) => .inr g
      | (1,y) => .inl (.appFn y)
      | (_,y) => .inl (.appArg y))
    (by rintro (f|g); · cases f <;> rfl
        rfl)

/-! ## The coarsest compatible order preserving positive kernel answers -/

section
abbrev Judgement := Program → Program → Prop

variable (R : Judgement)

/-- Frames are applied from the inside out. Only a final goal can give a positive answer. -/
def ask (x : Program) : List Letter → Prop
  | [] => False
  | .inl f :: w => ask (f.fill x) w
  | .inr g :: w => w = [] ∧ R x g

def view (x : Program) := profile letter.list (ask R) x

theorem view_le (x y : Program) :
    view R x ≤ view R y ↔ ∀ w, ask R x w → ask R y w :=
  profile_le _ _ x y

theorem view_eq (x y : Program) :
    view R x = view R y ↔ ∀ w, ask R x w ↔ ask R y w :=
  profile_eq _ _ x y

theorem view_frame (f : Frame) (x : Program) :
    after (letter.put (.inl f)) (view R x) = view R (f.fill x) :=
  derivative letter (ask R) (a := .inl f) (x := x) (y := f.fill x)
    (fun w => by rw [ask])

theorem compatible (f : Frame) {x y : Program} (h : view R x ≤ view R y) :
    view R (f.fill x) ≤ view R (f.fill y) := by
  rw [← view_frame, ← view_frame]
  exact derivative_mono _ h

theorem adequate {x y : Program} (h : view R x ≤ view R y) (g : Program) :
    R x g → R y g := by
  simpa only [ask,true_and] using (view_le R x y).mp h [.inr g]

/-- Even compatibility with the primitive frames already forces contextual inclusion. -/
theorem greatest {S : Program → Program → Prop}
    (mon : ∀ f : Frame, ∀ x y, S x y → S (f.fill x) (f.fill y))
    (obs : ∀ x y, S x y → ∀ g, R x g → R y g)
    {x y : Program} (h : S x y) : view R x ≤ view R y := by
  rw [view_le]
  intro w
  induction w generalizing x y with
  | nil => simp [ask]
  | cons a w ih =>
    cases a with
    | inl f =>
      rw [ask,ask]
      exact ih (mon f x y h)
    | inr g =>
      rw [ask,ask]
      exact fun a => ⟨a.1,obs x y h g a.2⟩

/-- The fields can be changed separately, even when the input occurs twice. -/
theorem view_application {x y u v : Program}
    (e : view R x = view R y) (d : view R u = view R v) :
    view R (.app x u) = view R (.app y v) := by
  calc
    _ = view R (.app y u) := by
      simpa only [view_frame,Frame.fill] using
        congrArg (after (letter.put (.inl (.appFn u)))) e
    _ = _ := by
      simpa only [view_frame,Frame.fill] using
        congrArg (after (letter.put (.inl (.appArg y)))) d
end

/-! ## One finite representation realizes the maximal compatible order -/

/-- A frame has a program independent of the checker and the input. -/
def push (f : Frame) : Term :=
  Expr.closeFin (v0 ⋆ .const BOT ⋆ .const (matchTerm (letter.put (.inl f)))).bindFin

def finish (g : Program) : Term := matchTerm (letter.list.put [.inr g])

theorem push_apply (f : Frame) (p : Term) :
    val (push f) ◇ val p = val (advance (letter.put (.inl f)) p) := by
  simp only [push, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

def Represents (R : Judgement) (q : Program → Term) :=
  ∀ x, embed (val (q x)) = view R x

variable {R : Judgement} {q : Program → Term} (h : Represents R q)
include h

theorem Represents.frame (f : Frame) (x : Program) :
    val (q (f.fill x)) = val (push f) ◇ val (q x) := by
  rw [push_apply]
  apply embedding.injective
  change embed (val (q _)) = embed (val (advance _ _))
  rw [h,advance_value,h,view_frame]

theorem Represents.check {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (x : Program) (g : Program) :
    Proves s (.nle (finish g ▹ q x) BOT) ↔ R x g := by
  simpa only [finish,ask,true_and] using
    profile_test letter.list (ask R) i j (x := x) (h x) [.inr g]

theorem Represents.order (x y : Program) :
    val (q x) ≤ val (q y) ↔ ∀ w, ask R x w → ask R y w := by
  rw [← Observation.Completion.embed_le_iff,h,h,view_le]

omit h in
theorem realization (eff : Effective program letter.list (ask R)) :
    ∃ p : Term, Represents R (fun x => p ▹ program.term x) :=
  profile_finite _ _ _ eff

omit h in
/-- The additional assumption includes checking arbitrary surrounding syntax. -/
theorem kernel_view (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (eff : Effective program letter.list (ask (fun x g => sig.replay env fuel depth g x = true))) :
    ∃ p : Term, Represents (fun x g => sig.replay env fuel depth g x = true)
      (fun x => p ▹ program.term x) := realization eff

end Hstar.KernelQuote
