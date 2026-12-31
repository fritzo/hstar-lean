module

public import Hstar.Oracle.ApartTypes
public import Hstar.Oracle.ProgramInterpretation
import Hstar.Oracle.ProgramBeta

/-! # One observation, function space and inverse image

The three constructors compile to the existing unranked proof judgment.
The variables of an implication range over the interpreted algebra,
including the non-denotable arguments of the completeness construction.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}

inductive Ty where
  | apart
  | arr (a b : Ty)
  | pull (f : Term) (a : Ty)

namespace Ty

def Has (o : Ops A) : Ty → A → Prop
  | .apart, x => o.post first x ≠ o.post second x
  | .arr a b, f => ∀ x, Has o a x → Has o b (o.ap f x)
  | .pull t a, x => Has o a (o.post t x)

def simple : Dependent.Simple → Ty
  | .apart => .apart
  | .arr a b => .arr (simple a) (simple b)

theorem simple_iff (a : Dependent.Simple) (x : Completion) :
    Has concrete (simple a) x ↔ a.Has x := by
  induction a generalizing x with
  | apart =>
    change app (DataTerms.value first) x ≠ app (DataTerms.value second) x ↔ _
    rw [Merge.value_first,Merge.value_second]
    rfl
  | arr a b ha hb =>
    simp only [simple,Has,ha,hb,Dependent.Simple.Has]
    rfl

def lift : Exp n → Exp (n + 1)
  | .var i => .var i.succ
  | .lit t => .lit t
  | .post t x => .post t (lift x)
  | .ap x y => .ap (lift x) (lift y)

theorem lift_at (v : Fin n → A) (x : A) (t : Exp n) :
    (lift t).run o (Fin.cases x v) = t.run o v := by
  induction t <;> simp_all only [lift,Exp.run,Fin.cases_succ]

/-- The check is a first-order formula over the untyped program algebra. -/
def check : Ty → {n : ℕ} → Exp n → Form n
  | .apart, _, t => .neg (.eq (.post first t) (.post second t))
  | .arr a b, _, t => .all ((a.check (.var 0)).imp (b.check (.ap (lift t) (.var 0))))
  | .pull f a, _, t => a.check (.post f t)

theorem check_at (a : Ty) (v : Fin n → A) (t : Exp n) :
    (a.check t).holds o v ↔ Has o a (t.run o v) := by
  induction a generalizing n with
  | apart => rfl
  | arr a b ha hb =>
    simp only [check,Form.holds,Form.holds_imp,ha,hb,Exp.run,lift_at,Fin.cases_zero,Has]
  | pull f a h => exact h v (.post f t)

def judge (a : Ty) (t : Term) := claim (a.check (.lit t))

def sub (a b : Ty) := claim (.all ((a.check (.var 0)).imp (b.check (.var 0))))

theorem judge_true (a : Ty) (t : Term) : (a.judge t).True ↔ Has concrete a (DataTerms.value t) :=
  claim_iff.trans (a.check_at _ _)

theorem sub_at (a b : Ty) :
    (Form.all ((a.check (.var 0)).imp (b.check (.var 0))) : Form 0).true o ↔
      ∀ x, Has o a x → Has o b x := by
  simp only [Form.true,Form.holds,Form.holds_imp,check_at,Exp.run,Fin.cases_zero]

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem judge_iff (a : Ty) (t : Term) :
    Proves s (a.judge t) ↔
    ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Has o a (o.const t) := by
  constructor
  · intro h A _ o m
    exact (a.check_at (o := o) Fin.elim0 (.lit t)).mp (m.proof h)
  intro h
  apply by_models d j
  intro A _ o m
  exact (a.check_at Fin.elim0 (.lit t)).mpr (h m)

theorem sub_iff (a c : Ty) :
    Proves s (a.sub c) ↔
    ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → ∀ x, Has o a x → Has o c x := by
  constructor
  · intro h A _ o m
    exact (sub_at a c).mp (m.proof h)
  intro h
  apply by_models d j
  intro A _ o m
  exact (sub_at a c).mpr (h m)

end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
