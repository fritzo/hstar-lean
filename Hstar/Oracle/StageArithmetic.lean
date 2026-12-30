module

public import Hstar.Oracle.StageDecoder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Addition and multiplication by the ordinary fold on stages
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)

open DataPrograms DataTerms Shallow Shallow.Basis
local notation "R" => embed (Algebra.denote Term.inr)
variable {T : DataPrograms ℕ} {s : Completion}

def iterateData (T : DataPrograms ℕ) (s : Completion) := Splits.fold (decode T s)

theorem iterateData_at (h : ∀ n, app s (T.point n) = T.point (n + 1))
    (f g x : Completion) (n : ℕ) :
    app (app (concrete.foldWith (iterateData T s) f g) x) (T.point n) =
      Nat.rec (motive := fun _ => Completion) (app f x) (fun _ a => app (app g a) x) n := by
  induction n with
  | zero => rw [iterateData,Splits.fold_at,decode_zero h,k_apply]; rfl
  | succ n ih =>
    rw [← h n,iterateData,Splits.fold_at,decode_succ h]
    have r (a b c : Completion) : app (app (app R a) b) c = app c a := by
      approximate_completion
      exact Behavior.inr_apply _ _ _
    rw [r,comp_apply,tran_apply]
    unfold iterateData at ih
    rw [ih]

def plus (T : DataPrograms ℕ) (s : Completion) :=
  concrete.foldWith (iterateData T s) I (comp K s)

def times (T : DataPrograms ℕ) (s : Completion) :=
  concrete.foldWith (iterateData T s) (app K (T.point 0)) (plus T s)

theorem plus_at (h : ∀ n, app s (T.point n) = T.point (n + 1)) (m n : ℕ) :
    app (app (plus T s) (T.point m)) (T.point n) = T.point (m + n) := by
  rw [plus,iterateData_at h,identity_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [comp_apply,k_apply] at ih ⊢
    rw [ih,h,Nat.add_assoc]

theorem times_at (h : ∀ n, app s (T.point n) = T.point (n + 1)) (m n : ℕ) :
    app (app (times T s) (T.point m)) (T.point n) = T.point (m * n) := by
  rw [times,iterateData_at h,k_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih,plus_at h,Nat.mul_succ]

local infixl:70 " ▹ " => Term.app

def foldTerm (d : DataTerms) (z u : Term) :=
  Term.leastFixedPoint ▹ (Splits.stepTerm ▹ decodeTerm d z u)

def plusTerm (d : DataTerms) (z u : Term) :=
  foldTerm d z u ▹ Term.identity ▹ (Term.comp .k u)

def timesTerm (d : DataTerms) (z u : Term) :=
  foldTerm d z u ▹ (Term.k ▹ z) ▹ plusTerm d z u

theorem value_arithmetic {d : DataTerms} {z u : Term} (h : d.Spells T)
    (k : value z = T.point 0) (e : value u = s) :
    value (plusTerm d z u) = plus T s ∧ value (timesTerm d z u) = times T s := by
  simp only [timesTerm,plusTerm,foldTerm,value_app,value_comp,value_decode h k e,e,k]
  exact ⟨rfl,rfl⟩

variable {α : Type} (A : DataPrograms α) (i : α)

theorem stage_arithmetic (m n : ℕ) :
    let T := stages A i
    let s := powerObject A
    app (app (plus T s) (T.point m)) (T.point n) = T.point (m + n) ∧
    app (app (times T s) (T.point m)) (T.point n) = T.point (m * n) :=
  ⟨plus_at (successor A i) m n,times_at (successor A i) m n⟩

end Hstar.Observation.Completion.Insertion
