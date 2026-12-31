module

public import Hstar.Oracle.ChurchParametric
public import Hstar.Oracle.ChurchQuote

/-! # Running a constructor tree under the given operations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n} {i : Fin n}

def stack (o : Ops A) : {n : Nat} → A → (Fin n → A) → A
  | 0, e, _ => e
  | n+1, e, a => stack o (n := n) (couple o (a 0) e) (fun j => a j.succ)

variable (m : Actions o)
include m

theorem skip_at (a : Fin n → A) (e x : A) :
    o.post (term (Church.skip n)) (stack o (couple o x e) a) = x := by
  suffices h : ∀ (n k : ℕ) (a : Fin n → A) (e : A),
      o.post (term (Church.skip (k+n))) (stack o e a) = o.post (term (Church.skip k)) e by
    simpa only [Nat.zero_add,Church.skip,term,m.couple_first] using h n 0 a (couple o x e)
  intro n
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro k a e
    rw [show k+(n+1) = k+1+n by omega,stack,ih,Church.skip,term,term,m.dot,m.couple_second]

theorem slot_at (a : Fin n → A) (e : A) (i : Fin n) :
    o.post (term (slot i)) (stack o e a) = a i := by
  induction n generalizing e with
  | zero => exact i.elim0
  | succ n ih =>
    rw [stack,slot]
    cases i using Fin.cases with
    | zero => exact skip_at m _ _ _
    | succ j => exact ih _ _ j

theorem code_at (a : Fin n → A) (e : A) (t : Church.Tree n) :
    o.post (term (Church.code t)) (stack o e a) = eval o a t := by
  induction t with
  | symbol => exact slot_at m ..
  | app f x ih jh => rw [Church.code,term,m.sub,ih,jh,eval]

theorem bind_at (a : Fin n → A) (e : A) (v : X) :
    run o (o.post (term (Church.bind v n)) e) a = o.post (term v) (stack o e a) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [run,Church.bind,term,m.beta,stack,ih]

omit m in
theorem quoted (t : Church.Tree n) : Represents (quoteTree t) t := by
  intro A o m e r a
  rw [quoteTree,term,m.beta,bind_at m,code_at m]

end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
