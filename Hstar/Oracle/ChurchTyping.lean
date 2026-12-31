module

public import Hstar.Oracle.ChurchQuote
import Hstar.Oracle.DependentExamples

/-! # Every tree of the specified arities has a source derivation -/

@[expose] public section
namespace Hstar.DependentSyntax.Church

variable {n k : Nat} {a c : SortExpr} {g h : Telescope} {v : Expr} {sig : Signature n}

theorem weaken (i : Derives (.forms g a)) (j : Derives (.forms g c)) :
    Derives (.forms (c :: g) (a.sub .drop)) :=
  .reindex i (.extend j) (.drop j)

theorem arityType (i : Derives (.forms g a)) (k : Nat) : Derives (.forms g (arity a k)) := by
  induction k with
  | zero => exact i
  | succ k ih => exact .pi i (weaken ih i)

theorem arityConv (i : Derives (.forms g a)) (j : Derives (.forms g c)) (k : Nat) :
    Derives (.conv (c :: g) ((arity a k).sub .drop) (arity (a.sub .drop) k)) := by
  induction k with
  | zero => exact .refl (weaken i j)
  | succ k ih =>
    exact .chain (.subArr i (arityType i k) (.drop j)) (.arrConv (weaken i j) ih)

theorem bodyType (i : Derives (.forms g a)) (sig : Signature n) :
    Derives (.forms g (body sig a)) := by
  induction n generalizing a g with
  | zero => exact i
  | succ n ih =>
    have j := arityType i (sig 0)
    exact .pi j (ih (weaken i j) _)

theorem formation (sig : Signature n) : Derives (.forms [] (typeOf sig)) :=
  .pi (.codes .empty) (bodyType fiberType sig)

def scope : {n : Nat} → Signature n → Telescope → SortExpr → Telescope
  | 0, _, g, _ => g
  | n+1, s, g, a => scope (n := n) (fun i => s i.succ) (arity a (s 0) :: g) (a.sub .drop)

def raise (a : SortExpr) : Nat → SortExpr
  | 0 => a
  | k+1 => raise (a.sub .drop) k

def shift (v : Expr) : Nat → Expr
  | 0 => v
  | k+1 => .sub (shift v k) .drop

theorem shift_step (v : Expr) (n : Nat) : shift v (n+1) = shift (v.sub .drop) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => Expr.sub t .drop) ih

theorem shift_skip (n : Nat) : shift .newest n = skip n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => Expr.sub t .drop) ih

theorem raised (i : Derives (.forms g a)) (sig : Signature n) :
    Derives (.forms (scope sig g a) (raise a n)) := by
  induction n generalizing a g with
  | zero => exact i
  | succ n ih => exact ih (weaken i (arityType i (sig 0))) (fun j => sig j.succ)

theorem shifted (i : Derives (.forms g a)) (sig : Signature n) (j : Derives (typed g (arity a k) v)) :
    Derives (typed (scope sig g a) (arity (raise a n) k) (shift v n)) := by
  induction n generalizing a g v with
  | zero => exact j
  | succ n ih =>
    have l := arityType i (sig 0)
    rw [shift_step,scope,raise]
    exact ih (weaken i l) _ (.convert (.extend l) (.subst j (.drop l)) (arityConv i l k))

theorem get (i : Derives (.forms g a)) (sig : Signature n) (z : Fin n) :
    Derives (typed (scope sig g a) (arity (raise a n) (sig z)) (slot z)) := by
  induction n generalizing a g with
  | zero => exact z.elim0
  | succ n ih =>
    have j := arityType i (sig 0)
    rw [scope,raise,slot]
    cases z using Fin.cases with
    | zero =>
      have l := shifted (weaken i j) (n := n) (fun k => sig k.succ)
        (.convert (.extend j) (.use j) (arityConv i j (sig 0)))
      rw [shift_skip] at l
      exact l
    | succ z => exact ih (weaken i j) (fun k => sig k.succ) z

theorem scopeCtx (h : Derives (.context g)) (i : Derives (.forms g a)) (sig : Signature n) :
    Derives (.context (scope sig g a)) := by
  induction n generalizing g a with
  | zero => exact h
  | succ n ih =>
    have j := arityType i (sig 0)
    exact ih (.extend j) (weaken i j) (fun k => sig k.succ)

theorem in_scope (i : Derives (.forms g a)) (h : Derives (.context g)) {t : Tree n} (j : Fits sig k t) :
    Derives (typed (scope sig g a) (arity (raise a n) k) (code t)) := by
  induction j with
  | symbol z => exact get i sig z
  | @app k f x _ _ l r =>
    have u := raised i sig
    rw [arity,SortExpr.arr] at l
    exact .convert (scopeCtx h i sig) (.app l r) (.cancel (arityType u k) r)

theorem abstractOps (i : Derives (.forms g a)) (sig : Signature n)
    (j : Derives (typed (scope sig g a) (raise a n) v)) :
    Derives (typed g (body sig a) (bind v n)) := by
  induction n generalizing a g with
  | zero => exact j
  | succ n ih =>
    have l := arityType i (sig 0)
    exact .lam l (ih (weaken i l) (fun j => sig j.succ) j)

theorem quote_typed {t : Tree n} (j : Fits sig 0 t) :
    Derives (typed [] (typeOf sig) (quoteTree t)) :=
  .lam (.codes .empty) (abstractOps fiberType sig (in_scope fiberType (.extend (.codes .empty)) j))

end Hstar.DependentSyntax.Church
