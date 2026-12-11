module

public import Hstar.LambdaKappa

/-!
# Structural metadata for eager lambda-kappa reduction

A binary join represents a join with two materialized children. For a flat
join the occurrence counts are summed over all children and its complexity
includes one join weight per binary combination.
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- Count syntactic occurrences of variable `v` in a scoped lambda-kappa term. -/
def varCount {n : Nat} : Fin n → LambdaKappa n → Nat
  | v, .var w => if v = w then 1 else 0
  | _, .bot => 0
  | _, .top => 0
  | v, .app f x => varCount v f + varCount v x
  | v, .join x y => varCount v x + varCount v y
  | v, .lam body => varCount v.succ body
  | v, .kon body => varCount v body

/-- Materialization affinity checks variable multiplicity at every subtree.
The body of a lambda is checked before its bound index is removed. -/
def IsAffine {n : Nat} : LambdaKappa n → Prop
  | .var _ | .bot | .top => True
  | .app f x => IsAffine f ∧ IsAffine x ∧ ∀ v, varCount v f + varCount v x ≤ 1
  | .join .. => False
  | .lam body => IsAffine body
  | .kon body => IsAffine body

theorem IsAffine.varCount_le_one {n : Nat} {t : LambdaKappa n} (h : IsAffine t)
    (v : Fin n) : varCount v t ≤ 1 := by
  induction t with
  | var w => simp only [varCount]; split <;> decide
  | bot | top => exact Nat.zero_le _
  | app f x => exact h.2.2 v
  | join => exact h.elim
  | lam body ih => exact ih h v.succ
  | kon body ih => exact ih h v

/-- Executable materialization affinity for use as a copy policy. -/
def isAffine {n : Nat} : LambdaKappa n → Bool
  | .var _ | .bot | .top => true
  | .app f x => isAffine f && isAffine x && decide (∀ v, varCount v f + varCount v x ≤ 1)
  | .join .. => false
  | .lam body => isAffine body
  | .kon body => isAffine body

theorem isAffine_eq_true {n : Nat} (t : LambdaKappa n) :
    isAffine t = true ↔ IsAffine t := by
  induction t with
  | var | bot | top | join => simp [isAffine, IsAffine]
  | lam body ih => exact ih
  | kon body ih => exact ih
  | app f x ihf ihx =>
    simp only [isAffine, Bool.and_eq_true_iff, decide_eq_true_eq, ihf, ihx, IsAffine, and_assoc]

/-- The constant flag for the pure fragment. Flagged terms discard the next
argument. Applying a constant function exposes its body. -/
def isConst {n : Nat} : LambdaKappa n → Bool
  | .bot | .top | .kon _ => true
  | .join x y => isConst x && isConst y
  | .var _ | .lam _ | .app .. => false

/-- Whether a neutral head is a variable with zero or more arguments. -/
def isNeutral {n : Nat} : LambdaKappa n → Bool
  | .var _ => true
  | .app f _ => isNeutral f
  | _ => false

/-- Head normality examines the spine and the bodies of leading binders,
without examining the arguments of a variable head. -/
def isHeadNormal {n : Nat} : LambdaKappa n → Bool
  | .var _ | .bot | .top => true
  | .app f _ => isNeutral f
  | .join x y => isHeadNormal x && isHeadNormal y
  | .lam body => isHeadNormal body
  | .kon body => isHeadNormal body

/-- Normality also checks the arguments of variable heads. -/
def isNormal {n : Nat} : LambdaKappa n → Bool
  | .var _ | .bot | .top => true
  | .app f x => isNeutral f && isNormal f && isNormal x
  | .join x y => isNormal x && isNormal y
  | .lam body => isNormal body
  | .kon body => isNormal body

theorem isHeadNormal_of_isNormal {n : Nat} {t : LambdaKappa n} (h : isNormal t = true) :
    isHeadNormal t = true := by
  induction t with
  | var | bot | top => rfl
  | app f x => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  | kon body ih => exact ih h
  | lam body ih => exact ih h
  | join a b iha ihb =>
    have hab := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha hab.1, ihb hab.2⟩

/-- Natural-number constructor weights. An index is charged the zero
weight plus the successor weight for each successor in the index. -/
structure Weights where
  top : Nat
  bot : Nat
  varZero : Nat
  varSucc : Nat
  kon : Nat
  lam : Nat
  app : Nat
  join : Nat

def complexity (w : Weights) {n : Nat} : LambdaKappa n → Nat
  | .top => w.top
  | .bot => w.bot
  | .var v => w.varZero + v.val * w.varSucc
  | .kon body => w.kon + complexity w body
  | .lam body => w.lam + complexity w body
  | .app f x => w.app + complexity w f + complexity w x
  | .join x y => w.join + complexity w x + complexity w y

/-- Copy policy admitting precisely the one-node constructors. -/
def atomsOnly {n : Nat} : LambdaKappa n → Bool
  | .var _ | .bot | .top => true
  | _ => false

/-- Copy only affine arguments whose complexity is within the cap. -/
def cappedAffineCopy (w : Weights) (cap : Nat) {n : Nat} (t : LambdaKappa n) : Bool :=
  isAffine t && decide (complexity w t ≤ cap)

/-- The number of nodes in the syntax tree, counting repeated subtrees at
each occurrence. -/
def nodes {n : Nat} (t : LambdaKappa n) : Nat :=
  complexity ⟨1, 1, 1, 0, 1, 1, 1, 1⟩ t

/-- Scoped subterms in preorder, with one entry per occurrence in the
expanded tree. A covering list bounds the distinct scoped subterms. -/
def scopedSubterms {n : Nat} (t : LambdaKappa n) : List (Sigma LambdaKappa) :=
  ⟨n, t⟩ ::
    match t with
    | .lam body => scopedSubterms body
    | .kon body => scopedSubterms body
    | .app a b | .join a b => scopedSubterms a ++ scopedSubterms b
    | .var _ | .top | .bot => []

end Hstar.LambdaKappa
