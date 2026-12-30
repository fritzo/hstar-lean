module

public import Hstar.Oracle.SourceLogic

/-! # Deriving the two order axioms and the successor convention

Write `m < n` for the existence of a number `k` such that the successor of
`m + k` equals `n`. The recurrence for order needs a case split on `k`.
The case split follows from comprehension and induction on membership.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base
variable {Γ Δ : Ctx} {l : List (Pred Γ)} {a b c : Term Γ num}

def next (a : Term Γ num) : Term Γ num := .add a (.succ .zero)

def gap (a b : Term Γ num) : Pred (num :: Γ) :=
  .eq (.succ (.add (wk num a) head)) (wk num b)

def less (a b : Term Γ num) : Pred Γ := someOf num (gap a b)

theorem sub_plug_wk {k : Kind} {s : Base} (t : Expr Γ k) (a : Term Γ s) :
    sub (plug a) (wk s t) = t := at_wk t a

theorem at_gap (a b k : Term Γ num) : atTerm (gap a b) k = .eq (.succ (.add a k)) b := by
  simp only [atTerm, gap, sub, sub_plug_wk]
  rfl

theorem ren_less (r : Ren Γ Δ) (a b : Term Γ num) :
    ren r (less a b) = less (ren r a) (ren r b) := by
  simp only [less, gap, someOf, neg, head, wk, ren, ren_ren, upRen]

theorem sub_less (σ : Sub Γ Δ) (a b : Term Γ num) :
    sub σ (less a b) = less (sub σ a) (sub σ b) := by
  simp only [less, gap, someOf, neg, head, wk, sub, sub_ren, ren_sub, upSub]

namespace From

def symm (h : From l (.eq a b)) : From l (.eq b a) := by
  have d := rewriteN (.eq (wk num b) head) h
  simp only [atTerm, sub, sub_plug_wk] at d
  exact d (lift (.eqRefl b))

def trans (h : From l (.eq a b)) (k : From l (.eq b c)) : From l (.eq a c) := by
  have d := rewriteN (.eq head (wk num c)) h
  simp only [atTerm, sub, sub_plug_wk] at d
  exact d k

def congr (t : Term (num :: Γ) num) (h : From l (.eq a b)) :
    From l (.eq (atTerm t a) (atTerm t b)) := by
  have d := rewriteN (.eq t (wk num (atTerm t b))) h
  simp only [atTerm, sub, sub_plug_wk] at d
  exact d (lift (.eqRefl _))

def succCongr (h : From l (.eq a b)) : From l (.eq (.succ a) (.succ b)) :=
  congr (.succ head) h

def addCongr (x : Term Γ num) (h : From l (.eq a b)) : From l (.eq (.add x a) (.add x b)) := by
  have d := congr (.add (wk num x) head) h
  simp only [atTerm, sub, sub_plug_wk] at d
  exact d

def mulCongr (x : Term Γ num) (h : From l (.eq a b)) : From l (.eq (.mul x a) (.mul x b)) := by
  have d := congr (.mul (wk num x) head) h
  simp only [atTerm, sub, sub_plug_wk] at d
  exact d

def nextEq (x : Term Γ num) : From l (.eq (next x) (.succ x)) :=
  trans (lift (.addS x .zero)) (succCongr (lift (.addZ x)))

def lessIntro (k : Term Γ num) (h : From l (.eq (.succ (.add a k)) b)) : From l (less a b) := by
  refine witnessN (b := gap a b) k ?_
  rw [at_gap]
  exact h

end From

/-- Every number is zero or has a predecessor. -/
def alternatives (x : Term Γ num) : Pred Γ :=
  disj (.eq x .zero) (someOf num (.eq (wk num x) (.succ head)))

namespace From

def alternativesZero : From l (alternatives .zero) := orLeft (lift (.eqRefl .zero))

def alternativesSucc (x : Term Γ num) : From l (alternatives (.succ x)) := by
  refine orRight (witnessN (b := .eq (wk num (.succ x)) (.succ head)) x ?_)
  change From l (.eq (atTerm (wk num (.succ x)) x) (.succ x))
  rw [at_wk]
  exact lift (.eqRefl _)

/-- Form the set of numbers with a case, then apply membership induction.
Every successor has a displayed predecessor, so the step ignores its premise. -/
def allAlternatives : From l (.all num (alternatives head)) := by
  refine elimSome (lift (.extra (.collect (alternatives head) trivial))) ?_
  let X : Term (sets :: Γ) sets := head
  let h := describes (Γ := Γ) (alternatives head)
  have hz : From (h :: l.map (wk sets)) (.mem .zero X) :=
    apply (right (instN (b := iffOf (extn X) (alternatives head)) here .zero)) alternativesZero
  have hs : From (h :: l.map (wk sets)) (.all num (.imp (extn X)
      (.mem (.succ head) (wk num X)))) := by
    refine generalize (intro ?_)
    exact apply (right (instN (b := iffOf (extn (wk num X)) (alternatives head))
      (weak here) (.succ head))) (alternativesSucc head)
  have hx := apply (apply (lift (.extra (.induct .here))) hz) hs
  exact allApply (allLeft (x := .imp (extn X) (alternatives head))
    (y := .imp (alternatives head) (extn X)) here) hx

def casesNumber (x : Term Γ num) : From l (alternatives x) :=
  instN allAlternatives x

def nextZero (x : Term Γ num) : From l (neg (.eq (next x) .zero)) :=
  intro (apply (lift (.disjoint x)) (trans (symm (nextEq x)) here))

def nextInjective (x y : Term Γ num) : From l (.imp (.eq (next x) (next y)) (.eq x y)) :=
  intro (apply (lift (.injective x y)) (trans (symm (nextEq x)) (trans here (nextEq y))))

def addNext (x y : Term Γ num) :
    From l (.eq (.add x (next y)) (next (.add x y))) :=
  trans (addCongr x (nextEq y)) (trans (lift (.addS x y)) (symm (nextEq _)))

def mulNext (x y : Term Γ num) :
    From l (.eq (.mul x (next y)) (.add (.mul x y) x)) :=
  trans (mulCongr x (nextEq y)) (lift (.mulS x y))

def lessZero (x : Term Γ num) : From l (neg (less x .zero)) :=
  intro (elimSome (b := gap x .zero) here (apply (lift (.disjoint _)) here))

/-- Split the difference into zero or a successor. -/
def sumAlternatives (x y k : Term Γ num) :
    From l (.imp (.eq (.add x k) y) (disj (less x y) (.eq x y))) := by
  refine intro (orElim (casesNumber k) (orRight ?_) (elimSome here ?_))
  · exact trans (symm (trans (addCongr x here) (lift (.addZ x)))) (weak here)
  · simp only [wk, disj, neg, ren, ren_less]
    refine orLeft (lessIntro head ?_)
    exact trans (symm (trans (addCongr (wk num x) here) (lift (.addS _ head))))
      (weak (weak here))

def lessNext (x y : Term Γ num) :
    From l (iffOf (less x (next y)) (disj (less x y) (.eq x y))) := by
  refine both (intro (elimSome (b := gap x (next y)) here ?_))
    (intro (orElim (p := less x y) (q := .eq x y) here ?_ ?_))
  · simp only [wk, disj, neg, ren, ren_less]
    exact apply (sumAlternatives (wk num x) (wk num y) head)
      (apply (lift (.injective _ _)) (trans here (nextEq _)))
  · refine elimSome (b := gap x y) here ?_
    rw [wk, ren_less]
    exact lessIntro (.succ head) (trans (succCongr (trans (lift (.addS _ head)) here))
      (symm (nextEq (wk num y))))
  · exact lessIntro .zero (trans (succCongr (trans (lift (.addZ x)) here)) (symm (nextEq y)))

end From
end Hstar.Power.Source
