module

public import Hstar.Oracle.PowerArithmetic

/-! # Natural deduction inside the Hilbert calculus

A stack of open assumptions becomes a sequence of implications. Quantification
under the stack uses distribution and vacuous generalization once per assumption.
All constructions return finite proofs in the unrestricted calculus.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base
variable {Γ : Ctx} {s : Base}

/-- Disjunction in terms of classical implication and negation. -/
def disj (p q : Pred Γ) := (neg p).imp q

def arrows : List (Pred Γ) → Pred Γ → Pred Γ
  | [], p => p
  | q :: l, p => arrows l (.imp q p)

/-- The first premise on the list is discharged first. -/
def From (l : List (Pred Γ)) (p : Pred Γ) := Deriv .full (arrows l p)

namespace From
variable {l : List (Pred Γ)} {p q r : Pred Γ}

def lift (d : Deriv .full p) : From l p := by
  induction l generalizing p with
  | nil => exact d
  | cons q l ih => exact ih (.mp (.k p q) d)

def apply (f : From l (.imp p q)) (x : From l p) : From l q := by
  induction l generalizing p q with
  | nil => exact Hilbert.mp f x
  | cons a l ih =>
    exact ih (p := .imp a p) (q := .imp a q)
      (ih (p := .imp a (.imp p q)) (lift (.dist a p q)) f) x

def intro (d : From (p :: l) q) : From l (.imp p q) := d

def weak (d : From l p) : From (q :: l) p :=
  show From l (.imp q p) from apply (lift (.k p q)) d

def here : From (p :: l) p :=
  show From l (.imp p p) from
    lift (.mp (.mp (.dist p (.imp p p) p) (.k p (.imp p p))) (.k p p))

def left (d : From l (.meet p q)) : From l p := apply (lift (.left p q)) d

def right (d : From l (.meet p q)) : From l q := apply (lift (.right p q)) d

def both (d : From l p) (e : From l q) : From l (.meet p q) :=
  apply (apply (lift (.pair p q)) d) e

def absurd (d : From (neg p :: l) .bot) : From l p :=
  apply (lift (.dne p)) (intro d)

def exFalso (d : From l .bot) : From l p := absurd (weak d)

def orLeft (d : From l p) : From l (disj p q) :=
  intro (exFalso (apply here (weak d)))

def orRight (d : From l q) : From l (disj p q) := intro (weak d)

def orElim (d : From l (disj p q)) (u : From (p :: l) r) (v : From (q :: l) r) :
    From l r := by
  refine absurd (apply here (apply (weak (intro v)) (apply (weak d) ?_)))
  exact intro (apply (weak here) (apply (weak (weak (intro u))) here))

/-- The eigenvariable is absent from every undischarged premise. -/
def generalize {b : Pred (s :: Γ)} (d : From (l.map (wk s)) b) : From l (.all s b) := by
  induction l generalizing b with
  | nil => exact Hilbert.generalize d
  | cons p l ih =>
    have f : From l (.all s (.imp (wk s p) b)) := ih (intro d)
    exact intro (apply (weak (apply (lift (.distAll _ _)) f))
      (apply (lift (.vac s p)) here))

def allApply {x y : Pred (s :: Γ)} (d : From l (.all s (.imp x y))) (e : From l (.all s x)) :
    From l (.all s y) := apply (apply (lift (.distAll x y)) d) e

def allLeft {x y : Pred (s :: Γ)} (d : From l (.all s (.meet x y))) : From l (.all s x) :=
  allApply (lift (.generalize (.left x y))) d

def instN {b : Pred (num :: Γ)} (d : From l (.all num b)) (a : Term Γ num) :
    From l (atTerm b a) := apply (lift (.instN b a)) d

def instS {b : Pred (sets :: Γ)} (d : From l (.all sets b)) (i : Var Γ sets) :
    From l (atTerm b (.var i)) := apply (lift (.instS b i)) d

def witnessN {b : Pred (num :: Γ)} (a : Term Γ num) (d : From l (atTerm b a)) :
    From l (someOf num b) := intro (apply (instN (b := neg b) here a) (weak d))

def witnessS {b : Pred (sets :: Γ)} (i : Var Γ sets) (d : From l (atTerm b (.var i))) :
    From l (someOf sets b) := intro (apply (instS (b := neg b) here i) (weak d))

def elimSome {b : Pred (s :: Γ)} (d : From l (someOf s b))
    (e : From (b :: l.map (wk s)) (wk s p)) : From l p := by
  refine absurd (apply (weak d) (generalize (intro ?_)))
  exact apply (weak here) (apply (weak (weak (intro e))) here)

def rewriteN {a b : Term Γ num} (u : Pred (num :: Γ))
    (h : From l (.eq a b)) (d : From l (atTerm u b)) : From l (atTerm u a) :=
  apply (apply (lift (.replace a b u)) h) d

end From
end Hstar.Power.Source
