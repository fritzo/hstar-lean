module

public import Hstar.Oracle.PowerPositive

/-! # Finite levels of positive inductive definitions

A definition at level n+1 can use any level n formula as a coefficient,
including negative tests of earlier fixed points. Names are definitional
abbreviations. Closure and induction compile to the same two-sorted calculus
at every finite level.
-/

@[expose] public section
namespace Hstar.Power
open Base
variable {Γ : Ctx} {n : Nat}

/-- A number variable is replaced by its successor. -/
def advance : Sub (num :: Γ) (num :: Γ)
  | _, .here => .succ head
  | _, .there i => .var (.there i)

def numberInd (p : Pred (num :: Γ)) : Pred Γ :=
  .imp (atTerm p .zero) (.imp (.all num (.imp p (sub advance p))) (.all num p))

def mapAll {s : Base} {p q : Pred (s :: Γ)} {l : Scope} (d : Inc l p q) :
    Inc l (.all s p) (.all s q) := .rightAdj (.cut (.counit _) d)

def implication {a b c d : Pred Γ} {l : Scope} (i : Inc l c a) (j : Inc l b d) :
    Inc l (.imp a b) (.imp c d) :=
  .curry (.cut (.applyImp (.left _ _) (.cut (.right _ _) i)) j)

theorem advance_extn (a : Term Γ sets) :
    sub advance (extn a) = .mem (.succ head) (wk num a) := by
  have h : sub (advance (Γ := Γ)) (wk num a) = wk num a := by
    rw [wk, sub_ren]
    have he : (fun {_} i => advance (.there i) : Sub Γ (num :: Γ)) = (fun {_} i => skip i) := rfl
    rw [he]
    have eq {Δ Θ : Ctx} {k : Kind} (b : Expr Δ k) (r : Ren Δ Θ) :
        sub (fun i => .var (r i)) b = ren r b := by
      have hu {Δ Θ : Ctx} (f : Ren Δ Θ) (s : Base) :
          (fun {_} i => upSub s (fun j => .var (f j)) i : Sub (s :: Δ) (s :: Θ)) =
          (fun {_} i => Expr.var (upRen s f i)) := by
        funext t v
        cases v <;> rfl
      induction b generalizing Θ <;> simp only [sub, ren, *]
    exact eq a _
  rw [extn, sub, h]
  rfl

/-- Ordinary induction inherits exactly the permitted scope of comprehension. -/
def numerical {l : Scope} (p : Pred (num :: Γ)) (h : Allowed l p) :
    Inc l one (numberInd p) := by
  let a := Expr.name p
  have z : Inc l (atTerm p .zero) (.mem .zero a) := by
    have d := Inc.pull (plug (.zero : Term Γ num)) (.betaR p h)
    rw [extn, sub, show sub (plug .zero) (wk num a) = a from at_wk a _] at d
    exact d
  have st := Inc.pull advance (.betaR p h)
  rw [advance_extn] at st
  exact .cut (.induct a)
    (implication z (implication (mapAll (implication (.betaL p h) st)) (mapAll (.betaL p h))))

mutual
  /-- Arithmetical formulas with previously defined predicates as atoms. -/
  inductive Level : Nat → {Γ : Ctx} → Pred Γ → Type where
    | eq {n : Nat} {Γ : Ctx} (a b : Term Γ num) : Level n (.eq a b)
    | bot {n : Nat} {Γ : Ctx} : Level n (.bot (Γ := Γ))
    | imp {n : Nat} {Γ : Ctx} {p q : Pred Γ} :
        Level n p → Level n q → Level n (.imp p q)
    | meet {n : Nat} {Γ : Ctx} {p q : Pred Γ} :
        Level n p → Level n q → Level n (.meet p q)
    | all {n : Nat} {Γ : Ctx} {p : Pred (num :: Γ)} : Level n p → Level n (.all num p)
    | prev {n : Nat} {Γ : Ctx} {p : Pred Γ} : Level n p → Level (n+1) p
    | member {n : Nat} {Γ : Ctx} {p : Positive (num :: Γ)} (t : Term Γ num) :
        Body n p → Level (n+1) (.mem t (least (op p)))
  /-- Positive normal form over the preceding language. -/
  inductive Body : Nat → {Γ : Ctx} → Positive Γ → Type where
    | test {n : Nat} {Γ : Ctx} {p : Pred Γ} : Level n p → Body n (.test p)
    | use {n : Nat} {Γ : Ctx} (t : Term Γ num) : Body n (.use t)
    | meet {n : Nat} {Γ : Ctx} {p q : Positive Γ} :
        Body n p → Body n q → Body n (.meet p q)
    | join {n : Nat} {Γ : Ctx} {p q : Positive Γ} :
        Body n p → Body n q → Body n (.join p q)
    | all {n : Nat} {Γ : Ctx} {p : Positive (num :: Γ)} : Body n p → Body n (.all num p)
    | ex {n : Nat} {Γ : Ctx} {p : Positive (num :: Γ)} : Body n p → Body n (.ex num p)
end

def identitySub : Sub Γ Γ := fun i => .var i

theorem sub_identity {k : Kind} (p : Expr Γ k) : sub identitySub p = p := by
  have h {Γ : Ctx} (s : Base) :
      (fun {_} i => upSub s identitySub i : Sub (s :: Γ) (s :: Γ)) =
      (fun {_} i => identitySub i) := by
    funext t v
    cases v <;> rfl
  induction p <;> simp only [sub, *]; rfl

theorem up_identity {s : Base} :
    (fun {_} i => upSub s identitySub i : Sub (s :: Γ) (s :: Γ)) =
      (fun {_} i => identitySub i) := by
  funext t v
  cases v <;> rfl

theorem applied (p : Positive (num :: Γ)) (a : Term Γ sets) :
    atTerm (op p) a = .name (readPos identitySub (wk num a) p) := by
  have he : (fun {_} i => sub (upSub num (plug a)) (upSub num skip i) :
      Sub (num :: Γ) (num :: Γ)) = (fun {_} i => identitySub i) := by
    funext t v
    cases v <;> rfl
  rw [atTerm, op, sub, sub_read, he, sub_wk]
  rfl

/-- Insert an extra variable below the distinguished argument. -/
def under (s : Base) (q : Pred (num :: Γ)) : Pred (num :: s :: Γ) :=
  ren (upRen num (fun i => .there i)) q

/-- Replace each recursive occurrence at t by the formula q[t]. -/
def instantiate {Γ : Ctx} (q : Pred (num :: Γ)) : Positive Γ → Pred Γ
  | .test b => b
  | .use t => atTerm q t
  | .meet a b => .meet (instantiate q a) (instantiate q b)
  | .join a b => .imp (neg (instantiate q a)) (instantiate q b)
  | .all s p => .all s (instantiate (under s q) p)
  | .ex s p => someOf s (instantiate (under s q) p)

def notMono {p q : Pred Γ} (d : Proves p q) : Proves (neg q) (neg p) :=
  implication d (.refl _)

/-- Membership beta acts under both quantifiers. -/
def unfoldBody {Γ : Ctx} (p : Positive Γ) (b : Pred (num :: Γ)) :
    Proves (readPos identitySub (.name b) p) (instantiate b p) := by
  cases p with
  | test p => rw [readPos, instantiate, sub_identity]; exact .refl _
  | use t =>
    have d := Inc.pull (plug t) (.betaL (l := .full) b trivial)
    rw [extn, sub, show sub (plug t) (wk num (.name b)) = .name b from at_wk _ _] at d
    rw [readPos, instantiate, sub_identity]
    exact d
  | meet p q => exact .glb (.cut (.left _ _) (unfoldBody p b)) (.cut (.right _ _) (unfoldBody q b))
  | join p q => exact implication (notMono (unfoldBody p b)) (unfoldBody q b)
  | all s p =>
    rw [readPos, up_identity]
    exact mapAll (unfoldBody p (under s b))
  | ex s p =>
    rw [readPos, up_identity]
    exact notMono (mapAll (notMono (unfoldBody p (under s b))))

def closureFormula (p : Positive (num :: Γ)) : Pred Γ :=
  .all num (.imp (readPos identitySub (wk num (least (op p))) p) (extn (least (op p))))

def leastFormula (p : Positive (num :: Γ)) (q : Pred (num :: Γ)) : Pred Γ :=
  .imp (.all num (.imp (instantiate (under num q) p) q))
    (.all num (.imp (extn (least (op p))) q))

def compileClosure (p : Positive (num :: Γ)) : Proves one (closureFormula p) := by
  have d := positiveClosed p
  rw [applied] at d
  exact .cut d (mapAll (implication (.betaR _ trivial) (.refl _)))

def compileLeast (p : Positive (num :: Γ)) (q : Pred (num :: Γ)) :
    Proves one (leastFormula p q) := by
  have d := leastInduct (op p) (.name q)
  rw [applied] at d
  exact .implies (.cut (mapAll (implication
    (.cut (.betaL _ trivial) (unfoldBody p (under num q))) (.betaR _ trivial)))
    (.cut d (mapAll (implication (.refl _) (.betaL _ trivial)))))

/-- The closure and leastness axioms use the extension of the operator's
body at a set argument. The comparison predicate may use the full level. -/
inductive StageAx (n : Nat) : (Γ : Ctx) → Pred Γ → Type where
  | induction {Γ : Ctx} (q : Pred (num :: Γ)) : Level n q → StageAx n Γ (numberInd q)
  | closed {Γ : Ctx} {k : Nat} (p : Positive (num :: Γ)) (hk : k < n) :
      Body k p → StageAx n Γ (closureFormula p)
  | leastness {Γ : Ctx} {k : Nat} (p : Positive (num :: Γ)) (q : Pred (num :: Γ))
      (hk : k < n) : Body k p → Level n q →
      StageAx n Γ (leastFormula p q)

def stageRules {Γ : Ctx} {q : Pred Γ} : StageAx n Γ q → Proves one q
  | .induction p _ => numerical p trivial
  | .closed p _ _ => compileClosure p
  | .leastness p q _ _ _ => compileLeast p q

def interpretStage {q : Pred Γ} (d : Hilbert (StageAx n) q) : Proves one q :=
  compile stageRules d

end Hstar.Power
