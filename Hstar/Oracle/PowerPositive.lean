module

public import Hstar.Oracle.PowerMeet

/-! # Compiling positive operators to least fixed points

Earlier definitions and arbitrary parameters may occur inside tests.
The single recursive predicate is separate. Positivity produces a finite
order derivation, with no semantic monotonicity premise.
-/

@[expose] public section
namespace Hstar.Power
open Base
variable {Γ Δ Θ : Ctx} {s : Base}

/-- Positive normal form with a distinguished recursive predicate. -/
inductive Positive : Ctx → Type where
  | test {Γ : Ctx} (p : Pred Γ) : Positive Γ
  | use {Γ : Ctx} (n : Term Γ num) : Positive Γ
  | meet {Γ : Ctx} (a b : Positive Γ) : Positive Γ
  | join {Γ : Ctx} (a b : Positive Γ) : Positive Γ
  | all {Γ : Ctx} (s : Base) (p : Positive (s :: Γ)) : Positive Γ
  | ex {Γ : Ctx} (s : Base) (p : Positive (s :: Γ)) : Positive Γ

def readPos {Γ Δ : Ctx} (σ : Sub Γ Δ) (x : Term Δ sets) : Positive Γ → Pred Δ
  | .test p => sub σ p
  | .use n => .mem (sub σ n) x
  | .meet a b => .meet (readPos σ x a) (readPos σ x b)
  | .join a b => .imp (neg (readPos σ x a)) (readPos σ x b)
  | .all s p => .all s (readPos (upSub s σ) (wk s x) p)
  | .ex s p => someOf s (readPos (upSub s σ) (wk s x) p)

theorem sub_read (p : Positive Γ) (σ : Sub Γ Δ) (τ : Sub Δ Θ) (x : Term Δ sets) :
    sub τ (readPos σ x p) = readPos (fun i => sub τ (σ i)) (sub τ x) p := by
  have liftMap {Γ Δ Θ : Ctx} (f : Sub Δ Θ) (g : Sub Γ Δ) (s : Base) :
      (fun {_} v => sub (upSub s f) (upSub s g v) : Sub (s :: Γ) (s :: Θ)) =
      (fun {_} v => upSub s (fun v => sub f (g v)) v) := by
    funext t v
    cases v with
    | here => rfl
    | there v => exact sub_wk _ _
  induction p generalizing Δ Θ <;>
    simp only [readPos, someOf, neg, sub, sub_sub, sub_wk, *]

def underImp {h p p' q q' : Pred Γ} (a : Proves (h.meet p') p)
    (b : Proves (h.meet q) q') : Proves (h.meet (p.imp q)) (p'.imp q') := by
  refine .curry (.cut (.glb (.cut (.left _ _) (.left _ _)) ?_) b)
  exact .applyImp (.cut (.left _ _) (.right _ _))
    (.cut (.glb (.cut (.left _ _) (.left _ _)) (.right _ _)) a)

def underNeg {h p q : Pred Γ} (a : Proves (h.meet p) q) :
    Proves (h.meet (neg q)) (neg p) := underImp a (.right _ _)

def underAll {h : Pred Γ} {p q : Pred (s :: Γ)} (a : Proves ((wk s h).meet p) q) :
    Proves (h.meet (.all s p)) (.all s q) :=
  .rightAdj (.cut (.glb (.left _ _) (.cut (.right _ _) (.counit _))) a)

theorem wk_below (a b : Term Γ sets) :
    wk s (below a b) = below (wk s a) (wk s b) := by
  simp only [below, wk, extn, head, ren, ren_ren, upRen]

def readMono {Γ Δ : Ctx} (σ : Sub Γ Δ) (x y : Term Δ sets) (p : Positive Γ) :
    Proves ((below x y).meet (readPos σ x p)) (readPos σ y p) := by
  cases p with
  | test => exact .right _ _
  | use n =>
    have d := Inc.specialize (l := .full) ((extn x).imp (extn y)) (sub σ n)
    have h (a : Term _ sets) :
        sub (plug (sub σ n)) (extn a) = .mem (sub σ n) a := by
      rw [extn, sub, show sub (plug (sub σ n)) (wk num a) = a from at_wk a _]
      rfl
    rw [atTerm, sub, h, h] at d
    exact .uncurry d
  | meet a b =>
    exact .glb (.cut (.glb (.left _ _) (.cut (.right _ _) (.left _ _))) (readMono σ x y a))
      (.cut (.glb (.left _ _) (.cut (.right _ _) (.right _ _))) (readMono σ x y b))
  | join a b => exact underImp (underNeg (readMono σ x y a)) (readMono σ x y b)
  | all s p =>
    refine underAll ?_
    rw [wk_below]
    exact readMono _ _ _ p
  | ex s p =>
    refine underNeg (underAll (underNeg ?_))
    rw [wk_below]
    exact readMono _ _ _ p

def skip : Sub Γ (s :: Γ) := fun v => .var (.there v)
def op (p : Positive (num :: Γ)) : Operator Γ :=
  .name (readPos (upSub num skip) (wk num head) p)

def opMono (p : Positive (num :: Γ)) (a : Term Γ sets) :
    Proves (below (wk sets a) head) (below (wk sets (atTerm (op p) a)) (op p)) := by
  let σ : Sub (sets :: Γ) (sets :: Γ) := fun i => wk sets (plug a i)
  have he : (fun {_} i => sub (upSub num σ) (upSub num (skip (s := sets) (Γ := Γ)) i) :
      Sub (num :: Γ) (num :: sets :: Γ)) = (fun {_} i => upSub num skip i) := by
    funext t v
    cases v <;> rfl
  have hs : wk sets (atTerm (op p) a) = sub σ (op p) := by
    rw [wk, atTerm, ren_sub]; rfl
  rw [hs, op, sub, sub_read, he, sub_wk]
  refine .rightAdj (.curry (.cut (.glb (.left _ _) (.cut (.right _ _) (.betaL _ trivial)))
    (.cut ?_ (.betaR _ trivial))))
  rw [wk_below]
  exact readMono _ _ _ _

def positiveClosed (p : Positive (num :: Γ)) :
    Proves one (below (atTerm (op p) (least (op p))) (least (op p))) :=
  leastClosed _ (opMono p _)

end Hstar.Power
