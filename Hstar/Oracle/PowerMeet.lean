module

public import Hstar.Oracle.PowerArithmetic

/-! # Impredicative intersection and the least pre-fixed point

The intersection of a family of sets is a name, even when the defining
condition quantifies over sets. Its universal property is a derived rule.
-/

@[expose] public section
namespace Hstar.Power
open Base
variable {Γ Δ : Ctx} {s t : Base} {k : Kind}

abbrev Proves {Γ : Ctx} := @Inc .full Γ

def below (a b : Term Γ sets) : Pred Γ := .all num (.imp (extn a) (extn b))

def exchange : Ren (s :: t :: Γ) (t :: s :: Γ)
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there v) => .there (.there v)

def row (c : Pred (sets :: Γ)) : Pred (sets :: num :: Γ) :=
  .imp (ren (upRen sets (fun i => .there i)) c) (.mem (.var (.there .here)) head)

def infimum (c : Pred (sets :: Γ)) : Term Γ sets := .name (.all sets (row c))

theorem sub_wk (a : Expr Γ k) (σ : Sub Γ Δ) :
    sub (upSub t σ) (wk t a) = wk t (sub σ a) := by
  simp only [wk, sub_ren, ren_sub, upSub]

theorem sub_below (a b : Term Γ sets) (σ : Sub Γ Δ) :
    sub σ (below a b) = below (sub σ a) (sub σ b) := by
  simp only [below, extn, head, sub, sub_wk, upSub]

theorem inst_row (c : Pred (sets :: Γ)) (a : Term Γ sets) :
    atTerm (row c) (wk num a) = .imp (wk num (atTerm c a)) (extn a) := by
  have he : (fun {_} i => plug (wk num a) (upRen sets (fun j => .there j) i) :
      Sub (sets :: Γ) (num :: Γ)) =
      (fun {_} i => wk num (plug a i)) := by
    funext u v
    cases v <;> rfl
  unfold row atTerm
  rw [sub, sub_ren, he]
  unfold wk
  rw [ren_sub]
  rfl

def infimumLe (c : Pred (sets :: Γ)) (a : Term Γ sets) :
    Proves (atTerm c a) (below (infimum c) a) := by
  have h := Inc.specialize (l := .full) (row c) (wk num a)
  rw [inst_row] at h
  exact .rightAdj (.curry (.applyImp (.cut (.right _ _) (.cut (.betaL _ trivial) h)) (.left _ _)))

def leInfimum {c : Pred (sets :: Γ)} {a : Term Γ sets}
    (h : Proves c (below (wk sets a) head)) : Proves one (below a (infimum c)) := by
  have hx : Proves (.meet (wk num c) (extn (wk sets a))) (extn head) :=
    .uncurry (.cut (.lift num h) (.counit _))
  have hy := Inc.changeBase exchange hx
  have he : (fun {_} i => exchange (.there i) : Ren (sets :: Γ) (sets :: num :: Γ)) =
      (fun {_} i => upRen sets (fun j => .there j) i) := by
    funext u v
    cases v <;> rfl
  simp only [ren, wk, ren_ren, he, extn, head] at hy
  have hh : wk sets (extn a) = .mem (.var (.there .here)) (ren (fun i => .there (.there i)) a) := by
    simp only [wk, extn, head, ren, ren_ren]
  refine .rightAdj (.implies (.cut (.rightAdj (.curry ?_)) (.betaR _ trivial)))
  rw [hh]
  exact .cut (.glb (.right _ _) (.left _ _)) hy

def lowerTrans {a b c : Term Γ sets} {p : Pred Γ}
    (i : Proves p (below a b)) (j : Proves p (below b c)) : Proves p (below a c) := by
  have hi : Proves (wk num p) (.imp (extn a) (extn b)) := .cut (.lift num i) (.counit _)
  have hj : Proves (wk num p) (.imp (extn b) (extn c)) := .cut (.lift num j) (.counit _)
  exact .rightAdj (.curry (.applyImp (.cut (.left _ _) hj) (.uncurry hi)))

/-- A set expression in one extra set variable, with arbitrary parameters. -/
abbrev Operator (Γ : Ctx) := Term (sets :: Γ) sets

def pre (f : Operator Γ) := below f head
def least (f : Operator Γ) := infimum (pre f)

def leastInduct (f : Operator Γ) (a : Term Γ sets) :
    Proves (below (atTerm f a) a) (below (least f) a) := by
  have i := infimumLe (pre f) a
  unfold pre atTerm at i
  rw [sub_below] at i
  exact i

def infimumGeneric (c : Pred (sets :: Γ)) :
    Proves c (below (wk sets (infimum c)) head) := by
  have hx : Proves (.meet (ren (upRen sets (fun j => .there j)) c)
        (wk sets (extn (infimum c)))) (.mem (.var (.there .here)) head : Pred (sets :: num :: Γ)) :=
    .applyImp (.cut (.right _ _) (.cut (.lift sets (.betaL _ trivial)) (.counit (row c)))) (.left _ _)
  have hy := Inc.changeBase exchange hx
  have he : (fun {_} i => exchange (upRen sets (fun j => .there j) i) :
      Ren (sets :: Γ) (num :: sets :: Γ)) = (fun {_} i => .there i) := by
    funext u v
    cases v <;> rfl
  generalize infimum c = a at hy ⊢
  simp only [ren, wk, ren_ren, he, extn, head] at hy
  refine .rightAdj (.curry ?_)
  simp only [wk, extn, head, ren, ren_ren]
  exact hy

/-- Only one instance of monotonicity, with the other argument generic, is needed. -/
def leastClosed (f : Operator Γ)
    (mono : Proves (below (wk sets (least f)) head)
      (below (wk sets (atTerm f (least f))) f)) :
    Proves one (below (atTerm f (least f)) (least f)) :=
  leInfimum (lowerTrans (.cut (infimumGeneric (pre f)) mono) (.refl (pre f)))

end Hstar.Power
