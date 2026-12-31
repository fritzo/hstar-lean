module

public import Hstar.Oracle.ChurchSignature
public import Hstar.Oracle.VariableInterpretation
import Hstar.Oracle.VariableSoundness

/-! # Any translated Church term preserves every constructor invariant -/

@[expose] public noncomputable section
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

/-- Apply a curried program to an arbitrary vector of operations. -/
def run (o : Ops A) : {n : Nat} → A → (Fin n → A) → A
  | 0, f, _ => f
  | n+1, f, a => run o (n := n) (o.ap f (a 0)) (fun i => a i.succ)

def eval (o : Ops A) (a : Fin n → A) : Church.Tree n → A
  | .symbol j => a j
  | .app f x => o.ap (eval o a f) (eval o a x)

def ClosedUnder (o : Ops A) (p : A → Prop) : Nat → A → Prop
  | 0, x => p x
  | k+1, f => ∀ x, p x → ClosedUnder o p k (o.ap f x)

def restrict (o : Ops A) (p : A → Prop) : Catalog o where
  fiber r x y := x = y ∧ (r ≠ o.const Observer.universeKey → p x)
  partialEq _ :=
    ⟨fun i => ⟨i.1.symm,fun k => i.1 ▸ i.2 k⟩,fun i j => ⟨i.1.trans j.1,i.2⟩⟩
  self _ _ := ⟨And.left,fun i => ⟨i,fun h => (h rfl).elim⟩⟩

variable {q : Catalog o} {test : A → Prop} {e : A}
def Presents (q : Catalog o) (a : SortExpr) (e : A) (test : A → Prop) :=
  ∀ x y, q.atType a e x y ↔ x = y ∧ test x

variable (m : Actions o)
include m

theorem weaken (i : Presents q a e test) (x : A) :
    Presents q (a.sub .drop) (couple o x e) test := by
  intro y z
  rw [Catalog.atType,term,m.couple_second]
  exact i _ _

theorem operation (i : Presents q a e test) {k : ℕ} {f : A}
    (h : ClosedUnder o test k f) : q.atType (arity a k) e f f := by
  induction k generalizing f a e with
  | zero => exact (i f f).mpr ⟨rfl,h⟩
  | succ k ih =>
    rw [arity,SortExpr.arr,Catalog.atType]
    intro x y j
    obtain ⟨rfl,l⟩ := (i _ _).mp j
    rw [Catalog.atType,term,m.couple_second]
    exact ih i (h x l)

theorem result (i : Presents q a e test) {f : A} (k : q.atType (body sig a) e f f)
    (ops : Fin n → A) (l : ∀ j, ClosedUnder o test (sig j) (ops j)) :
    test (run o f ops) := by
  induction n generalizing a e f with
  | zero => exact ((i f f).mp k).2
  | succ n ih =>
    rw [body,Catalog.atType] at k
    rw [run]
    exact ih (weaken m i _) (k _ _ (operation m i (l 0))) _ (fun j => l j.succ)

theorem invariant (h : Derives (typed [] (Church.typeOf sig) v))
    (e r : A) (j : r ≠ o.const Observer.universeKey)
    (ops : Fin n → A) (l : ∀ i, ClosedUnder o test (sig i) (ops i)) :
    test (run o (o.ap (o.post (term v) e) r) ops) := by
  let q := restrict o test
  have k : q.Equal [] (Church.typeOf sig) v v := Catalog.sound m q h
  have p := k e e trivial
  rw [Church.typeOf,Catalog.atType] at p
  have i : Presents q (.el .newest) (couple o r e) test := by
    intro x y
    rw [Catalog.atType,term,m.couple_first]
    exact and_congr_right fun _ => ⟨fun a => a j,fun a _ => a⟩
  exact result m i (p r r ((q.codes_at m ..).mpr rfl)) ops l

end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
