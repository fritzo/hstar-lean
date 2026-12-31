module

public import Hstar.Oracle.ChurchSignature
public import Hstar.Oracle.SpineSK
public import Hstar.Combinators

/-! # Following a difference between trees with arguments alone -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
variable {n : Nat}
namespace Translation
open DependentSyntax
namespace Parametric
namespace Fold
open DependentSyntax.Church
namespace Path
open Development
local notation "L" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "P" => Term.pair
variable {u t : Church.Tree n} {x y a c : Term} {p : List Term}

def index : Nat → Term
  | 0 => P ▹ L ▹ I
  | k+1 => P ▹ R ▹ index k

def record : Church.Tree n → Term
  | .symbol i => P ▹ L ▹ index i.val
  | .app f u => P ▹ R ▹ (P ▹ record f ▹ record u)

def Separates (x y : Term) (p : List Term) :=
  Reduces (spine x p) L ∧ Reduces (spine y p) R

theorem earlier (i : Reduces x a) (j : Reduces y c) (h : Separates a c p) : Separates x y p :=
  ⟨(spine_le i p).trans h.1,(spine_le j p).trans h.2⟩

theorem takeLeft (x y : Term) : Reduces (L ▹ x ▹ y) x := .single (.k x y)
theorem takeRight (x y : Term) : Reduces (R ▹ x ▹ y) y :=
  .head (.app_left (.k I x) y) (Hstar.identity_apply y)

theorem left (i : Separates x y p) (a c : Term) :
    Separates (P ▹ x ▹ a) (P ▹ y ▹ c) (L :: p) :=
  earlier (x := P ▹ x ▹ a ▹ L) (y := P ▹ y ▹ c ▹ L) (p := p)
    ((Hstar.pair_apply x a L).trans (takeLeft ..))
    ((Hstar.pair_apply y c L).trans (takeLeft ..)) i

theorem right (i : Separates x y p) (a c : Term) :
    Separates (P ▹ a ▹ x) (P ▹ c ▹ y) (R :: p) :=
  earlier (x := P ▹ a ▹ x ▹ R) (y := P ▹ c ▹ y ▹ R) (p := p)
    ((Hstar.pair_apply a x R).trans (takeRight ..))
    ((Hstar.pair_apply c y R).trans (takeRight ..)) i

theorem lr : Separates L R [] := ⟨.refl,.refl⟩
theorem rl : Separates R L [R,L] := ⟨takeRight ..,takeLeft ..⟩

def digits : Nat → Nat → List Term
  | 0, _ => [L]
  | _+1, 0 => [L,R,L]
  | i+1, j+1 => R :: digits i j

theorem digits_correct {i j : Nat} (h : i ≠ j) :
    Separates (index i) (index j) (digits i j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => contradiction
    | succ => exact left lr _ _
  | succ i ih =>
    cases j with
    | zero => exact left rl _ _
    | succ j => exact right (ih (fun e => h (congrArg Nat.succ e))) _ _

def route : Church.Tree n → Church.Tree n → List Term
  | .symbol i, .symbol j => R :: digits i.val j.val
  | .symbol _, .app _ _ => [L]
  | .app _ _, .symbol _ => [L,R,L]
  | .app f u, .app g v =>
    if f = g then R :: R :: route u v else R :: L :: route f g

theorem route_correct (h : t ≠ u) : Separates (record t) (record u) (route t u) := by
  induction t generalizing u with
  | symbol i =>
    cases u with
    | symbol j =>
      have l : i.val ≠ j.val := fun e => h (congrArg Church.Tree.symbol (Fin.ext e))
      exact right (digits_correct l) _ _
    | app => exact left lr _ _
  | app f x ih jh =>
    cases u with
    | symbol => exact left rl _ _
    | app g y =>
      rw [route]
      split
      · rename_i e
        exact right (right (jh fun l => h (by rw [e,l])) _ _) _ _
      · rename_i e
        exact right (left (ih e) _ _) _ _

end Path
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
