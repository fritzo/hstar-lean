module

public import Hstar.Oracle.ChurchPath
public import Hstar.Oracle.ChurchExtract

/-! # Explicit argument lists separating compiled data by raw S and K reduction -/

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
variable {sig : Signature n}
namespace Path
open Development
open Computation (terms)
local notation "L" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "P" => Term.pair
local notation "B" => Term.b
variable {u t : Church.Tree n} {x y a c : Term} {p : List Term}
open Computation (raw extract specification)

def node := B ▹ (P ▹ R) ◆ P

def collect : Nat → Term
  | 0 => I
  | k+1 => B ▹ collect k ◆ node

def inputs (sig : Signature n) (i : Fin n) := collect (sig i) ▹ record (.symbol i)

theorem step (k : Nat) (f u : Church.Tree n) :
    Reduces (collect (k+1) ▹ record f ▹ record u) (collect k ▹ record (.app f u)) := by
  apply ((Hstar.comp_apply _ _ _).app_left _).trans
  apply (Hstar.b_apply ..).trans
  apply Reduces.app_right
  apply ((Hstar.comp_apply _ _ _).app_left _).trans
  exact Hstar.b_apply ..

theorem replay {k : Nat} (i : Church.Fits sig k t) :
    Reduces (eval terms (inputs sig) t) (collect k ▹ record t) := by
  induction i with
  | symbol => exact .refl
  | app _ _ ih jh =>
    exact (ih.app (jh.trans (Hstar.identity_apply _))).trans (step ..)

theorem recorded (i : Church.Fits sig 0 t) :
    Reduces (eval terms (inputs sig) t) (record t) :=
  (replay i).trans (Hstar.identity_apply _)

theorem normal {x y : Term} (i : x = L ∨ x = R) (j : Reduces x y) : x = y := by
  rcases j.cases_head with e|⟨_,h,_⟩
  · exact e
  rcases i with rfl|rfl
  · cases h
  cases h with
  | app_left j _ => cases j
  | app_right _ j =>
    cases j with
    | app_left k _ =>
      cases k with
      | app_left l _ => cases l
      | app_right _ l => cases l
    | app_right _ k => cases k

theorem transfer (i : Church.Fits sig 0 t) (j : Represents v t)
    (l : x = L ∨ x = R) (k : Reduces (spine (record t) p) x) :
    Reduces (spine (Computation.execute v I I (inputs sig)) p) x := by
  obtain ⟨_,u,h⟩ := raw j I I (inputs sig)
  obtain ⟨_,e,w⟩ := confluence (spine_le h p) ((spine_le (recorded i) p).trans k)
  exact (normal l w).symm ▸ (spine_le u p).trans e

def probe (sig : Signature n) (t u : Church.Tree n) :=
  I :: (List.ofFn (inputs sig) ++ route t u)

theorem supply (f : Term) (a : Fin n → Term) (p : List Term) :
    spine f (List.ofFn a ++ p) = spine (run terms f a) p := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.cons_append]
    exact ih (f ▹ a 0) _

theorem separates (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w)) (h : extract i ≠ extract j) :
    Separates (Translation.closed v) (Translation.closed w) (probe sig (extract i) (extract j)) := by
  have k := route_correct h
  unfold Separates probe
  change Reduces (spine (Translation.closed v ▹ I) (_ ++ _)) _ ∧
    Reduces (spine (Translation.closed w ▹ I) (_ ++ _)) _
  rw [supply,supply]
  exact ⟨transfer (specification i).1 (specification i).2 (.inl rfl) k.1,
    transfer (specification j).1 (specification j).2 (.inr rfl) k.2⟩

end Path
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
