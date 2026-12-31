module

public import Hstar.Oracle.ChurchReduction

/-! # Distinct inert tags for decoding constructor trees after raw S and K reduction -/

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
variable {sig : Signature n} {i : Fin n}
namespace Computation
open Development
local notation "J" => Term.j
variable {t : Church.Tree n}

def count : Nat → Term
  | 0 => J
  | i+1 => J ▹ count i

def number : Term → Option Nat
  | .j => some 0
  | .app .j x => (number x).map Nat.succ
  | _ => none

theorem number_iff (x : Term) (i : Nat) : number x = some i ↔ count i = x := by
  induction i generalizing x with
  | zero =>
    rw [count,number.eq_def]
    split <;> simp_all
    grind
  | succ i ih =>
    rw [count,number.eq_def]
    split <;> simp_all
    grind

def tag (i : Fin n) := J ▹ count i.val

def printTree (t : Church.Tree n) := eval terms tag t

def parse (n : Nat) : Term → Option (Church.Tree n)
  | .app .j x => do
    let i ← number x
    if h : i < n then some (.symbol ⟨i,h⟩) else none
  | .app f x => do
    let a ← parse n f
    let b ← parse n x
    return .app a b
  | _ => none

theorem not_j (t : Church.Tree n) : printTree t ≠ J := by
  cases t <;> intro h <;> contradiction

theorem print_app (f x : Church.Tree n) :
    printTree (.app f x) = printTree f ▹ printTree x := rfl

theorem parse_app {f : Term} (h : f ≠ J) (x : Term) :
    parse n (f ▹ x) = (parse n f).bind fun a => (parse n x).bind fun b => some (.app a b) := by
  cases f <;> first | rfl | exact (h rfl).elim

theorem parse_print (t : Church.Tree n) : parse n (printTree t) = some t := by
  induction t with
  | symbol i =>
    change parse n (J ▹ count i.val) = _
    rw [parse,(number_iff ..).mpr rfl]
    simp [i.isLt]
  | app f x ih jh => rw [print_app,parse_app (not_j f),ih,jh]; rfl

theorem print_parse {x : Term} (a : parse n x = some t) : printTree t = x := by
  induction x generalizing t with
  | s | k | j => contradiction
  | app f x ih jh =>
    by_cases h : f = J
    · subst f
      rw [parse] at a
      cases z : number x with
      | none => simp [z] at a
      | some i =>
        rw [z] at a
        by_cases l : i < n
        · change (if h : i < n then some (Church.Tree.symbol ⟨i,h⟩) else none) = some t at a
          rw [dite_eq_left l,Option.some.injEq] at a
          subst t
          exact congrArg (Term.app J) ((number_iff ..).mp z)
        simp [l] at a
    rw [parse_app h] at a
    obtain ⟨p,k,w⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨q,l,z⟩ := Option.bind_eq_some_iff.mp w
    cases Option.some.inj z
    exact congrArg₂ Term.app (ih k) (jh l)

inductive Inert : Term → Prop
  | j : Inert J
  | app {x y : Term} : Inert x → Inert y → Inert (x ▹ y)

theorem count_inert (i : Nat) : Inert (count i) := by
  induction i with
  | zero => exact .j
  | succ i ih => exact .app .j ih

theorem inert (t : Church.Tree n) : Inert (printTree t) := by
  induction t with
  | symbol i => exact .app .j (count_inert i.val)
  | app _ _ ih jh => exact .app ih jh

theorem Inert.stuck {x y : Term} (i : Inert x) (k : Step x y) : False := by
  induction k with
  | k => cases i with
    | app h _ => cases h with
      | app l _ => cases l
  | s => cases i with
    | app h _ => cases h with
      | app l _ => cases l with
        | app p _ => cases p
  | app_left _ _ ih => cases i with | app h _ => exact ih h
  | app_right _ _ ih => cases i with | app _ h => exact ih h

theorem Inert.normal {x y : Term} (i : Inert x) (k : Reduces x y) : x = y := by
  rcases k.cases_head with e|⟨_,h,_⟩
  · exact e
  exact (i.stuck h).elim

end Computation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
