module

public import Hstar.Oracle.FiniteConversion

/-! # Finite indices for query proofs

A layout records only how to compile an index to a ranked program.
Substitution is a recursive operation on layouts. Their equality uses
the generated congruence on program leaves, never completed equality.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Formal
open Power (Base Ctx Pred)
open Shallow Generation DataTerms
open Shallow.Basis (concrete)

inductive Layout where
  | eq (x y : Program)
  | imp (p q : Layout)
  | meet (p q : Layout)
  | bind (s : Base) (p : Layout)

variable (z s k : Program)
local notation "F" => basis z s k
local notation "R" => ranked (run z) (run s) (run k)

/-- Environment manipulation is independent of the data presentation. -/
def structural := base (code .bottom) (code .bottom)

def Layout.pull (t : Program) : Layout → Layout
  | .eq x y => .eq (dot x t) (dot y t)
  | .imp p q => .imp (pull t p) (pull t q)
  | .meet p q => .meet (pull t p) (pull t q)
  | .bind a p => .bind a (pull (structural.lift t) p)

theorem Layout.action (p : Layout) (x y : Program) :
    (p.pull x).pull y = p.pull (dot x y) := by
  induction p generalizing x y with
  | eq a b =>
    simp only [pull]
    exact congrArg₂ Layout.eq (structural.assoc a x y) (structural.assoc b x y)
  | imp _ _ i j => simp only [pull,i,j]
  | meet _ _ i j => simp only [pull,i,j]
  | bind a p i =>
    simp only [pull,i]
    exact congrArg (fun u => bind a (p.pull u)) (structural.lift_dot x y)

def language : Language F Layout where
  eq := Layout.eq
  imp := Layout.imp
  meet := Layout.meet
  bind := Layout.bind
  pull p t := p.pull t
  action := Layout.action
  eq_pull _ _ _ := rfl
  imp_pull _ _ _ := rfl
  meet_pull _ _ _ := rfl
  bind_pull _ _ _ := rfl

def Layout.eval (z s k : Program) : Layout → Query
  | .eq x y => Query.eq (run x) (run y)
  | .imp p q => (eval z s k p).imp (eval z s k q)
  | .meet p q => (eval z s k p).meet (eval z s k q)
  | .bind a p => (ranked (run z) (run s) (run k)).bind a (eval z s k p)

theorem run_hd : run (F).hd = concrete.hd := by
  change run (ap (ap (code .c) (code .identity)) (code .k)) = _
  rw [run_ap,run_ap]
  rfl

theorem run_tl : run (F).tl = concrete.tl := by
  change run (ap (ap (code .c) (code .identity)) (ap (code .k) (code .identity))) = _
  rw [run_ap,run_ap,run_ap]
  rfl

theorem run_push (x y : Program) : run ((F).push x y) = concrete.push (run x) (run y) := by
  change run (sub (dot (code .pair) x) y) = _
  rw [run_sub,run_dot]
  rfl

theorem run_lift (t : Program) : run (structural.lift t) = concrete.lift (run t) := by
  change run ((basis t t t).push (basis t t t).hd (dot t (basis t t t).tl)) = _
  rw [run_push,run_hd,run_dot,run_tl]
  rfl

theorem Layout.eval_pull (p : Layout) (t : Program) :
    (p.pull t).eval z s k = (p.eval z s k).pull (run t) := by
  induction p generalizing t with
  | eq => simp only [pull,eval,run_dot,Query.eq_pull]
  | imp _ _ i j => simp only [pull,eval,i,j,Query.imp_pull]
  | meet _ _ i j => simp only [pull,eval,i,j,Query.meet_pull]
  | bind a p i =>
    rw [pull,eval,eval,i,run_lift]
    exact ((R).bind_pull _ _ _).symm

variable {Γ : Ctx} {p : Pred Γ}

def compile (d : Power.Deriv .full p) :
    Proof (language z s k) (fold k) Unrestricted Γ ((language z s k).translate p) :=
  (language z s k).full (iterates z s k) d

def arithmetic (d : Power.Deriv .arithmetic p) :
    Proof (language z s k) (fold k) (ByTable (language z s k) (fold k)) Γ
      ((language z s k).translate p) :=
  (language z s k).arithmetic (iterates z s k) d

end Hstar.Observation.Completion.Reflection.Formal
