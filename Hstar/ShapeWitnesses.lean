module

public import Hstar.GenericHeadTests

/-!
# Finite witnesses and symbolic templates for head shapes

A shape records the number of binders, the selected binder in application
order, and the number of head arguments. Opaque variables are functions of
all bound inputs, so payload expressions may depend on any of those inputs.
All witnesses of a shape lie between its all-bottom and all-top templates.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

namespace Expr

def unbindLast {α : Type} (n : Nat) : Fin (n + 1) ⊕ α → Option (Fin n ⊕ α) :=
  Sum.elim (Fin.lastCases none (fun j => some (Sum.inl j))) (fun a => some (Sum.inr a))

private theorem unbindLast_env {α : Type} (n : Nat) (inputs : Fin (n + 1) → Behavior)
    (env : α → Behavior) :
    (fun v => Algebra.extend (Sum.elim (fun j => inputs j.castSucc) env)
      (inputs (Fin.last n)) (unbindLast n v)) = Sum.elim inputs env := by
  funext v
  cases v with
  | inl i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [unbindLast, Algebra.extend]
    · simp [unbindLast, Algebra.extend]
  | inr a => rfl

/-- Abstract the finite input block, leaving the external variables free. -/
def abstractInputs {α : Type} : (n : Nat) → Expr (Fin n ⊕ α) → Expr α
  | 0, body => body.rename (Sum.elim Fin.elim0 id)
  | n + 1, body => ((body.rename (unbindLast n)).abstract).abstractInputs n

theorem abstractInputs_apply {α : Type} (n : Nat) (body : Expr (Fin n ⊕ α))
    (env : α → Behavior) (inputs : Fin n → Behavior) :
    Observation.Behavior.applyList (Algebra.eval env (body.abstractInputs n))
      (List.ofFn inputs) = Algebra.eval (Sum.elim inputs env) body := by
  induction n with
  | zero =>
    rw [abstractInputs, List.ofFn_zero, Observation.Behavior.applyList, Algebra.eval_rename]
    congr 1
    funext v
    cases v with
    | inl i => exact Fin.elim0 i
    | inr a => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, Observation.Behavior.applyList_append]
    change Observation.Behavior.app
      (Observation.Behavior.applyList
        (Algebra.eval env (((body.rename (unbindLast n)).abstract).abstractInputs n))
        (List.ofFn (fun j => inputs j.castSucc))) (inputs (Fin.last n)) = _
    rw [ih]
    change Algebra.app
      (Algebra.eval (Sum.elim (fun j => inputs j.castSucc) env)
        (body.rename (unbindLast n)).abstract) (inputs (Fin.last n)) = _
    rw [Algebra.abstract_apply, Algebra.eval_rename, unbindLast_env]

def closeFunction {n : Nat} (body : Expr (Fin n)) : Term :=
  ((body.rename (Sum.inl : Fin n → Fin n ⊕ Empty)).abstractInputs n).close

theorem closeFunction_apply {n : Nat} (body : Expr (Fin n)) (inputs : Fin n → Behavior) :
    Observation.Behavior.applyList (Algebra.denote body.closeFunction) (List.ofFn inputs) =
      Algebra.eval inputs body := by
  rw [closeFunction, Algebra.denote_close, abstractInputs_apply, Algebra.eval_rename]
  rfl

def toHeadExpr {α : Type} : Expr α → Observation.HeadExpr α
  | .var a => .var a
  | .const t => .const (.ofTerm t)
  | .app f x => .app f.toHeadExpr x.toHeadExpr

theorem eval_toHeadExpr {α : Type} (t : Expr α) (env : α → Behavior) :
    t.toHeadExpr.eval env = Algebra.eval env t := by
  induction t with
  | var => rfl
  | const c => exact (Observation.Behavior.denote_eq c).symm
  | app f x hf hx => exact congrArg₂ Observation.Behavior.app hf hx

def joinFree {α : Type} : Expr α → Bool
  | .var _ => true
  | .const t => (Observation.Code.ofTerm t).joinFree
  | .app f x => f.joinFree && x.joinFree

theorem joinFree_rename {α β : Type} (t : Expr α) (ρ : α → β) :
    (t.rename ρ).joinFree = t.joinFree := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ (· && ·) hf hx

theorem joinFree_abstract {α : Type} (t : Expr (Option α)) :
    t.abstract.joinFree = t.joinFree := by
  induction t with
  | var a => cases a <;> rfl
  | const => rfl
  | app f x hf hx =>
    simp only [Expr.abstract, joinFree, Observation.Code.ofTerm, Observation.Code.joinFree,
      Bool.true_and, hf, hx]

theorem joinFree_abstractInputs {α : Type} (n : Nat) (t : Expr (Fin n ⊕ α)) :
    (t.abstractInputs n).joinFree = t.joinFree := by
  induction n with
  | zero => exact t.joinFree_rename _
  | succ n ih =>
    rw [abstractInputs, ih, joinFree_abstract, joinFree_rename]

theorem joinFree_toHeadExpr {α : Type} (t : Expr α) :
    t.toHeadExpr.joinFree = t.joinFree := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ (· && ·) hf hx

theorem joinFree_close (t : Expr Empty) :
    (Observation.Code.ofTerm t.close).joinFree = t.joinFree := by
  induction t with
  | var a => exact Empty.elim a
  | const => rfl
  | app f x hf hx => exact congrArg₂ (· && ·) hf hx

theorem joinFree_closeFunction {n : Nat} (t : Expr (Fin n)) :
    (Observation.Code.ofTerm t.closeFunction).joinFree = t.joinFree := by
  rw [closeFunction, joinFree_close, joinFree_abstractInputs, joinFree_rename]

theorem joinFree_foldl_app {α : Type} (xs : List (Expr α)) (f : Expr α)
    (hf : f.joinFree = true) (hx : ∀ x ∈ xs, x.joinFree = true) :
    (xs.foldl Expr.app f).joinFree = true := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih (.app f x) (Bool.and_eq_true_iff.mpr ⟨hf, hx x (by simp)⟩)
      (fun y hy => hx y (by simp [hy]))

end Expr

namespace Observation.Behavior

theorem eq_of_applyList_ofFn (n : Nat) (f g : Behavior)
    (h : ∀ inputs : Fin n → Behavior, applyList f (List.ofFn inputs) =
      applyList g (List.ofFn inputs)) : f = g := by
  induction n generalizing f g with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply ext
    intro x
    apply ih
    intro inputs
    simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, applyList] using
      h (Fin.cases x inputs)

end Observation.Behavior

/-- `selected` is numbered from zero in application order, not de Bruijn order. -/
structure HeadShape where
  binders : Nat
  selected : Fin binders
  arity : Nat

namespace HeadShape

def witness (s : HeadShape) (bodies : Fin s.arity → Expr (Fin s.binders)) : Term :=
  ((List.ofFn bodies).foldl Expr.app (.var s.selected)).closeFunction

theorem witness_apply (s : HeadShape) (bodies : Fin s.arity → Expr (Fin s.binders))
    (inputs : Fin s.binders → Behavior) :
    Observation.Behavior.applyList (Algebra.denote (s.witness bodies)) (List.ofFn inputs) =
      Observation.Behavior.applyList (inputs s.selected)
        (List.ofFn (fun k => Algebra.eval inputs (bodies k))) := by
  rw [witness, Expr.closeFunction_apply, Expr.eval_foldl_app]
  simp only [Algebra.eval, List.map_ofFn, Function.comp_def]

/-- Lambda-lifted opaque payloads receive all inputs to the witness. -/
def genericExpr (s : HeadShape) : Expr (Fin s.arity) :=
  ((List.ofFn (fun k : Fin s.arity =>
    (List.ofFn (fun j : Fin s.binders => Expr.var (Sum.inl j))).foldl Expr.app
      (.var (Sum.inr k)))).foldl Expr.app (.var (Sum.inl s.selected))).abstractInputs s.binders

def generic (s : HeadShape) : Observation.HeadExpr (Fin s.arity) := s.genericExpr.toHeadExpr

/-- The design note's original template, whose opaque payloads are values. -/
def bareGenericExpr (s : HeadShape) : Expr (Fin s.arity) :=
  ((List.ofFn (fun k : Fin s.arity => Expr.var (Sum.inr k))).foldl Expr.app
    (.var (Sum.inl s.selected))).abstractInputs s.binders

def bareGeneric (s : HeadShape) : Observation.HeadExpr (Fin s.arity) := s.bareGenericExpr.toHeadExpr

theorem bareGeneric_joinFree (s : HeadShape) : s.bareGeneric.joinFree = true := by
  rw [bareGeneric, Expr.joinFree_toHeadExpr, bareGenericExpr, Expr.joinFree_abstractInputs]
  apply Expr.joinFree_foldl_app _ _ rfl
  intro x hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hx
  rw [← hk]
  rfl

theorem bareGeneric_apply (s : HeadShape) (env : Fin s.arity → Behavior)
    (inputs : Fin s.binders → Behavior) :
    Observation.Behavior.applyList (s.bareGeneric.eval env) (List.ofFn inputs) =
      Observation.Behavior.applyList (inputs s.selected) (List.ofFn env) := by
  rw [bareGeneric, Expr.eval_toHeadExpr, bareGenericExpr,
    Expr.abstractInputs_apply, Expr.eval_foldl_app]
  simp only [Algebra.eval, Sum.elim_inl, Sum.elim_inr, List.map_ofFn, Function.comp_def]

theorem generic_joinFree (s : HeadShape) : s.generic.joinFree = true := by
  rw [generic, Expr.joinFree_toHeadExpr, genericExpr, Expr.joinFree_abstractInputs]
  apply Expr.joinFree_foldl_app _ _ rfl
  intro x hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hx
  rw [← hk]
  apply Expr.joinFree_foldl_app _ _ rfl
  intro y hy
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hy
  rw [← hj]
  rfl

theorem generic_apply (s : HeadShape) (env : Fin s.arity → Behavior)
    (inputs : Fin s.binders → Behavior) :
    Observation.Behavior.applyList (s.generic.eval env) (List.ofFn inputs) =
      Observation.Behavior.applyList (inputs s.selected)
        (List.ofFn (fun k => Observation.Behavior.applyList (env k) (List.ofFn inputs))) := by
  rw [generic, Expr.eval_toHeadExpr, genericExpr, Expr.abstractInputs_apply, Expr.eval_foldl_app]
  simp only [Algebra.eval, Sum.elim_inl, Sum.elim_inr, List.map_ofFn,
    Function.comp_def, Expr.eval_foldl_app]

def bottomWitness (s : HeadShape) : Term := s.witness (fun _ => .const .bottom)

def topWitness (s : HeadShape) : Term := s.witness (fun _ => .const .top)

theorem bottomWitness_joinFree (s : HeadShape) :
    (Observation.Code.ofTerm s.bottomWitness).joinFree = true := by
  rw [bottomWitness, witness, Expr.joinFree_closeFunction]
  apply Expr.joinFree_foldl_app _ _ rfl
  intro x hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hx
  rw [← hk]
  rfl

theorem generic_bottom (s : HeadShape) :
    s.generic.eval (fun _ => ⊥) = (Algebra.denote s.bottomWitness : Behavior) := by
  apply Observation.Behavior.eq_of_applyList_ofFn s.binders
  intro inputs
  rw [generic_apply, bottomWitness, witness_apply]
  simp only [Observation.Behavior.applyList_bot, Algebra.eval,
    Observation.Behavior.denote_bottom]

theorem generic_top (s : HeadShape) :
    s.generic.eval (fun _ => ⊤) = (Algebra.denote s.topWitness : Behavior) := by
  apply Observation.Behavior.eq_of_applyList_ofFn s.binders
  intro inputs
  rw [generic_apply, topWitness, witness_apply]
  simp only [Observation.Behavior.applyList_top, Algebra.eval,
    Observation.Behavior.denote_top]

theorem bareGeneric_bottom (s : HeadShape) :
    s.bareGeneric.eval (fun _ => ⊥) = (Algebra.denote s.bottomWitness : Behavior) := by
  apply Observation.Behavior.eq_of_applyList_ofFn s.binders
  intro inputs
  rw [bareGeneric_apply, bottomWitness, witness_apply]
  simp only [Algebra.eval, Observation.Behavior.denote_bottom]

theorem bareGeneric_top (s : HeadShape) :
    s.bareGeneric.eval (fun _ => ⊤) = (Algebra.denote s.topWitness : Behavior) := by
  apply Observation.Behavior.eq_of_applyList_ofFn s.binders
  intro inputs
  rw [bareGeneric_apply, topWitness, witness_apply]
  simp only [Algebra.eval, Observation.Behavior.denote_top]

theorem witness_ne_bot (s : HeadShape) (bodies : Fin s.arity → Expr (Fin s.binders)) :
    (Algebra.denote (s.witness bodies) : Behavior) ≠ ⊥ := by
  intro h
  have hh := s.witness_apply bodies (fun _ => ⊤)
  rw [h, Observation.Behavior.applyList_bot, Observation.Behavior.applyList_top] at hh
  exact Observation.Behavior.bot_ne_top hh

/-- A semantic envelope, not a claim that every intermediate value has an
exact syntactic head shape. It also contains joins of same-shape witnesses. -/
def Within (s : HeadShape) (w : Behavior) : Prop :=
  Algebra.denote s.bottomWitness ≤ w ∧ w ≤ Algebra.denote s.topWitness

/-- A finite closed head form with exactly the prescribed binder count,
selected input, and head-argument count; payload expressions are arbitrary. -/
def HasShape (s : HeadShape) (w : Behavior) : Prop :=
  ∃ bodies : Fin s.arity → Expr (Fin s.binders), w = Algebra.denote (s.witness bodies)

theorem bottomWitness_hasShape (s : HeadShape) :
    s.HasShape (Algebra.denote s.bottomWitness) := ⟨_, rfl⟩

theorem generic_witness (s : HeadShape) (bodies : Fin s.arity → Expr (Fin s.binders)) :
    s.generic.eval (fun k => Algebra.denote ((bodies k).closeFunction)) =
      (Algebra.denote (s.witness bodies) : Behavior) := by
  apply Observation.Behavior.eq_of_applyList_ofFn s.binders
  intro inputs
  rw [s.generic_apply, s.witness_apply]
  simp only [Expr.closeFunction_apply]

theorem witness_within (s : HeadShape) (bodies : Fin s.arity → Expr (Fin s.binders)) :
    s.Within (Algebra.denote (s.witness bodies)) := by
  have hlo := s.generic.eval_mono (env := fun _ => ⊥)
    (env' := fun k => Algebra.denote ((bodies k).closeFunction)) (fun _ => _root_.bot_le)
  have hhi := s.generic.eval_mono
    (env := fun k => Algebra.denote ((bodies k).closeFunction)) (env' := fun _ => ⊤)
    (fun _ => _root_.le_top)
  rw [s.generic_bottom, s.generic_witness] at hlo
  rw [s.generic_top, s.generic_witness] at hhi
  exact ⟨hlo, hhi⟩

theorem HasShape.within {s : HeadShape} {w : Behavior} (h : s.HasShape w) : s.Within w := by
  obtain ⟨bodies, rfl⟩ := h
  exact s.witness_within bodies

theorem within_sup (s : HeadShape) {a b : Behavior} (ha : s.Within a) (hb : s.Within b) :
    s.Within (a ⊔ b) :=
  ⟨ha.1.trans le_sup_left, sup_le ha.2 hb.2⟩

end HeadShape
end Hstar
