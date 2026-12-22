module

public import Hstar.A.Stopping
import Hstar.A.StagePairs

/-! # Eliminating A for shared retraction and section calls -/

@[expose] public section

namespace Hstar.AStopping

open Observation (Behavior)
open Observation.Behavior ASimpleIdentity

/-- Callback variables in de Bruijn order. -/
abbrev Body := Expr (Fin 2)

/-- The arguments of a nonempty stack may freely mention both fields. -/
inductive Calls where
  | const (t : Term)
  | app (f x : Calls)
  | cancel (x : Calls)
  | probe (x y : Body) (xs : List Body)

namespace Calls

def body : Calls → Body
  | .const t => .const t
  | .app f x => .app f.body x.body
  | .cancel x => .app (.var 1) (.app (.var 0) x.body)
  | .probe x y xs =>
    .app (.var 1) (xs.foldl Expr.app (.app (.app (.var 0) x) y))

def lower : Calls → Term
  | .const t => t
  | .app f x => .app f.lower x.lower
  | .cancel x => x.lower
  | .probe .. => .top

def width : Calls → Nat
  | .const _ => 0
  | .app f x => max f.width x.width
  | .cancel x => x.width
  | .probe _ _ xs => xs.length + 1

private def env (r s : Behavior) : Fin 2 → Behavior := Fin.cases s (Fin.cases r Fin.elim0)

private theorem eval_stack (ρ : Fin 2 → Behavior) (xs : List Body) (f : Body) :
    Algebra.eval ρ (xs.foldl Expr.app f) =
      applyList (Algebra.eval ρ f) (xs.map (Algebra.eval ρ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem upper (e : Calls) (r s : Behavior) (h : Algebra.Admissible r s) :
    Algebra.eval (env r s) e.body ≤ Algebra.denote e.lower := by
  induction e with
  | const => exact le_rfl
  | app f x hf hx => exact app_mono hf hx
  | cancel x hx => exact ((Algebra.admissible_iff r s).mp h _).trans hx
  | probe => rw [lower, denote_top]; exact _root_.le_top

private theorem hit (e : Calls) (d w : Nat) (hw : e.width ≤ w) :
    Algebra.eval (env (decoder d w) (idSec w)) e.body = Algebra.denote e.lower := by
  induction e with
  | const => rfl
  | app f x hf hx =>
    rw [body, lower, Algebra.eval, hf (le_trans (le_max_left _ _) hw),
      hx (le_trans (le_max_right _ _) hw)]
    rfl
  | cancel x hx =>
    change Behavior.app (decoder d w) (Behavior.app (idSec w) (Algebra.eval (env (decoder d w) (idSec w)) x.body)) = _
    rw [decoder_exact]
    exact hx hw
  | probe x y xs =>
    rw [body, lower, Algebra.eval, eval_stack, denote_top]
    let ρ := env (decoder d w) (idSec w)
    exact stack_wide d w (Algebra.eval ρ x) (Algebra.eval ρ y) (xs.map (Algebra.eval ρ))
      (by rw [List.length_map]; exact hw)

/-- The same width works for the whole callback, including nested
applications in arbitrary argument positions. -/
theorem stage_eq (e : Calls) (d : Nat) (hd : e.width < d) :
    Behavior.app (stage d) (Algebra.denote e.body.bindAll) = Algebra.denote e.lower := by
  have he (r s : Behavior) :
      Behavior.app (Behavior.app (Algebra.denote e.body.bindAll) r) s = Algebra.eval (env r s) e.body :=
    Expr.bindAll_apply _ (env r s)
  apply le_antisymm
  · apply (stage_callback _ _ _).mpr
    intro w _
    rw [he]
    exact upper e _ _ (decoder_admissible d w)
  · have h := (stage_callback d (Algebra.denote e.body.bindAll) _).mp le_rfl e.width hd
    rwa [he, hit e _ _ le_rfl] at h

theorem correct (e : Calls) :
    Behavior.app aConstructor (Algebra.denote e.body.bindAll) = Algebra.denote e.lower := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    exact (Expr.bindAll_apply _ (env r s)).le.trans (upper e r s h)
  · exact (e.stage_eq _ (Nat.lt_succ_self _)).ge.trans (app_mono (stage_le _) le_rfl)

end Calls

def spine : Body → List Body → Body × List Body
  | .app f x, xs => spine f (x :: xs)
  | e, xs => (e, xs)

/-- Recognize calls before abstracting the two bound variables. -/
def recognize : Body → Option Calls
  | .const t => some (.const t)
  | .var _ => none
  | .app (.var i) a =>
    if i = 1 then
      match a with
      | .app (.var j) x => if j = 0 then (recognize x).map Calls.cancel else none
      | _ =>
        match spine a [] with
        | (.var j, x :: y :: ys) => if j = 0 then some (.probe x y ys) else none
        | _ => none
    else none
  | .app f x => do return .app (← recognize f) (← recognize x)

/-- The original binder is the fallback for unsupported terms. -/
def lowerBody (e : Body) : Term :=
  match recognize e with
  | some p => if p.body = e then p.lower else .app .aConstructor e.bindAll
  | none => .app .aConstructor e.bindAll

theorem lowerBody_correct (e : Body) :
    (Algebra.denote (lowerBody e) : Behavior) = app aConstructor (Algebra.denote e.bindAll) := by
  unfold lowerBody
  split
  · rename_i p _
    split
    · rename_i h
      rw [← h, p.correct]
    · rfl
  · rfl

end Hstar.AStopping
