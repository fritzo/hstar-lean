module

import Hstar.GenericABindAssignedOrder
import Hstar.GenericABindFastPaths
public import Hstar.GenericABindDenote
import Hstar.GenericABindFullAdequacy
import Hstar.AReduction
import Hstar.AdjointPairs
import Hstar.Div
import Hstar.BohmStrictness
import Hstar.ALeastness

/-! Three admissible pairs suffice when their join reaches the callback bound. -/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem aConstructor_eq_of_three_pairs (f : Behavior)
    (h : app (app f div) (ofCode .top) ≤
      (app (app f (Algebra.denote .identity)) (Algebra.denote .identity) ⊔
        app (app f div) ⊥) ⊔ app (app f ⊥) (ofCode .top)) :
    app aConstructor f = app (app f div) (ofCode .top) :=
  (aConstructor_callback_bound f).antisymm
    (h.trans (sup_le (sup_le
      (aBind_instance_le f [] Algebra.admissible_identity)
      (aBind_instance_le f [] strictness_generated.admissible))
      (aBind_instance_le f [] safety_generated.admissible)))

/-- A single attaining pair suffices, even if a syntactic join comparison
would fail to recognize absorption of the other instances. -/
theorem aConstructor_eq_of_attaining_pair (f r sectionValue : Behavior)
    (hadm : Algebra.Admissible r sectionValue)
    (h : app (app f div) (ofCode .top) ≤ app (app f r) sectionValue) :
    app aConstructor f = app (app f div) (ofCode .top) :=
  (aConstructor_callback_bound f).antisymm (h.trans (aBind_instance_le f [] hadm))

/-- A retraction-headed callback can depend on the pair in its trailing
arguments. Its first operand must have one pair-independent value. -/
theorem aConstructor_eq_of_retraction_spine (f operand : Behavior)
    (h : ∀ r s, ∃ xs, app (app f r) s = applyList (app r operand) xs) :
    app aConstructor f = app (app f div) (ofCode .top) := by
  apply aConstructor_eq_of_attaining_pair f div ⊥ strictness_generated.admissible
  obtain ⟨xs, hx⟩ := h div (ofCode .top)
  obtain ⟨ys, hy⟩ := h div ⊥
  rw [hx, hy]
  rcases div_range operand with hb | ht
  · rw [hb, applyList_bot, applyList_bot]
  · rw [ht, applyList_top, applyList_top]

/-- A section-headed callback attains the bound at the safety pair,
including after any fixed number of leading lambdas. -/
theorem aConstructor_eq_of_section_spine (f : Behavior) (n : Nat)
    (h : ∀ r s (inputs : Fin n → Behavior), ∃ xs,
      applyList (app (app f r) s) (List.ofFn inputs) = applyList s xs) :
    app aConstructor f = app (app f div) (ofCode .top) := by
  apply aConstructor_eq_of_attaining_pair f ⊥ (ofCode .top) safety_generated.admissible
  apply Eq.le
  apply eq_of_applyList_ofFn n
  intro inputs
  obtain ⟨xs, hx⟩ := h div (ofCode .top) inputs
  obtain ⟨ys, hy⟩ := h ⊥ (ofCode .top) inputs
  rw [hx, hy]
  exact (applyList_top xs).trans (applyList_top ys).symm

/-- The same section is used in every selected call. Payloads may vary
with the entire pair, but the surrounding callback and arity stay fixed. -/
theorem aConstructor_eq_of_section_calls (f : Behavior) (n k : Nat)
    (h : ∀ inputs : Fin n → Behavior, ∃ context : Behavior, ∀ r s,
      ∃ payloads : Fin k → Behavior,
        applyList (app (app f r) s) (List.ofFn inputs) =
          applyList context (List.ofFn fun i => app s (payloads i))) :
    app aConstructor f = app (app f div) (ofCode .top) := by
  apply aConstructor_eq_of_attaining_pair f ⊥ (ofCode .top) safety_generated.admissible
  apply Eq.le
  apply eq_of_applyList_ofFn n
  intro inputs
  obtain ⟨context, hc⟩ := h inputs
  obtain ⟨xs, hx⟩ := hc div (ofCode .top)
  obtain ⟨ys, hy⟩ := hc ⊥ (ofCode .top)
  rw [hx, hy]
  congr 2
  funext i
  exact (top_apply (xs i)).trans (top_apply (ys i)).symm

end Hstar.Observation.Behavior

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

/-- Instantiate the pair slots, leaving the ambient de Bruijn variables alone. -/
def Expr.pairInstance {n : Nat} (body : Expr (n + 2)) (retraction sectionCode : Code) : Expr n :=
  body.subst (Fin.cases (.code sectionCode) (Fin.cases (.code retraction) Expr.var))

theorem Expr.denote_pairInstance {n : Nat} (body : Expr (n + 2)) (retraction sectionCode : Code)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (body.pairInstance retraction sectionCode).denote atoms env =
      Behavior.app (Behavior.app (body.lam.lam.denote atoms env)
        (ofCode retraction)) (ofCode sectionCode) := by
  rw [pairInstance, denote_subst, denote_lam_apply, denote_lam_apply]
  congr 1
  funext i
  exact Fin.cases (denote_code _ _ _) (fun j =>
    Fin.cases (denote_code _ _ _) (fun k => denote_var _ _ k) j) i

/-- The premise is contextual, so it can hold in the presence of live names. -/
theorem contextual_discharge_three_pairs {n : Nat} (body : Expr (n + 2))
    (h : Less (body.pairInstance (.ofTerm .div) .top)
      (((body.pairInstance .ident .ident).join (body.pairInstance (.ofTerm .div) .bot)).join
        (body.pairInstance .bot .top))) :
    Less body.bind (body.pairInstance (.ofTerm .div) .top) ∧
      Less (body.pairInstance (.ofTerm .div) .top) body.bind := by
  constructor
  · apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms _ env
    rw [Expr.denote_bind, Expr.denote_pairInstance, ← Behavior.denote_eq, denote_div]
    exact aConstructor_callback_bound _
  · apply h.trans
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms _ env
    simp only [Expr.denote_join, Expr.denote_pairInstance, Expr.denote_bind,
      ← Behavior.denote_eq, denote_div, primitive_i_eq]
    exact sup_le (sup_le
      (aBind_instance_le _ [] Algebra.admissible_identity)
      (aBind_instance_le _ [] strictness_generated.admissible))
      (aBind_instance_le _ [] safety_generated.admissible)

/-- Agreement at BOT and TOP makes the result independent of the argument,
even when the body mentions ambient variables or other live names. -/
theorem contextual_copy_squeeze {n : Nat} (body : Expr (n + 1)) (x : Expr n)
    (h : Less (body.subst (Fin.cases (.code .top) Expr.var))
      (body.subst (Fin.cases (.code .bot) Expr.var))) :
    Less (body.lam.app x) (body.subst (Fin.cases (.code .bot) Expr.var)) ∧
      Less (body.subst (Fin.cases (.code .bot) Expr.var)) (body.lam.app x) := by
  have lower : Less (body.subst (Fin.cases (.code .bot) Expr.var)) (body.lam.app x) := by
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms _ env
    rw [Expr.denote_app, Expr.denote_lam_apply, Expr.denote_subst]
    apply body.denote_mono_env atoms
    intro i
    exact Fin.cases (by rw [Fin.cases_zero, Expr.denote_code]; exact _root_.bot_le)
      (fun _ => le_rfl) i
  have upper : Less (body.lam.app x) (body.subst (Fin.cases (.code .top) Expr.var)) := by
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms _ env
    rw [Expr.denote_app, Expr.denote_lam_apply, Expr.denote_subst]
    apply body.denote_mono_env atoms
    intro i
    exact Fin.cases (by simp only [Fin.cases_zero, Expr.denote_code]; exact _root_.le_top)
      (fun _ => le_rfl) i
  exact ⟨upper.trans h, lower⟩

end Hstar.GenericABind
