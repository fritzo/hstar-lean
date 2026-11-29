module

public import Hstar.Solvability
public import Hstar.FixedPoint
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Widget.Calc

/-!
# Finite definitions of the observation constants

TOP is represented by Θ J. BOT is represented by the self-application of
S I I. Their equivalences are proved for the concrete contextual observations.
-/

@[expose] public section

namespace Hstar
namespace Term

def top : Term := .app .fixedPoint .j
def diagonal : Term := .app (.app .s .identity) .identity
def bottom : Term := .app .diagonal .diagonal

end Term

namespace Algebra

variable {D : Type*} [CombinatoryAlgebra D]

theorem fixedPointAux_apply (x f : D) :
    denote .fixedPointAux ⬝ x ⬝ f = f ⬝ (x ⬝ x ⬝ f) := by
  simp only [Term.fixedPointAux, denote_close, abstract_apply, eval, extend]

theorem fixedPoint_apply (f : D) :
    denote .fixedPoint ⬝ f = f ⬝ (denote .fixedPoint ⬝ f) :=
  fixedPointAux_apply (denote .fixedPointAux) f

end Algebra

namespace Observation

namespace Code

def diagonal : Code := .app (.app .s .identity) .identity

end Code

theorem Within.identity_contract {n : Nat} {x : Code} {args : List Code}
    (h : Within n (.app .identity x) args) : ∃ m, m < n ∧ Within m x args := by
  obtain ⟨k, hk, hh⟩ := (RootStep.s .k .k x).contract h
  obtain ⟨m, hm, hh⟩ := (RootStep.k x (.app .k x)).contract hh
  exact ⟨m, hm.trans hk, hh⟩

/-- Identity wrappers around S I I stay inside the divergent self-application family. -/
inductive DiagonalFamily : Code → Prop where
  | base : DiagonalFamily .diagonal
  | identity {t : Code} : DiagonalFamily t → DiagonalFamily (.app .identity t)

theorem diagonal_family_not_within (n : Nat) :
    ∀ {t u args}, DiagonalFamily t → DiagonalFamily u → ¬ Within n t (u :: args) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t u args ht hu h
    cases ht with
    | identity ht =>
      obtain ⟨m, hm, hh⟩ := h.identity_contract
      exact ih m hm ht hu hh
    | base =>
      cases h with
      | app h =>
        cases h with
        | app h =>
          cases h with
          | s h =>
            cases h with
            | app h =>
              obtain ⟨m, hm, hh⟩ := h.identity_contract
              exact ih m (by omega) hu (.identity hu) hh

theorem bottom_not_succeeds (args : List Code) :
    ¬ Succeeds (.ofTerm .bottom) args := by
  intro h
  obtain ⟨n, hn⟩ := h.bounded
  cases hn with
  | app hn => exact diagonal_family_not_within _ .base .base hn

theorem bottom_not_converges : ¬ Converges (.ofTerm .bottom) := by
  rintro ⟨_, h⟩
  exact bottom_not_succeeds _ h

/-- The finite SK term Ω represents the observation constant BOT. -/
theorem bottom_equiv : Equiv (.ofTerm .bottom) .bot :=
  (equiv_bot_iff _).mpr bottom_not_converges

namespace Behavior

@[simp] theorem denote_bottom : (Algebra.denote .bottom : Behavior) = ⊥ :=
  (denote_eq _).trans (sound bottom_equiv)

theorem top_apply (x : Behavior) : app ⊤ x = ⊤ := by
  induction x using Quotient.inductionOn with | h x
  apply sound
  apply equiv_of_head
  intro args
  constructor
  · intro _; exact .top _
  · intro _; exact .app (.top _)

/-- A function that is TOP at bottom is TOP everywhere. -/
theorem eq_top_of_app_bot {f : Behavior} (h : app f ⊥ = ⊤) : f = ⊤ := by
  apply _root_.le_top.antisymm
  apply Algebra.le_of_app_le
  intro x
  change app (⊤ : Behavior) x ≤ app f x
  rw [top_apply, ← h]
  exact app_mono le_rfl _root_.bot_le

theorem bot_apply (x : Behavior) : app ⊥ x = ⊥ := by
  induction x using Quotient.inductionOn with | h x
  apply sound
  apply equiv_of_head
  intro args
  simp only [succeeds_app, not_succeeds_bot]

theorem top_unfold (x : Behavior) :
    app (Algebra.denote .top) x = Algebra.denote .top ⊔ x := by
  calc
    app (Algebra.denote .top) x =
        app (app (Algebra.denote .j) (Algebra.denote .top)) x :=
      congrArg (fun f : Behavior => app f x)
        (Algebra.fixedPoint_apply (Algebra.denote .j))
    _ = Algebra.denote .top ⊔ x := Algebra.j_apply (Algebra.denote .top) x

theorem top_le_apply (x : Behavior) :
    (Algebra.denote .top : Behavior) ≤ app (Algebra.denote .top) x := by
  rw [top_unfold]
  exact le_sup_left

theorem top_le_applyArgs (args : List Code) :
    (Algebra.denote .top : Behavior) ≤ ofCode ((Code.ofTerm .top).applyArgs args) := by
  have aux : ∀ (args : List Code) {f : Code}, Algebra.denote (.top : Term) ≤ ofCode f →
      (Algebra.denote .top : Behavior) ≤ ofCode (f.applyArgs args) := by
    intro args
    induction args with
    | nil => exact fun h => h
    | cons x xs ih =>
      intro f hf
      exact ih ((top_le_apply (ofCode x)).trans (app_mono hf le_rfl))
  exact aux args (denote_eq _).le

theorem top_all_probes (args : List Code) : Probe (.ofTerm .top) args := by
  have ht : (⊤ : Behavior) ≤ app (Algebra.denote .top) (ofCode .top) := by
    rw [top_unfold]
    exact le_sup_right
  have h := ht.trans (app_mono (top_le_applyArgs args) le_rfl)
  have hc : Converges (.app ((Code.ofTerm .top).applyArgs args) .top) :=
    h .hole converges_top
  exact (converges_applyArgs _ args).mp ((converges_app_top _).mp hc)

end Behavior

/-- The finite SKJ term Θ J represents the observation constant TOP. -/
theorem top_equiv : Equiv (.ofTerm .top) .top :=
  (equiv_top_iff_probes _).mpr Behavior.top_all_probes

namespace Behavior

@[simp] theorem denote_top : (Algebra.denote .top : Behavior) = ⊤ :=
  (denote_eq _).trans (sound top_equiv)

theorem primitive_i_apply (x : Behavior) : app (ofCode .ident) x = x := by
  induction x using Quotient.inductionOn with | h x
  apply sound
  apply equiv_of_head
  intro args
  simp only [succeeds_app, succeeds_i]

theorem primitive_b_apply (f g x : Behavior) :
    app (app (app (ofCode .compose) f) g) x = app f (app g x) := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  induction x using Quotient.inductionOn with | h x
  apply sound
  apply equiv_of_head
  intro args
  simp only [succeeds_app, succeeds_b]

theorem primitive_w_apply (f x : Behavior) : app (app (ofCode .copy) f) x = app (app f x) x := by
  induction f using Quotient.inductionOn with | h f
  induction x using Quotient.inductionOn with | h x
  apply sound
  apply equiv_of_head
  intro args
  simp only [succeeds_app, succeeds_w]

theorem primitive_i_eq : ofCode .ident = (Algebra.denote .identity : Behavior) := by
  apply Algebra.ext
  intro x
  exact (primitive_i_apply x).trans (Algebra.identity_apply x).symm

theorem primitive_b_eq : ofCode .compose = (Algebra.denote .b : Behavior) := by
  apply Algebra.ext
  intro f
  apply Algebra.ext
  intro g
  apply Algebra.ext
  intro x
  exact (primitive_b_apply f g x).trans (Algebra.b_apply f g x).symm

theorem primitive_w_eq : ofCode .copy = (Algebra.denote .w : Behavior) := by
  apply Algebra.ext
  intro f
  apply Algebra.ext
  intro x
  exact (primitive_w_apply f x).trans (Algebra.w_apply f x).symm

end Behavior

namespace Code

/-- Eliminate the observation constants using finite SKJ definitions. -/
def erase : Code → Term
  | .s => .s
  | .k => .k
  | .j => .j
  | .ident => .identity
  | .compose => .b
  | .copy => .w
  | .bot => .bottom
  | .top => .top
  | .app f x => .app (erase f) (erase x)

theorem erase_equiv (t : Code) : Equiv (.ofTerm t.erase) t := by
  induction t with
  | s => exact .refl _
  | k => exact .refl _
  | j => exact .refl _
  | ident => exact Behavior.equiv_of_eq ((Behavior.denote_eq _).symm.trans Behavior.primitive_i_eq.symm)
  | compose => exact Behavior.equiv_of_eq ((Behavior.denote_eq _).symm.trans Behavior.primitive_b_eq.symm)
  | copy => exact Behavior.equiv_of_eq ((Behavior.denote_eq _).symm.trans Behavior.primitive_w_eq.symm)
  | bot => exact bottom_equiv
  | top => exact top_equiv
  | app _ _ ihf ihx => exact ihf.app ihx

end Code

namespace Behavior

/-- Every behavior represented using instrumentation has a finite SKJ representative. -/
theorem exists_term (b : Behavior) : ∃ t : Term, Algebra.denote t = b := by
  induction b using Quotient.inductionOn with | h t
  exact ⟨t.erase, (denote_eq _).trans (sound t.erase_equiv)⟩

end Behavior
end Observation
end Hstar
