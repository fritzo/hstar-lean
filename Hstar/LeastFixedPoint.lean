module

public import Hstar.Solvability
import Hstar.Constants

/-!
# Operational leastness of a finite fixed-point combinator

With U = W I, `fixed f = U (B f U)` unfolds literally to `f (fixed f)`.
Every such head unfolding consumes observation steps. Induction on the
finite observation therefore proves leastness without assuming a domain
model or an infinitary approximation axiom.
-/

@[expose] public section

namespace Hstar
namespace Observation

namespace Code

def selfApply : Code := .app .copy .ident
def fixed (f : Code) : Code := .app .selfApply (.app (.app .compose f) .selfApply)

end Code

theorem fixed_unfold_head (f : Code) (args : List Code) :
    Succeeds (.fixed f) args ↔ Succeeds (.app f (.fixed f)) args := by
  simp only [Code.fixed, Code.selfApply, succeeds_app, succeeds_w, succeeds_i, succeeds_b]

/-- A recursive call is exposed by a strictly shorter successful observation. -/
theorem Within.fixed_contract {n : Nat} {f : Code} {args : List Code}
    (h : Within n (.fixed f) args) :
    ∃ m, m < n ∧ Within m (.app f (.fixed f)) args := by
  cases h with
  | app h =>
    cases h with
    | app h =>
      cases h with
      | w h =>
        cases h with
        | app h =>
          cases h with
          | app h =>
            cases h with
            | i h =>
              cases h with
              | app h =>
                cases h with
                | app h =>
                  cases h with
                  | b h => exact ⟨_, by omega, h⟩

private theorem guarded_fixed_transfer {p f x : Code}
    (contract : ∀ {n args}, Within n p args → ∃ m, m < n ∧ Within m (.app f p) args)
    (hfx : Less (.app f x) x) (n : Nat) :
    ∀ {t u args rest}, Within n t args → Replace p x t u →
      List.Forall₂ (Replace p x) args rest → Probe u rest := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t u args rest h ht hs
    have hrec : ∀ {m t u xs ys}, m < n → Within m t xs → Replace p x t u →
        List.Forall₂ (Replace p x) xs ys → Probe u ys :=
      fun hm hh hr hss => ih _ hm hh hr hss
    cases ht with
    | hole =>
      obtain ⟨m, hm, hh⟩ := contract h
      exact hfx.probes rest (hrec hm hh (.app (.refl _ _ f) .hole) hs)
    | app hf hx =>
      cases h with
      | app h =>
        exact (probe_app _ _ _).mpr (hrec (Nat.lt_succ_self _) h hf (.cons hx hs))
    | s => exact h.fixed_probe_transfer hrec hs
    | k => exact h.fixed_probe_transfer hrec hs
    | j => exact h.fixed_probe_transfer hrec hs
    | i => exact h.fixed_probe_transfer hrec hs
    | b => exact h.fixed_probe_transfer hrec hs
    | w => exact h.fixed_probe_transfer hrec hs
    | bot => exact h.fixed_probe_transfer hrec hs
    | top => exact h.fixed_probe_transfer hrec hs

/-- A program is below every prefixed point of its step if exposing the
recursive call consumes part of every successful head observation. -/
theorem guarded_le_prefixed {p f x : Code}
    (contract : ∀ {n args}, Within n p args → ∃ m, m < n ∧ Within m (.app f p) args)
    (hfx : Less (.app f x) x) : Less p x := by
  intro c hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨n, hn⟩ := hk.bounded
  exact (guarded_fixed_transfer contract hfx n hn (c.replace _ _) (Replace.list_refl _ _ _)).converges

theorem fixed_transfer {f x : Code} (hfx : Less (.app f x) x) (n : Nat) :
    ∀ {t u args rest}, Within n t args → Replace (.fixed f) x t u →
      List.Forall₂ (Replace (.fixed f) x) args rest → Probe u rest :=
  guarded_fixed_transfer Within.fixed_contract hfx n

/-- Least-prefixed-point induction for the concrete observations. -/
theorem fixed_le_prefixed {f x : Code} (hfx : Less (.app f x) x) : Less (.fixed f) x :=
  guarded_le_prefixed Within.fixed_contract hfx

namespace Behavior

/-- The operational fixed point, formed by finite application alone. -/
def fixed (f : Behavior) : Behavior :=
  app (ofCode .selfApply) (app (app (ofCode .compose) f) (ofCode .selfApply))

@[simp] theorem fixed_ofCode (f : Code) : fixed (ofCode f) = ofCode (.fixed f) := rfl

theorem fixed_unfold (f : Behavior) : fixed f = app f (fixed f) := by
  induction f using Quotient.inductionOn with | h f
  exact sound (equiv_of_head (fixed_unfold_head f))

theorem fixed_le {f x : Behavior} (hfx : app f x ≤ x) : fixed f ≤ x := by
  induction f using Quotient.inductionOn with | h f
  induction x using Quotient.inductionOn with | h x
  exact fixed_le_prefixed hfx

/-- Rolling the factors of a composition rolls its least fixed point. -/
theorem fixed_comp (f g : Behavior) :
    fixed (Algebra.comp f g) = app f (fixed (Algebra.comp g f)) := by
  let a := fixed (Algebra.comp f g)
  let b := fixed (Algebra.comp g f)
  have ha : a = app f (app g a) := (fixed_unfold _).trans (comp_apply _ _ _)
  have hb : b = app g (app f b) := (fixed_unfold _).trans (comp_apply _ _ _)
  change a = app f b
  apply le_antisymm
  · apply fixed_le
    rw [comp_apply, ← hb]
  · have h : b ≤ app g a := by
      apply fixed_le
      rw [comp_apply, ← ha]
    exact (app_mono le_rfl h).trans_eq ha.symm

theorem fixed_comp_self (f : Behavior) : fixed (Algebra.comp f f) = fixed f := by
  apply le_antisymm
  · apply fixed_le
    rw [comp_apply, ← fixed_unfold f]
    exact (fixed_unfold f).symm.le
  · exact fixed_le (fixed_comp f f).symm.le

end Behavior
end Observation

namespace Term

def selfApply : Term := .app .w .identity

/-- A finite SK implementation of the operational least-fixed-point program. -/
def leastFixedPoint : Term := Expr.close (Expr.abstract
  (.app (.const .selfApply)
    (.app (.app (.const .b) (.var none)) (.const .selfApply))))

end Term

namespace Observation.Behavior

theorem selfApply_eq : ofCode .selfApply = (Algebra.denote .selfApply : Behavior) := by
  change app (ofCode .copy) (ofCode .ident) = _
  rw [primitive_w_eq, primitive_i_eq]
  rfl

theorem leastFixedPoint_apply (f : Behavior) :
    app (Algebra.denote .leastFixedPoint) f = fixed f := by
  have h : app (Algebra.denote .leastFixedPoint) f =
      app (Algebra.denote .selfApply)
        (app (app (Algebra.denote .b) f) (Algebra.denote .selfApply)) := by
    rw [Term.leastFixedPoint, Algebra.denote_close]
    exact Algebra.abstract_apply _ Empty.elim f
  rw [h]
  simp only [fixed, primitive_b_eq, selfApply_eq]

end Observation.Behavior
end Hstar
