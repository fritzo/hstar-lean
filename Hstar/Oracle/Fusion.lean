module

public import Hstar.Num
public import Hstar.Nuum
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Polynomial.Data
import Hstar.ClosedLambda
import Hstar.Plotkin
public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedInduction

/-! # Comparing recursive observations and eliminating raw numeral casts -/

@[expose] public noncomputable section

namespace Hstar.Observation
namespace Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)

/-- Iterate the observation step starting at the observed initial state. -/
theorem fusion_upper {a f g : Completion} (h : comp a f ≤ comp g a) :
    app a (app Y f) ≤ app (app V g) (app a BOT) := by
  apply app_Y_le
  intro n
  induction n with
  | zero => exact le_closure _ _
  | succ n ih =>
    have hs := app_mono h (le_refl (iter f n))
    rw [comp_apply, comp_apply] at hs
    exact hs.trans ((app_mono le_rfl ih).trans (map_closure_le _ _))

theorem fusion_lower {a f g : Completion} (h : comp g a ≤ comp a f) :
    app (app V g) (app a BOT) ≤ app a (app Y f) := by
  apply closure_le (app_mono le_rfl (embed_bot_le _))
  have hs := app_mono h (le_refl (app Y f))
  have he : app Y f = app f (app Y f) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  rwa [comp_apply, comp_apply, ← he] at hs

end Completion

namespace Behavior
open ClosedLambda
open scoped Hstar.ClosedLambda

local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "R" => (Algebra.denote Term.inr : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

private def bothTags := lam1 (v0 ⋆ (v0 ⋆ cst ⊥ ⋆ cst (app K I)) ⋆ cst ⊥)
private def neither := lam1 (v0 ⋆ cst ⊥ ⋆ cst ⊥)

private theorem bothTags_apply (x : Behavior) :
    app bothTags x = app (app x (app (app x ⊥) (app K I))) ⊥ := by
  unfold bothTags
  beta

private theorem neither_apply (x : Behavior) :
    app neither x = app (app x ⊥) ⊥ := by
  unfold neither
  beta

/-- Even agreement at every single raw successor and at the error
and empty values misses a join of two different tags. -/
theorem nuum_mixed_counterexample :
    ∃ f g : Behavior, app f ⊥ = app g ⊥ ∧ app f K = app g K ∧ app f Top.top = app g Top.top ∧
      Algebra.comp f R = Algebra.comp g R ∧ Algebra.comp f numSucc = Algebra.comp g numSucc ∧
      ¬ Algebra.comp f nuumCast ≤ Algebra.comp g nuumCast := by
  have hs (x : Behavior) : app bothTags (inr x) = app neither (inr x) := by
    rw [bothTags_apply, neither_apply, inr_apply, inr_apply]
  have ht : app bothTags Top.top = app neither Top.top := by
    simp only [bothTags_apply, neither_apply, top_apply]
  refine ⟨bothTags, neither, ?_, ?_, ht, ?_, ?_, ?_⟩
  · simp only [bothTags_apply, neither_apply, bot_apply]
  · simp only [bothTags_apply, neither_apply, k_apply]
  · apply ext
    intro x
    rw [comp_apply, comp_apply]
    exact hs x
  · apply ext
    intro x
    rw [comp_apply, comp_apply, numSucc_apply, numGuard_apply]
    rcases numCast_error_or_strict x with he | he
    · rw [he, top_apply, top_apply, sup_top_eq]
      exact ht
    rw [he, sup_bot_eq]
    exact hs _
  · intro h
    have hh := app_mono h (le_refl (K ⊔ inr ⊥))
    rw [comp_apply, comp_apply, nuumCast_preservesJoin _ _, nuumCast_k,
      nuumCast_inr_eq, nuumCast_bot, bothTags_apply, neither_apply] at hh
    simp only [sup_app, k_apply, inr_apply, bot_apply, bot_sup_eq, sup_bot_eq] at hh
    exact Plotkin.idB_ne_bot (le_antisymm hh _root_.bot_le)

/-- For an additive left observer it suffices to check the images of
the individual constructors under any closure above the raw optional cast. -/
theorem maaybe_elim {t f g : Behavior} (hc : ∀ x, x ≤ app t x)
    (hi : ∀ x, app t (app t x) = app t x) (hr : rawMaaybe ≤ t)
    (hf : PreservesJoin f) (hb : app f ⊥ ≤ app g ⊥) (ht : app f Top.top ≤ app g Top.top)
    (hk : app f (app t K) ≤ app g (app t K))
    (hs : Algebra.comp f (Algebra.comp t R) ≤ Algebra.comp g (Algebra.comp t R)) :
    Algebra.comp f t ≤ Algebra.comp g t := by
  rw [comp_le_iff_of_idempotent t f g hi]
  intro p hp
  have hraw := le_antisymm ((app_mono hr (le_refl p)).trans_eq hp) (rawMaaybe_extensive p)
  by_cases he : p ≤ maaybeEnvelope
  · have bound (v : Behavior) (hv : Polynomial.ConstructorJoin maaybeArity v)
        (hl : v ≤ p) : app f v ≤ app g p := by
      induction hv with
      | bot => exact hb.trans (app_mono le_rfl _root_.bot_le)
      | head i xs hlen heval =>
        rcases maaybe_constructor_cases i xs hlen heval with rfl | ⟨a, rfl⟩
        · exact (app_mono le_rfl (hc _)).trans (hk.trans
            (app_mono le_rfl ((app_mono le_rfl hl).trans_eq hp)))
        have hh := app_mono hs (le_refl a)
        simp only [comp_apply] at hh
        exact (app_mono le_rfl (hc _)).trans (hh.trans
          (app_mono le_rfl ((app_mono le_rfl hl).trans_eq hp)))
      | sup _ _ hu hv =>
        rw [hf]
        exact sup_le (hu (le_sup_left.trans hl)) (hv (le_sup_right.trans hl))
    let c := Context.appRight (.ofTerm (termOf f)) .hole
    have act (v : Behavior) : c.act v = app f v := by
      change app (ofCode (.ofTerm (termOf f))) v = _
      rw [← denote_eq, denote_termOf]
    have h := Polynomial.context_le_of_constructor_joins maaybeCast (maaybe_traceCover p)
      ((maaybe_valid_iff p).mpr ((maaybeErase_le_identity_iff p).mpr he)) c
      (z := app g p) (fun v hv hl => by rw [act]; exact bound v hv (hl.trans_eq hraw))
    rw [act] at h
    change app f (app rawMaaybe p) ≤ _ at h
    rwa [hraw] at h
  rw [hraw.symm.trans (rawMaaybe_raise_of_not_le_envelope he)]
  exact ht

theorem nuum_elim {f g : Behavior} (hf : PreservesJoin f)
    (hb : app f ⊥ ≤ app g ⊥) (ht : app f Top.top ≤ app g Top.top) (hk : app f K ≤ app g K)
    (hs : Algebra.comp f (Algebra.comp R nuumCast) ≤
      Algebra.comp g (Algebra.comp R nuumCast)) :
    Algebra.comp f nuumCast ≤ Algebra.comp g nuumCast := by
  apply maaybe_elim nuumCast_extensive nuumCast_idempotent _ hf hb ht
  · rwa [nuumCast_k]
  · have he : Algebra.comp nuumCast R = Algebra.comp R nuumCast := by
      apply ext
      intro x
      rw [comp_apply, comp_apply]
      exact nuumCast_inr_eq x
    rwa [he]
  apply Algebra.le_of_app_le
  intro x
  rw [nuumCast_unfold]
  exact (app_mono le_rfl (intersection_extensive _ _ x)).trans (intersection_left _ _ x)

end Behavior
end Hstar.Observation
