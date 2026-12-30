module

import Hstar.Oracle.SamplingOutput
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.MaskMeet

/-! # A right adjoint at prime bounds below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Samples

namespace Deflation
local notation "B" => embed (Algebra.denote Term.b)

def Prime (t : Completion) := t ≤ I ∧ ∀ {p q}, p ≤ I → q ≤ I →
  comp p q ≤ t → p ≤ t ∨ q ≤ t

def miss (t : Completion) := Orbit.shift t ⊔ app B t

variable {t p q : Completion}

theorem prime_bot : Prime BOT := by
  refine ⟨embed_bot_le _,fun d e a => ?_⟩
  exact ((zero_comp d e).mp (le_antisymm a (embed_bot_le _))).imp Eq.le Eq.le

theorem miss_le (d : t ≤ I) : miss t ≤ I := by
  apply sup_le <;> apply le_of_app_le <;> intro f <;> rw [identity_apply]
  · apply le_of_app_le
    intro x
    rw [Orbit.shift_at]
    exact app_mono le_rfl ((app_mono d le_rfl).trans_eq (identity_apply _))
  apply le_of_app_le
  intro x
  change app (comp t f) x ≤ _
  rw [comp_apply]
  exact (app_mono d le_rfl).trans_eq (identity_apply _)

theorem miss_I (t : Completion) : app (miss t) I = t := by
  apply ext_app
  intro x
  rw [miss,sup_app,sup_app,Orbit.shift_at,identity_apply]
  change _ ⊔ app (comp t I) x = _
  rw [comp_apply,identity_apply,sup_idem]

theorem miss_iff (h : Prime t) (d : p ≤ I) : p ≤ miss t ↔ app p I ≤ t := by
  refine ⟨fun u => (app_mono u le_rfl).trans_eq (miss_I t),fun u => ?_⟩
  apply dense d
  intro a
  induction a with
  | bot => exact fun _ => embed_bot_le _
  | identity =>
    intro v
    have e : I ≤ t := (identity_apply I).ge.trans ((app_mono v le_rfl).trans u)
    apply le_trans _ (le_sup_right (a := Orbit.shift t) (b := app B t))
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    change app (app I f) x ≤ app (comp t f) x
    rw [identity_apply,comp_apply]
    exact (identity_apply _).ge.trans (app_mono e le_rfl)
  | join a b ha hb =>
    rw [show piece (.join a b) = piece a ⊔ piece b from embed_sup ..]
    exact fun v => sup_le (ha (le_sup_left.trans v)) (hb (le_sup_right.trans v))
  | arrow a b _ _ =>
    intro v
    have w : app (piece (.arrow a b)) I = comp (piece b) (piece a) := by
      apply ext_app
      intro x
      rw [arrow,identity_apply,comp_apply]
    rcases h.2 (bound b) (bound a) (w.ge.trans ((app_mono v le_rfl).trans u)) with hb|ha
    · refine le_trans ?_ (le_sup_right (a := Orbit.shift t) (b := app B t))
      apply le_of_app_le
      intro f
      apply le_of_app_le
      intro x
      change _ ≤ app (comp t f) x
      rw [arrow,comp_apply]
      exact app_mono hb (app_mono le_rfl (lower a x))
    refine le_trans ?_ (le_sup_left (a := Orbit.shift t) (b := app B t))
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    rw [arrow,Orbit.shift_at]
    exact (lower b _).trans (app_mono le_rfl (app_mono ha le_rfl))

theorem Prime.miss_prime (h : Prime t) : Prime (miss t) := by
  refine ⟨miss_le h.1,fun {p q} d e => ?_⟩
  rw [miss_iff h d,miss_iff h e,miss_iff h (prod_le_id d e),point_comp d e]
  exact h.2 (app_le d le_rfl) (app_le e le_rfl)

theorem Prime.post_prime (h : Prime t) : Prime (app B t) := by
  refine ⟨?_,fun {p q} d e => ?_⟩
  · exact le_sup_right.trans (miss_le h.1)
  rw [retain_le_iff d,retain_le_iff e,retain_le_iff (prod_le_id d e),out_comp d e]
  exact h.2 (out_le d) (out_le e)

end Deflation

end Samples

end Hstar.Observation.Completion
