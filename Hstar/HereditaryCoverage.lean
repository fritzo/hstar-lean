module

public import Hstar.HereditaryCasts
import Hstar.CallbackObservations

/-!
# Typed observation covers and a sufficient hereditary closure premise

TypedCover a f means every finite program-context observation of f is
retained by one finite simply typed term of type a below f. It includes
typed finite terms and operational limits of typed finite unfoldings.
Such a value is fixed by the raw hereditary A cast. Hence typed coverage
of every raw output would prove closure; this output premise is named,
not asserted here.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

def TypedCover (a : TypeCode) (f : Behavior) : Prop :=
  ∀ c : Observation.Context, c.act f ≠ ⊥ → ∃ t : LambdaKappa 0,
    t.HasType Fin.elim0 a ∧ t.denote Fin.elim0 ≤ f ∧ c.act (t.denote Fin.elim0) ≠ ⊥

theorem typedCover_typed {t : LambdaKappa 0} {a : TypeCode}
    (ht : t.HasType Fin.elim0 a) : TypedCover a (t.denote Fin.elim0) := by
  intro c hc
  exact ⟨t, ht, le_rfl, hc⟩

private theorem act_compose (c d : Observation.Context) (f : Behavior) :
    (c.compose d).act f = c.act (d.act f) := by
  induction c with
  | hole => rfl
  | appLeft c t ih => exact congrArg (fun x => app x (ofCode t)) ih
  | appRight t c ih => exact congrArg (app (ofCode t)) ih

theorem raw_fixes_of_typedCover {a : TypeCode} {f : Behavior} (hf : TypedCover a f) :
    app (raw a) f = f := by
  apply le_antisymm ?_ (raw_extensive a f)
  apply le_of_context_ne_bot
  intro c hc
  let d : Observation.Context := c.compose (.appRight (.ofTerm (rawTerm a)) .hole)
  have hd (x : Behavior) : d.act x = c.act (app (raw a) x) := by
    rw [act_compose]
    change c.act (app (ofCode (.ofTerm (rawTerm a))) x) = _
    rw [← denote_eq]
    rfl
  have hn : d.act f ≠ ⊥ := by rwa [hd]
  obtain ⟨t, ht, htf, hobs⟩ := hf d hn
  rw [hd, raw_fixes_typed ht] at hobs
  intro hz
  exact hobs (((c.act_mono htf).trans_eq hz).antisymm _root_.bot_le)

theorem typedCover_fixed {a : TypeCode} (F : Behavior)
    (h : ∀ n, TypedCover a (unfold F n)) : TypedCover a (fixed F) := by
  intro c hc
  have hn : ∃ n, c.act (unfold F n) ≠ ⊥ := by
    by_contra hn
    have hz : ∀ n, c.act (unfold F n) = ⊥ := by simpa only [not_exists, not_not] using hn
    apply hc
    apply le_antisymm _ _root_.bot_le
    exact (fixed_context_le_iff_unfold F ⊥ c).mpr (fun n => (hz n).le)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨t, ht, hl, ho⟩ := h n c hn
  exact ⟨t, ht, hl.trans (unfold_le_fixed F n), ho⟩

/-- Output density for a hereditary code. The Church instance is proved in
`ChurchTreeRepair`. -/
def TypedOutputCover (a : TypeCode) : Prop := ∀ f, TypedCover a (app (raw a) f)

/-- A finite approximant retains the observation through the whole cast,
including any duplication by the observing context. -/
theorem typedOutputCover_iff_finite (a : TypeCode) :
    TypedOutputCover a ↔ ∀ b : Bohm 0, TypedCover a (app (raw a) (b.denote Fin.elim0)) := by
  refine ⟨fun h b => h _, ?_⟩
  intro h f c hc
  let d : Observation.Context := c.compose (.appRight (.ofTerm (rawTerm a)) .hole)
  have hd (x : Behavior) : d.act x = c.act (app (raw a) x) := by
    rw [act_compose]
    change c.act (app (ofCode (.ofTerm (rawTerm a))) x) = _
    rw [← denote_eq]
    rfl
  obtain ⟨b, hb, ho⟩ := d.bohm_ne_bot (show d.act f ≠ ⊥ by rwa [hd])
  rw [hd] at ho
  obtain ⟨t, ht, hle, hobs⟩ := h b c ho
  exact ⟨t, ht, hle.trans (app_mono le_rfl hb), hobs⟩

theorem typedOutputCover_of_finite_readback {a : TypeCode}
    (h : ∀ b : Bohm 0, ∃ t : LambdaKappa 0, t.HasType Fin.elim0 a ∧
      app (raw a) (b.denote Fin.elim0) = t.denote Fin.elim0) : TypedOutputCover a := by
  apply (typedOutputCover_iff_finite a).mpr
  intro b
  obtain ⟨t, ht, he⟩ := h b
  rw [he]
  exact typedCover_typed ht

theorem raw_fixed_iff_typedCover_of_outputCover {a : TypeCode}
    (h : TypedOutputCover a) (f : Behavior) : app (raw a) f = f ↔ TypedCover a f :=
  ⟨fun hf => hf ▸ h f, raw_fixes_of_typedCover⟩

theorem raw_idempotent_of_outputCover {a : TypeCode} (h : TypedOutputCover a) (f : Behavior) :
    app (raw a) (app (raw a) f) = app (raw a) f := raw_fixes_of_typedCover (h f)

theorem raw_closure_of_outputCover {a : TypeCode} (h : TypedOutputCover a) :
    TypeConstruction.IsClosure (raw a) :=
  TypeConstruction.isClosure_of_extensive_idempotent (raw_extensive a)
    (raw_idempotent_of_outputCover h)

end Hstar.Hereditary
