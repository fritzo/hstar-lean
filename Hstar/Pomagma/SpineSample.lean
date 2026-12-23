module

public import Hstar.SpineClosure
import Hstar.Oracle.CompletedLimits
public import Hstar.A.CompletedPairs
public import Hstar.A.Eventual
public import Hstar.Pomagma.Completed
public import Mathlib.Order.WellFoundedSet
import Hstar.Pomagma.CompletedMaximum

/-! # Infinite range with exact sampling in the observation completion -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Completion TypeConstruction

/-- A directed family of approximations attains its maximum if the concrete
outputs admit no strictly increasing infinite chain. -/
theorem embed_range_of_wellFounded (c : Behavior)
    (hw : (Set.range (Behavior.app c)).WellFoundedOn (· > ·)) :
    Set.range (app (embed c)) = embed '' Set.range (Behavior.app c) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let f := fun b : Below x => Behavior.app c b.val
    have hs : (Set.range f).WellFoundedOn (· > ·) :=
      hw.mono le_rfl (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩)
    obtain ⟨_, ⟨b, rfl⟩, hm⟩ := Set.WellFoundedOn.exists_minimal (α := OrderDual Behavior)
      hs (Set.range_nonempty f)
    refine ⟨f b, ⟨_, rfl⟩, ?_⟩
    rw [app_right]
    refine le_antisymm (le_iSup (fun a : Below x => embed (f a)) b) (iSup_le fun a => ?_)
    obtain ⟨d, ha, hb⟩ := below_directed x a b
    have hd : f d ≤ f b := hm (y := f d) ⟨d, rfl⟩ (Behavior.app_mono le_rfl hb)
    exact (embed_le_iff _ _).mpr ((Behavior.app_mono le_rfl ha).trans hd)
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨embed x, app_embed _ _⟩

local notation "SUC" => (Algebra.denote Term.inr : Behavior)

theorem spine_reverse_wqo :
    (Set.range (Behavior.app spineCast)).PartiallyWellOrderedOn (· ≥ ·) := by
  have h := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set Nat)).image_of_monotone_on
    (f := Behavior.unfoldFromTop SUC) (r' := (· ≥ ·))
    (fun _ _ _ _ e => spine_strictAnti.antitone e)
  refine (h.insert (Behavior.fixed SUC)).mono ?_
  rintro _ ⟨x, rfl⟩
  rcases (spineCast_fixed_iff _).mp (Behavior.intersection_idempotent _ _ x) with e | ⟨n, e⟩
  · exact .inl e
  · exact .inr ⟨n, trivial, e.symm⟩

theorem spine_completed_range :
    Set.range (app (embed spineCast)) = embed '' Set.range (Behavior.app spineCast) := by
  apply embed_range_of_wellFounded
  simpa only [gt_iff_lt, lt_iff_le_not_ge, ge_iff_le] using spine_reverse_wqo.wellFoundedOn

theorem spine_completed_infinite : (Set.range (app (embed spineCast))).Infinite := by
  rw [spine_completed_range]
  apply Set.Infinite.image (f := embed) embedding.injective.injOn
  refine (Set.infinite_range_of_injective spine_strictAnti.injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, (spineCast_fixed_iff _).mpr (.inr ⟨n, rfl⟩)⟩

theorem spine_completed_reverse_wqo :
    (Set.range (app (embed spineCast))).PartiallyWellOrderedOn (· ≥ ·) := by
  rw [spine_completed_range]
  exact spine_reverse_wqo.image_of_monotone_on fun _ _ _ _ h => (embed_le_iff _ _).mpr h

theorem spine_isClosure : isClosure (embed spineCast) := by
  rw [isClosure, app_embed]
  exact congrArg embed spineCast_closed

theorem spine_eventually_sample (f : Completion) :
    ∀ᶠ b in Filter.atTop, app (embed spineCast) (app (embed (Behavior.samplePair b)) f) =
      app (embed spineCast) (app (embed Behavior.aConstructor) f) := by
  apply eventually_sample_of_reverse_wqo spine_isClosure
  exact spine_completed_reverse_wqo.mono (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩)

theorem spine_fusion (h : Completion) : aComm (comp h (embed spineCast)) :=
  aComm_comp_of_reverse_wqo h spine_isClosure spine_completed_reverse_wqo

end Hstar.Pomagma.Completed
