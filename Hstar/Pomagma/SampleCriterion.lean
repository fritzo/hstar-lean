module

import Hstar.Oracle.CompletedLimits
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
public import Hstar.A.Eventual
public import Hstar.Pomagma.Completed
public import Mathlib.Order.WellFoundedSet
import Hstar.Pomagma.CompletedMaximum

/-! # Exact sampling and finite positive tests -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Filter Completion

local notation "A" => embed Behavior.aConstructor
local notation "trial" => fun b => embed (Behavior.samplePair b)

/-- A single successful stack eventually works at every budget, even for a
completed callback. -/
theorem eventually_sample_trace (f : Completion) (args : List Code)
    (h : args ∈ (app A f).carrier) :
    ∀ᶠ b in atTop, args ∈ (app (trial b) f).carrier := by
  rw [app_right, Completion.mem_iSup] at h
  obtain ⟨c, hc⟩ := h
  exact (Behavior.samplePair_eventually_trace c.val args hc).mono fun _ hb =>
    embed_app_le le_rfl c.property hb

/-- If a cast stabilizes, the finitely many exceptional budgets can each
be excluded by one positive observation on the *uncast* callback. -/
theorem eventually_sample_iff_finite_tests (c f : Completion) :
    (∀ᶠ b in atTop, app c (app (trial b) f) = app c (app A f)) ↔
      ∃ tests : Finset (List Code), ↑tests ⊆ (app A f).carrier ∧
        ∀ b, ↑tests ⊆ (app (trial b) f).carrier → app c (app (trial b) f) = app c (app A f) := by
  classical
  constructor
  · intro h
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    let bad := {b : Fin n // app c (app (trial b.val) f) ≠ app c (app A f)}
    have sep (b : bad) : ∃ args ∈ (app A f).carrier, args ∉ (app (trial b.val.val) f).carrier := by
      apply Set.not_subset.mp
      intro he
      exact b.property (congrArg (app c) (le_antisymm
        (app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le _)) le_rfl) he))
    choose test ht hm using sep
    refine ⟨Finset.univ.image test, ?_, ?_⟩
    · intro args ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact ht b
    intro b hb
    by_cases e : n ≤ b
    · exact hn b e
    by_contra hbad
    let i : bad := ⟨⟨b, Nat.lt_of_not_ge e⟩, hbad⟩
    exact hm i (hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · rintro ⟨tests, ht, he⟩
    have h : ∀ᶠ b in atTop, ∀ args ∈ tests, args ∈ (app (trial b) f).carrier :=
      (eventually_all_finset tests).mpr fun args ha => eventually_sample_trace f args (ht ha)
    exact h.mono fun b hb => he b fun args ha => hb args ha

theorem eventually_sample_iff_finite_image {c : Completion} (hc : isClosure c) (f : Completion) :
    (∀ᶠ b in atTop, app c (app (trial b) f) = app c (app A f)) ↔
      (Set.range fun b => app c (app (trial b) f)).Finite := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    let y := fun b => app c (app (trial b) f)
    refine (((Set.finite_Iio n).image y).insert (app c (app A f))).subset ?_
    rintro _ ⟨b, rfl⟩
    rcases lt_or_ge b n with hb | hb
    · exact .inr ⟨b, hb, rfl⟩
    · exact .inl (hn b hb)
  · exact fun h => eventually_sample_of_reverse_wqo hc f h.partiallyWellOrderedOn

theorem eventually_sample_iff_reverse_wqo {c : Completion} (hc : isClosure c) (f : Completion) :
    (∀ᶠ b in atTop, app c (app (trial b) f) = app c (app A f)) ↔
      (Set.range fun b => app c (app (trial b) f)).PartiallyWellOrderedOn (· ≥ ·) :=
  ⟨fun h => ((eventually_sample_iff_finite_image hc f).mp h).partiallyWellOrderedOn,
    eventually_sample_of_reverse_wqo hc f⟩

end Hstar.Pomagma.Completed
