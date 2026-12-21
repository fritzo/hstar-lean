module

public import Hstar.JoinDegreeCalculus
import Hstar.JoinContinuity
public import Hstar.Polynomial.Types
import Hstar.Polynomial.Inhabitants

/-!
# Bounded witnesses for nullary polynomial casts

One representative per tag suffices for every downstream consumer at once.
A rejected input takes one representative even for the empty signature.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-- Select representatives from a possibly infinite, indexed family. -/
theorem nullary_cover (m : Nat) {ι : Type} [Nonempty ι] (v : ι → Behavior) (x : Behavior)
    (hc : ∀ args, args ∈ x.traces ↔ ∃ i, args ∈ (v i).traces) :
    ∃ t : Finset ι, t.card ≤ max 1 m ∧
      app (raw (fun _ : Fin m => 0)) x = app (raw (fun _ : Fin m => 0)) (t.sup v) := by
  classical
  let R := raw (fun _ : Fin m => 0)
  have low (t : Finset ι) : app R (t.sup v) ≤ app R x := by
    apply app_mono le_rfl
    exact Finset.sup_le fun i _ => (traces_le_iff _ _).mp fun args h => (hc args).mpr ⟨i, h⟩
  by_cases ht : ∃ i, app R (v i) = TOP
  · obtain ⟨i, hi⟩ := ht
    refine ⟨{i}, by simp, le_antisymm ?_ (low _)⟩
    rw [Finset.sup_singleton]
    exact _root_.le_top.trans hi.ge
  let tags := Finset.univ.filter fun j : Fin m => ∃ i, constructorValue j [] ≤ app R (v i)
  have pick (j : ↥tags) : ∃ i, constructorValue j.val [] ≤ app R (v i) :=
    (Finset.mem_filter.mp j.property).2
  choose rep hrep using pick
  let t := tags.attach.image rep
  have hcard : t.card ≤ m := Finset.card_image_le.trans (by
    simpa using Finset.card_le_univ tags)
  refine ⟨t, hcard.trans (le_max_right _ _), le_antisymm ?_ (low t)⟩
  have bound (i : ι) : app R (v i) ≤ app R (t.sup v) := by
    rcases (raw_nullary_fixed_iff (m := m) _).mp (raw_idempotent _ (v i)) with h | ⟨s, h⟩
    · exact (ht ⟨i, h⟩).elim
    change app R (v i) = nullaryJoin s at h
    rw [h]
    apply Finset.sup_le
    intro j hj
    have hj' : j ∈ tags := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,
      (Finset.le_sup (f := fun a => constructorValue a []) hj).trans_eq h.symm⟩
    exact (hrep ⟨j, hj'⟩).trans (app_mono le_rfl (Finset.le_sup
      (Finset.mem_image_of_mem rep (Finset.mem_attach tags ⟨j, hj'⟩))))
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (raw_preservesJoin _).app_le_of_trace_cover ⟨_, bound i⟩
  intro args ha
  obtain ⟨j, hj⟩ := (hc args).mp ha
  exact ⟨v j, hj, bound j⟩

theorem nullary_aConstructor (m : Nat) (g : Behavior) :
    ∃ t : Finset JoinDegree.Instance, t.card ≤ max 1 m ∧
      app (raw (fun _ : Fin m => 0)) (app aConstructor g) =
      app (raw (fun _ : Fin m => 0)) (t.sup (JoinDegree.callback g)) := by
  let : Nonempty JoinDegree.Instance := ⟨⟨(_, _), Algebra.admissible_identity⟩⟩
  exact nullary_cover m _ _ (JoinDegree.callback_cover g)

theorem nullary_degree (m : Nat) (g : Behavior) :
    JoinDegree (max 1 m) (Algebra.comp g (raw (fun _ : Fin m => 0))) := by
  classical
  intro s z hn
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨∅, by simp, by simp, hn⟩
  let : Nonempty ↥s := ⟨⟨i, hi⟩⟩
  have hc (args : List Observation.Code) :
      args ∈ (s.sup id).traces ↔ ∃ j : ↥s, args ∈ j.val.traces := by
    constructor
    · apply Finset.sup_induction (p := fun v : Behavior => args ∈ v.traces →
        ∃ j : ↥s, args ∈ j.val.traces)
      · simp [traces_bot]
      · intro a ha b hb
        rw [traces_sup]
        exact fun h => Or.elim h ha hb
      · exact fun b hb h => ⟨⟨b, hb⟩, h⟩
    · rintro ⟨j, hj⟩
      exact (traces_le_iff _ _).mpr (Finset.le_sup (f := id) j.property) hj
  obtain ⟨t, ht, he⟩ := nullary_cover m (fun j : ↥s => j.val) _ hc
  refine ⟨t.image Subtype.val, Finset.image_subset_iff.mpr (fun j _ => j.property),
    Finset.card_image_le.trans ht, ?_⟩
  rw [Behavior.comp_apply, he] at hn
  simpa only [Behavior.comp_apply, Finset.sup_image, Function.comp_def, id] using hn

end Hstar.Polynomial
