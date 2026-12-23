module

public import Hstar.A.Topology
import Hstar.GenericABind.Basis
public import Hstar.GenericABind.Adequacy
import Hstar.GenericABind.ConcreteAdequacy

/-! # The point of the sobrification seen by one live pair

A point is an irreducible closed set. It satisfies an open observation
when the set meets that open. Closed callbacks and closed argument stacks
suffice to determine the point uniquely.
-/

@[expose] public section

namespace Hstar.Observation.Behavior.ObservedPair

open GenericABind JoinDegree TopologicalSpace

abbrev Point := IrreducibleCloseds ObservedPair

def generic : Point := ⟨Set.univ, irreducible, isClosed_univ⟩

/-- Lift the open for a callback on a closed stack to the sobrification. -/
def accepts (p : Point) (f : Term) (xs : List Term) : Prop :=
  ((p : Set ObservedPair) ∩ success (Algebra.denote f) (xs.map Code.ofTerm)).Nonempty

private theorem accepts_iff (p : Point) (f : Term) (xs : List Term) :
    accepts p f xs ↔ ∃ q ∈ (p : Set ObservedPair),
      applyList (callback (Algebra.denote f) q.pair) (xs.map Algebra.denote) ≠ ⊥ := by
  unfold accepts Set.Nonempty success
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, trace_iff_applyList_ne_bot, List.map_map,
    Function.comp_def, ← denote_eq]

theorem generic_accepts (f : Term) (xs : List Term) :
    accepts generic f xs ↔ CallbackConverges f xs := by
  rw [callback_adequacy]
  have h := callback_cover (Algebra.denote f) (xs.map Code.ofTerm)
  simp only [trace_iff_applyList_ne_bot, List.map_map, Function.comp_def, ← denote_eq] at h
  rw [accepts_iff]
  simp only [generic, IrreducibleCloseds.coe_mk, Set.mem_univ, true_and]
  exact ⟨fun ⟨q, hq⟩ => h.mpr ⟨q.pair, hq⟩, fun he =>
    (h.mp he).elim fun q hq => ⟨⟨q⟩, hq⟩⟩

private theorem meets_basic (p : Point)
    (hp : ∀ f xs, CallbackConverges f xs → accepts p f xs)
    (g : Behavior) (args : List Code) (q : ObservedPair) (hq : q ∈ success g args) :
    ((p : Set ObservedPair) ∩ success g args).Nonempty := by
  obtain ⟨f, rfl⟩ := exists_term g
  obtain ⟨xs, he⟩ := term_arguments args
  have hc := (trace_iff_applyList_ne_bot _ _).mp ((callback_cover _ args).mpr ⟨q.pair, hq⟩)
  rw [← he] at hc
  obtain ⟨r, hr, ht⟩ := (accepts_iff p f xs).mp (hp f xs ((callback_adequacy _ _).mpr hc))
  rw [he] at ht
  exact ⟨r, hr, (trace_iff_applyList_ne_bot _ _).mpr ht⟩

private theorem meets_open (p : Point)
    (hp : ∀ f xs, CallbackConverges f xs → accepts p f xs)
    {u : Set ObservedPair} (hu : IsOpen u) (q : ObservedPair) (hq : q ∈ u) :
    ((p : Set ObservedPair) ∩ u).Nonempty := by
  change TopologicalSpace.GenerateOpen {v | ∃ f args, v = success f args} u at hu
  induction hu with
  | basic u h =>
    obtain ⟨f, args, rfl⟩ := h
    exact meets_basic p hp f args q hq
  | univ => simpa using p.isIrreducible.1
  | inter u v hu hv ih jh =>
    exact p.isIrreducible.2 u v hu hv (ih hq.1) (jh hq.2)
  | sUnion _ _ ih =>
    obtain ⟨v, hv, hqv⟩ := Set.mem_sUnion.mp hq
    obtain ⟨r, hr, hrv⟩ := ih v hv hqv
    exact ⟨r, hr, Set.mem_sUnion.mpr ⟨v, hv, hrv⟩⟩

/-- Even the one-sided simulation of all successful runs determines the point. -/
theorem generic_unique (p : Point) :
    (∀ f xs, CallbackConverges f xs → accepts p f xs) ↔ p = generic := by
  constructor
  · intro hp
    apply IrreducibleCloseds.ext
    apply Set.eq_univ_of_forall
    intro q
    by_contra hn
    obtain ⟨r, hr, hnr⟩ := meets_open p hp p.isClosed.isOpen_compl q hn
    exact hnr hr
  · rintro rfl f xs
    exact (generic_accepts f xs).mpr

end Hstar.Observation.Behavior.ObservedPair
