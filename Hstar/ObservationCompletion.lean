module

public import Hstar.GeneratedPairs
public import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.CompleteLattice.Basic

/-!
# Completion of the observational join order

Elements are unions of solvability profiles of definable behaviors. This
complete lattice embeds the observational quotient, preserving its order,
binary joins, and operational fixed-point unfolding suprema. Soundness is
then proved against all completed upper bounds, not only definable ones.

This constructs the completed observation order. Extension of application
to arbitrary completed elements, or identification with a specified Scott
model, is a separate semantic obligation.
-/

@[expose] public section

namespace Hstar.Observation

namespace Behavior

def traces (b : Behavior) : Set (List Code) :=
  Quotient.liftOn b (fun t args => Probe t args) (by
    intro t u h
    funext args
    exact propext ⟨h.1.probes args, h.2.probes args⟩)

theorem traces_le_iff (x y : Behavior) : traces x ⊆ traces y ↔ x ≤ y := by
  induction x using Quotient.inductionOn with | h x
  induction y using Quotient.inductionOn with | h y
  change ProbeLess x y ↔ Less x y
  exact (less_iff_probes x y).symm

theorem traces_bot : traces ⊥ = ∅ := by
  ext args
  change Probe .bot args ↔ False
  constructor
  · rintro ⟨n, hn⟩
    exact not_succeeds_bot _ hn
  · exact False.elim

theorem traces_sup (x y : Behavior) : traces (x ⊔ y) = traces x ∪ traces y := by
  induction x using Quotient.inductionOn with | h x
  induction y using Quotient.inductionOn with | h y
  ext args
  change Probe (.join x y) args ↔ Probe x args ∨ Probe y args
  constructor
  · rintro ⟨n, hn⟩
    rcases (succeeds_join _ _ _).mp hn with hx | hy
    · exact Or.inl ⟨n, hx⟩
    · exact Or.inr ⟨n, hy⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n, (succeeds_join _ _ _).mpr (Or.inl hn)⟩
    · exact ⟨n, (succeeds_join _ _ _).mpr (Or.inr hn)⟩

theorem traces_fixed (f : Behavior) : traces (fixed f) = ⋃ n, traces (unfold f n) := by
  induction f using Quotient.inductionOn with | h f
  change traces (fixed (ofCode f)) = ⋃ n, traces (unfold (ofCode f) n)
  rw [fixed_ofCode]
  simp only [unfold_ofCode]
  ext args
  simp only [Set.mem_iUnion]
  change Probe (.fixed f) args ↔ ∃ n, Probe (.iterate f n) args
  simp only [Probe, fixed_succeeds_iff]
  exact exists_comm

end Behavior

/-- The union completion of the definable solvability profiles. -/
structure Completion where
  carrier : Set (List Code)
  covered : ∀ {args}, args ∈ carrier →
    ∃ b : Behavior, args ∈ b.traces ∧ b.traces ⊆ carrier

namespace Completion

@[ext] theorem ext {x y : Completion} (h : x.carrier = y.carrier) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : PartialOrder Completion where
  le x y := x.carrier ⊆ y.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h h' := ext (Set.Subset.antisymm h h')

instance : SupSet Completion where
  sSup s := {
    carrier := {args | ∃ c ∈ s, args ∈ c.carrier}
    covered := by
      rintro args ⟨c, hc, ha⟩
      obtain ⟨b, hb, hbc⟩ := c.covered ha
      exact ⟨b, hb, fun _ h => ⟨c, hc, hbc h⟩⟩ }

instance : CompleteLattice Completion := completeLatticeOfSup Completion (by
  intro s
  constructor
  · intro c hc args ha
    exact ⟨c, hc, ha⟩
  · intro z hz args ha
    obtain ⟨c, hc, ha⟩ := ha
    exact hz hc ha)

def embed (b : Behavior) : Completion where
  carrier := b.traces
  covered := fun h => ⟨b, h, Set.Subset.rfl⟩

theorem embed_le_iff (x y : Behavior) : embed x ≤ embed y ↔ x ≤ y :=
  Behavior.traces_le_iff x y

def embedding : Behavior ↪o Completion where
  toFun := embed
  inj' := fun _ _ h => le_antisymm ((embed_le_iff _ _).mp h.le) ((embed_le_iff _ _).mp h.ge)
  map_rel_iff' := embed_le_iff _ _

/-- Definable profiles are join-dense in the completed observation order. -/
theorem eq_sSup_below (c : Completion) :
    c = sSup {d | ∃ b : Behavior, d = embed b ∧ d ≤ c} := by
  apply le_antisymm
  · intro args ha
    obtain ⟨b, hb, hbc⟩ := c.covered ha
    exact ⟨embed b, ⟨b, rfl, hbc⟩, hb⟩
  · apply sSup_le
    rintro d ⟨b, rfl, hbc⟩
    exact hbc

theorem embed_bot_le (z : Completion) : embed ⊥ ≤ z := by
  change Behavior.traces ⊥ ⊆ z.carrier
  rw [Behavior.traces_bot]
  exact Set.empty_subset _

theorem embed_sup_le_iff (x y : Behavior) (z : Completion) :
    embed (x ⊔ y) ≤ z ↔ embed x ≤ z ∧ embed y ≤ z := by
  change Behavior.traces (x ⊔ y) ⊆ z.carrier ↔ _
  rw [Behavior.traces_sup]
  exact Set.union_subset_iff

theorem embed_sup (x y : Behavior) : embed (x ⊔ y) = embed x ⊔ embed y := by
  apply le_antisymm
  · exact (embed_sup_le_iff _ _ _).mpr ⟨le_sup_left, le_sup_right⟩
  · exact sup_le ((embed_le_iff _ _).mpr le_sup_left) ((embed_le_iff _ _).mpr le_sup_right)

/-- Fixed-point unfolding suprema survive this embedding. -/
theorem embed_fixed_le_iff (f : Behavior) (z : Completion) :
    embed (Behavior.fixed f) ≤ z ↔ ∀ n, embed (Behavior.unfold f n) ≤ z := by
  constructor
  · intro h n
    exact ((embed_le_iff _ _).mpr (Behavior.unfold_le_fixed f n)).trans h
  · intro h args ha
    change args ∈ Behavior.traces (Behavior.fixed f) at ha
    rw [Behavior.traces_fixed] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact h n hn

theorem embed_fixed (f : Behavior) :
    embed (Behavior.fixed f) = ⨆ n, embed (Behavior.unfold f n) := by
  apply le_antisymm
  · exact (embed_fixed_le_iff _ _).mpr
      (fun n => le_iSup (fun n : Nat => embed (Behavior.unfold f n)) n)
  · exact iSup_le (fun n => (embed_le_iff _ _).mpr (Behavior.unfold_le_fixed f n))

open Behavior (PairData GeneratedPair pairFold pairApproximants generatedPairs)

theorem embed_pairFold_le_iff (ps : List PairData) (z : Completion) :
    embed (pairFold ps) ≤ z ↔ ∀ p ∈ ps, embed (Algebra.pair p.1 p.2) ≤ z := by
  induction ps with
  | nil =>
    simp only [pairFold, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    exact iff_true_intro (embed_bot_le z)
  | cons p ps ih =>
    rw [pairFold, embed_sup_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Exact generated-family soundness for arbitrary completed upper bounds. -/
theorem embed_generatedPairs_le_iff (z : Completion) :
    embed generatedPairs ≤ z ↔
      ∀ p, GeneratedPair p → embed (Algebra.pair p.1 p.2) ≤ z := by
  change embed (Behavior.fixed (Algebra.denote .pairStep)) ≤ z ↔ _
  rw [embed_fixed_le_iff]
  simp only [Behavior.unfold_pairStep, embed_pairFold_le_iff]
  constructor
  · intro h p hp
    obtain ⟨n, hn⟩ := hp.mem_approximant
    exact h n p hn
  · intro h n p hp
    exact h p (Behavior.pairApproximants_generated n p hp)

/-- The specified supremum, now in a complete observation order. -/
def A : Completion := sSup
  {c | ∃ r t : Behavior, Algebra.Admissible r t ∧ c = embed (Algebra.pair r t)}

theorem mem_A (args : List Code) : args ∈ A.carrier ↔
    ∃ r t : Behavior, Algebra.Admissible r t ∧ args ∈ (Algebra.pair r t).traces := by
  constructor
  · rintro ⟨c, ⟨r, t, hrt, rfl⟩, ha⟩
    exact ⟨r, t, hrt, ha⟩
  · rintro ⟨r, t, hrt, ha⟩
    exact ⟨embed (Algebra.pair r t), ⟨r, t, hrt, rfl⟩, ha⟩

/-- Each admissible pair lies below `A`. -/
theorem embed_pair_le_A {r t : Behavior} (h : Algebra.Admissible r t) :
    embed (Algebra.pair r t) ≤ A :=
  le_sSup ⟨r, t, h, rfl⟩

/-- The supremum ranges over closed SKJ representatives, as required. -/
theorem A_eq_sSup_terms : A = sSup {c | ∃ r t : Term,
    Algebra.Admissible (Algebra.denote r : Behavior) (Algebra.denote t) ∧
      c = embed (Algebra.pair (Algebra.denote r) (Algebra.denote t))} := by
  apply le_antisymm
  · apply sSup_le
    rintro c ⟨r, t, hrt, rfl⟩
    obtain ⟨r', hr⟩ := Behavior.exists_term r
    obtain ⟨t', ht⟩ := Behavior.exists_term t
    apply le_sSup
    exact ⟨r', t', by simpa only [hr, ht] using hrt, by rw [hr, ht]⟩
  · apply sSup_le
    rintro c ⟨r, t, hrt, rfl⟩
    exact le_sSup ⟨Algebra.denote r, Algebra.denote t, hrt, rfl⟩

theorem generatedPairs_sound : embed generatedPairs ≤ A := by
  apply (embed_generatedPairs_le_iff _).mpr
  intro p hp
  exact le_sSup ⟨p.1, p.2, hp.admissible, rfl⟩

theorem A_le_embed_generatedPairs_iff : A ≤ embed generatedPairs ↔
    ∀ r t : Behavior, Algebra.Admissible r t → Algebra.pair r t ≤ generatedPairs := by
  constructor
  · intro h r t hrt
    have hp : embed (Algebra.pair r t) ≤ A := le_sSup ⟨r, t, hrt, rfl⟩
    exact (embed_le_iff _ _).mp (hp.trans h)
  · intro h
    apply sSup_le
    rintro c ⟨r, t, hrt, rfl⟩
    exact (embed_le_iff _ _).mpr (h r t hrt)

theorem generatedPairs_eq_A_of_complete
    (complete : ∀ r t : Behavior, Algebra.Admissible r t → Algebra.pair r t ≤ generatedPairs) :
    embed generatedPairs = A := by
  apply generatedPairs_sound.antisymm
  apply sSup_le
  rintro _ ⟨r, t, hrt, rfl⟩
  exact (embed_le_iff _ _).mpr (complete r t hrt)

/-- A finite witness must realize the completed supremum, not just a definable LUB. -/
def ADefinable : Prop := ∃ t : Term, embed (Algebra.denote t) = A

theorem ADefinable_of_generated_complete
    (complete : ∀ r t : Behavior, Algebra.Admissible r t → Algebra.pair r t ≤ generatedPairs) :
    ADefinable := by
  refine ⟨.generatedPairs, ?_⟩
  rw [Behavior.denote_generatedPairs]
  exact generatedPairs_eq_A_of_complete complete

end Completion
end Hstar.Observation
