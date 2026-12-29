module

public import Hstar.Oracle.StreamComparison
public import Hstar.Oracle.Streams
import Mathlib.Topology.Baire.LocallyCompactRegular
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.GuardedGeneration

/-! # A strict gain and a boundary for Boolean names

A fixed finite program detects a disjunction of two membership queries.
Infinitely many positive bits also admit a comparison. Finitely many
positive bits do not, even with arbitrary completed programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open PartrecCompiler (num)
open Generation (box box_at)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "S" => embed (Algebra.denote Term.s)

/-- The two selectors are the characteristic values. -/
def bit (b : Bool) := embed (Streams.bit b)

theorem names_stream (s : ℕ → Bool) : Names bit s (Streams.stream s) := Streams.stream_num s

theorem bit_at (b : Bool) (x y : Completion) :
    app (app (bit b) x) y = if b then x else y := by
  cases b
  · change app (app F x) y = y
    approximate_completion
    exact Behavior.falseSelector_apply _ _
  exact k_apply _ _

theorem bit_separated : Separated bit := by
  intro b
  refine ⟨comp (app box (if b then BOT else I)) (app box (if b then I else BOT)), ?_, ?_⟩
  · rw [comp_apply, box_at, box_at, bit_at]
    cases b <;> rfl
  intro c hc
  rw [comp_apply, box_at, box_at, bit_at]
  cases b <;> cases c <;> simp_all

/-- At stream x compute x 0 I (x 1 I BOT). -/
def eitherBit :=
  let read := fun n => comp (app box I) (app box (embed (num n)))
  app (app S (read 0)) (comp (app box BOT) (read 1))

theorem eitherBit_at {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) :
    I ≤ app eitherBit x ↔ s 0 = true ∨ s 1 = true := by
  simp only [eitherBit, subs_apply, comp_apply, box_at, hx 0, hx 1, bit_at]
  have h : ¬ I ≤ BOT := fun e => Plotkin.idB_ne_bot
    (embedding.injective (le_antisymm e (embed_bot_le _)))
  cases s 0 <;> cases s 1 <;> simp [h]

def recurring : Set (ℕ → Bool) := {s | ∀ n, ∃ m, n ≤ m ∧ s m = true}

theorem recurring_isGδ : IsGδ recurring := by
  have e : recurring = ⋂ n : ℕ, ⋃ m : {m : ℕ // n ≤ m}, {s : ℕ → Bool | s m = true} := by
    ext s
    simp only [recurring, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    exact forall_congr' fun n => ⟨fun ⟨m,hm,he⟩ => ⟨⟨m,hm⟩,he⟩, fun ⟨m,he⟩ =>
      ⟨m, m.property, he⟩⟩
  rw [e]
  exact IsGδ.iInter_of_isOpen fun _ => isOpen_iUnion fun m =>
    (isOpen_discrete {true}).preimage (show Continuous (fun s : ℕ → Bool => s m.val) from continuous_apply m.val)

theorem recurring_expresses : Expresses bit recurring :=
  (expresses_iff bit_separated).mpr recurring_isGδ

private theorem dense_tails (b : Bool) :
    Dense {s : ℕ → Bool | ∃ n, ∀ m, n ≤ m → s m = b} := by
  apply dense_iff_inter_open.mpr
  intro U ho hU
  obtain ⟨x,hx⟩ := hU
  obtain ⟨_, ⟨t,n,rfl⟩, _, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  refine ⟨fun i => if i < n then t i else b, sub ?_, n, ?_⟩
  · exact PiNat.mem_cylinder_iff.mpr fun i hi => ite_eq_left hi
  intro m hm
  exact ite_eq_right (not_lt.mpr hm)

theorem finite_not_Gδ : ¬ IsGδ recurringᶜ := by
  intro h
  have frequent : Dense recurring := (dense_tails true).mono (by
    rintro s ⟨n,hx⟩ m
    exact ⟨max n m, le_max_right _ _, hx _ (le_max_left _ _)⟩)
  have finite : Dense recurringᶜ := (dense_tails false).mono (by
    rintro s ⟨n,hx⟩ hs
    obtain ⟨m,hm,e⟩ := hs n
    exact Bool.false_ne_true ((hx m hm).symm.trans e))
  obtain ⟨_,hs,hn⟩ := (Dense.inter_of_Gδ recurring_isGδ h frequent finite).nonempty
  exact hn hs

theorem finite_not_expresses : ¬ Expresses bit recurringᶜ :=
  fun h => finite_not_Gδ h.isGδ

end Hstar.Observation.Completion.StreamOrder
