module

public import Hstar.Oracle.SetComparison
public import Mathlib.Topology.MetricSpace.PiNat
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.GuardedGeneration

/-! # Observable properties of streams

A stream is an arbitrary program returning the prescribed letter at each
numeral. Nonzero observations on the canonical tables are open in the
product topology. Every open set has a completed test on all such programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open PartrecCompiler (num)
open PiNat (cylinder mem_cylinder_iff)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

variable {α : Type} (a : α → Completion)

/-- No assumptions on a program at non-numerals. -/
def Names (s : ℕ → α) (x : Completion) := ∀ n, app x (embed (num n)) = a (s n)

/-- Each letter has a test returning identity just there and bottom elsewhere. -/
def Separated : Prop :=
  ∀ i, ∃ p, app p (a i) = I ∧ ∀ j, j ≠ i → app p (a j) = BOT

def partialTable (s : ℕ → α) (n : ℕ) :=
  app (Kernel.pack fun i => app K (if i < n then a (s i) else BOT)) BOT

def table (s : ℕ → α) := ⨆ n, partialTable a s n

theorem names_table (s : ℕ → α) : Names a s (table a s) := by
  intro i
  simp only [table, iSup_app_left, partialTable, Kernel.pack_at, k_apply]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le (i + 1) ?_)
  · split
    · exact le_rfl
    exact embed_bot_le _
  rw [ite_eq_left (Nat.lt_succ_self i)]

theorem partial_mono (s : ℕ → α) : Monotone (partialTable a s) := by
  intro n m h
  apply (Kernel.pack_le_iff _ _ _).mpr
  intro i
  rw [k_apply, k_apply]
  split
  · next hi => rw [ite_eq_left (lt_of_lt_of_le hi h)]
  exact embed_bot_le _

theorem partial_eq {s t : ℕ → α} {n : ℕ} (h : t ∈ cylinder s n) :
    partialTable a t n = partialTable a s n := by
  unfold partialTable
  congr 2
  funext i
  split
  · next hi => rw [mem_cylinder_iff.mp h i hi]
  rfl

variable [TopologicalSpace α] [DiscreteTopology α]

theorem open_live (f : Completion) : IsOpen {s | app f (table a s) ≠ BOT} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro s hs
  have exists_stage : ∃ n, app f (partialTable a s n) ≠ BOT := by
    by_contra! he
    exact hs (le_antisymm (app_chain f _ (partial_mono a s) BOT fun n => (he n).le)
      (embed_bot_le _))
  obtain ⟨n, hn⟩ := exists_stage
  refine ⟨cylinder s n, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
  intro t ht eq
  rw [← partial_eq a ht] at hn
  exact hn (le_antisymm ((app_mono le_rfl (le_iSup (partialTable a t) n)).trans_eq eq)
    (embed_bot_le _))

variable {a}

omit [TopologicalSpace α] [DiscreteTopology α] in
theorem test_cylinder (ha : Separated a) (s : ℕ → α) (n : ℕ) :
    ∃ p, ∀ t x, Names a t x →
      (t ∈ cylinder s n → app p x = I) ∧ (t ∉ cylinder s n → app p x = BOT) := by
  induction n with
  | zero =>
    refine ⟨app K I, fun t x _ => ⟨fun _ => k_apply _ _, fun h => ?_⟩⟩
    exact (h (by simp)).elim
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq,off⟩ := ha (s n)
    let lookup := app Generation.box (embed (num n))
    refine ⟨app (app S (comp q lookup)) p, fun t x hx => ?_⟩
    rw [subs_apply, comp_apply, Generation.box_at, hx]
    by_cases he : t n = s n
    · rw [he, hq, identity_apply]
      have eq : t ∈ cylinder s (n+1) ↔ t ∈ cylinder s n := by
        rw [mem_cylinder_iff, mem_cylinder_iff]
        constructor
        · exact fun h i hi => h i (Nat.lt_succ_of_lt hi)
        intro h i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
        · exact h i h'
        exact he
      rw [eq]
      exact hp t x hx
    rw [off _ he, bot_apply]
    exact ⟨fun h => (he (mem_cylinder_iff.mp h n (Nat.lt_succ_self n))).elim, fun _ => rfl⟩

/-- The join ranges over all cylinders inside the open set. -/
theorem select_open (ha : Separated a) {U : Set (ℕ → α)} (hU : IsOpen U) :
    ∃ p, ∀ t x, Names a t x →
      (t ∈ U → app p x = I) ∧ (t ∉ U → app p x = BOT) := by
  choose p hp using test_cylinder ha
  let C := {c : (ℕ → α) × ℕ // cylinder c.1 c.2 ⊆ U}
  refine ⟨⨆ c : C, p c.val.1 c.val.2, fun t x hx => ?_⟩
  rw [iSup_app_left]
  constructor
  · intro ht
    obtain ⟨_, ⟨s,n,rfl⟩, ht, sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => α)).exists_subset_of_mem_open ht hU
    refine le_antisymm (iSup_le fun c => ?_) (le_iSup_of_le ⟨(s,n),sub⟩
      ((hp s n t x hx).1 ht).ge)
    by_cases h : t ∈ cylinder c.val.1 c.val.2
    · exact ((hp _ _ t x hx).1 h).le
    exact ((hp _ _ t x hx).2 h).le.trans (embed_bot_le _)
  intro hn
  exact le_antisymm (iSup_le fun c =>
    ((hp _ _ t x hx).2 fun ht => hn (c.property ht)).le) (embed_bot_le _)

theorem test_open (ha : Separated a) {U : Set (ℕ → α)} (hU : IsOpen U) :
    ∃ p, ∀ t x, Names a t x → (app p x ≠ BOT ↔ t ∈ U) := by
  obtain ⟨p,h⟩ := select_open ha hU
  refine ⟨p, fun t x hx => ⟨fun hn => by_contra fun ht => hn ((h t x hx).2 ht), ?_⟩⟩
  intro ht he
  exact Plotkin.idB_ne_bot (embedding.injective (((h t x hx).1 ht).symm.trans he))

end Hstar.Observation.Completion.StreamOrder
