module

public import Hstar.Oracle.StreamNames
import Mathlib.Topology.GDelta.MetrizableSpace
import Hstar.Oracle.CompletedOrder

/-! # Exact complexity of comparison on total streams

One inequality on arbitrary names of streams defines precisely a countable
intersection of open sets. The lower bound uses the same left side for
every property and asks only whether a sequence of observations is live.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Kernel
open PartrecCompiler (num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)

variable {α : Type} (a : α → Completion)

def Expresses (P : Set (ℕ → α)) :=
  ∃ f g, ∀ s x, Names a s x → (s ∈ P ↔ app f x ≤ app g x)

/-- The fixed left side represents the empty zero set. -/
theorem all_live (x : Completion) :
    app project TOP ≤ app project x ↔ ∀ n, app x (embed (num n)) ≠ BOT := by
  rw [project_order]
  constructor
  · intro h n hn
    have hz : app TOP (embed (num n)) = BOT := h (show n ∈ extent x from hn)
    rw [top_apply] at hz
    exact Behavior.bot_ne_top (embedding.injective hz.symm)
  exact fun h n hn => (h n hn).elim

variable [TopologicalSpace α] [DiscreteTopology α] {a} {P : Set (ℕ → α)}

/-- Even restricting correctness to one canonical table per stream
gives the upper bound. -/
theorem comparison_isGδ (f g : Completion) :
    IsGδ {s | app f (table a s) ≤ app g (table a s)} := by
  obtain ⟨u,v,h⟩ := (comparison_iff_tests (table a)
    (fun s => app f (table a s) ≤ app g (table a s))).mp ⟨f,g,fun _ => Iff.rfl⟩
  have eq : {s | app f (table a s) ≤ app g (table a s)} =
      ⋂ i, ({s | app (u i) (table a s) ≠ BOT} ∪ {s | app (v i) (table a s) ≠ BOT}ᶜ) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, not_not, h,
      imp_iff_not_or]
  rw [eq]
  let : MetricSpace (ℕ → α) := PiNat.metricSpace
  exact IsGδ.iInter fun i =>
    (open_live a (u i)).isGδ.union (open_live a (v i)).isClosed_compl.isGδ

theorem Expresses.isGδ (h : Expresses a P) : IsGδ P := by
  obtain ⟨f,g,h⟩ := h
  rw [show P = {s | app f (table a s) ≤ app g (table a s)} from
    Set.ext fun s => h s _ (names_table a s)]
  exact comparison_isGδ _ _

theorem all_live_of_isGδ (ha : Separated a) (h : IsGδ P) :
    ∃ f, ∀ s x, Names a s x →
      (s ∈ P ↔ app project TOP ≤ app project (app f x)) := by
  obtain ⟨U,hU,rfl⟩ := h.eq_iInter_nat
  choose p hp using fun i => test_open ha (hU i)
  refine ⟨pack p, fun s x hx => ?_⟩
  rw [Set.mem_iInter, all_live]
  exact forall_congr' fun i => by rw [pack_at, hp i s x hx]

theorem expresses_iff (ha : Separated a) : Expresses a P ↔ IsGδ P := by
  refine ⟨Expresses.isGδ, fun h => ?_⟩
  obtain ⟨f,hf⟩ := all_live_of_isGδ ha h
  refine ⟨app K (app project TOP), comp project f, fun s x hx => ?_⟩
  rw [k_apply, comp_apply, hf s x hx]

end Hstar.Observation.Completion.StreamOrder
