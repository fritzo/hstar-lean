module

public import Hstar.Oracle.StreamReflection
import Hstar.Oracle.AnalyticPaths
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.HornFamilies
public import Hstar.Oracle.InductiveReflection
import Hstar.Oracle.OpenGraph

/-! # Induction on sets and exclusion have the same scope on streams

A single assertion that the least fixed point contains every vertex
captures exactly the coanalytic sets, with arbitrary completed parameters.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Kernel Reflection MeasureTheory
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

/-- The argument is a program acting on zero sets. A challenge pairs a
proposed closed set with an observer separating it from the full set. -/
def totalTest :=
  let a := comp project (comp hd tl)
  let b := comp project (app (app S hd) a)
  let g := app K (app project BOT)
  let l := concrete.push (a ⊔ b) (comp (probe project g) tl)
  let r := concrete.push b (app K (pair TOP BOT))
  app Horn.curryConsumer (concrete.push l r)

theorem totalTest_at (f : Completion) :
    NoRoot (app totalTest f) ↔ (operator f).lfp = Set.univ := by
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  have eq : NoRoot (app totalTest f) ↔ NoRoot (inductionTest f BOT) := by
    simp only [totalTest, inductionTest, counterexample, NoRoot, Horn.curry_at, push_at, hd_pair,
      tl_pair, comp_apply, sup_app, subs_apply, k_apply, step]
  rw [eq, induction_iff, full]
  exact ⟨fun sub => Set.Subset.antisymm (Set.subset_univ _) sub, fun e => e ▸ Set.Subset.rfl⟩

variable {α : Type} (a : α → Completion) (P : Set (ℕ → α))

def ByInduction :=
  ∃ f, ∀ s x, Names a s x → (s ∈ P ↔ (operator (app f x)).lfp = Set.univ)

theorem ByInduction.reflected (h : ByInduction a P) : Reflected a P := by
  obtain ⟨f,hf⟩ := h
  refine ⟨comp totalTest f, fun s x hx => ?_⟩
  rw [comp_apply, totalTest_at, hf s x hx]

variable {a P} [TopologicalSpace α] [DiscreteTopology α]

theorem byInduction_of_analytic_compl (ha : Separated a) (h : AnalyticSet Pᶜ) :
    ByInduction a P := by
  obtain ⟨E,ho,hE⟩ := analytic_paths h
  obtain ⟨f,hf⟩ := graph_operator ha E ho
  refine ⟨f, fun s x hx => ?_⟩
  have e := total_iff_no_path (E := fun i j => s ∈ E i j) (hf s x hx)
  rw [e, ← hE, Set.mem_compl_iff, not_not]

theorem byInduction_iff [PolishSpace α] (ha : Separated a) :
    ByInduction a P ↔ AnalyticSet Pᶜ :=
  ⟨fun h => (reflected_iff ha _).mp (h.reflected _ _), byInduction_of_analytic_compl ha⟩

theorem induction_iff_reflection [PolishSpace α] (ha : Separated a) :
    ByInduction a P ↔ Reflected a P :=
  (byInduction_iff ha).trans (reflected_iff ha _).symm

end Hstar.Observation.Completion.StreamOrder
