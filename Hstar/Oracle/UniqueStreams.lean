module

import Hstar.Oracle.AnalyticPaths
import Hstar.Oracle.OpenGraph
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteProjection
public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.StreamReflection
public import Hstar.Oracle.UniqueSeed
import Hstar.Oracle.UniqueGraph
import Hstar.Oracle.UniqueQuery

/-! # Uniqueness captures precisely the coanalytic stream predicates
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
local notation "K" => embed (Algebra.denote Term.k)

open Kernel Reflection MeasureTheory DataTerms Generation
local notation "B" => embed (Algebra.denote Term.b)

private def numbers : PredicateSpace ℕ :=
  ⟨fun i => embed (PartrecCompiler.num i),project,⟨extent_project,project_order⟩,
    fun X => ⟨_,extent_repr X⟩⟩

private theorem op_numbers (f : Completion) : numbers.op numbers f = operator f := by
  ext X i
  have e : numbers.name X = reprSet X := by
    have k := numbers.name_read (reprSet X)
    change numbers.name (extent (reprSet X)) = app project (reprSet X) at k
    rw [extent_repr,← repr_extent,extent_repr] at k
    exact k
  change i ∈ extent (app f (numbers.name X)) ↔ _
  rw [e]
  rfl

variable {α : Type} (a : α → Completion) (P : Set (ℕ → α))

def ByUnique (U : Completion → Prop) :=
  ∃ f, ∀ s x, Names a s x → (s ∈ P ↔ U (app f x))

variable {a P}

theorem ByUnique.reflected {U : Completion → Prop} (h : ByUnique a P U)
    {t : Term} (e : ∀ f, NoRoot (app (value t) f) ↔ U f) : Reflected a P := by
  obtain ⟨f,hf⟩ := h
  refine ⟨comp (value t) f,fun s x hx => ?_⟩
  rw [comp_apply,e,hf s x hx]

variable [TopologicalSpace α] [DiscreteTopology α]

/-- One family witnesses both versions of uniqueness on every name of the stream. -/
theorem unique_family (ha : Separated a) (h : AnalyticSet Pᶜ) :
    ∃ f, ∀ s x, Names a s x →
      (s ∈ P ↔ UniqueFix (app f x)) ∧ (s ∈ P ↔ Seeded (app f x)) := by
  obtain ⟨E,ho,hE⟩ := analytic_paths h
  obtain ⟨f,hf⟩ := graph_operator ha E ho
  let n := comp (app B project) (Orbit.shift project)
  refine ⟨comp n f,fun s x hx => ?_⟩
  have b : numbers.Box numbers (app f x) (fun i j => s ∈ E i j) := by
    intro X i
    rw [op_numbers]
    exact hf _ _ hx _ _
  have k : app (comp n f) x =
      numbers.projection.norm numbers.projection (app f x) := by
    unfold n
    rw [comp_apply,comp_apply,Orbit.shift,tran_apply]
    rfl
  rw [k,b.unique_iff,b.seeded_iff,numbers.total_iff,op_numbers]
  have e := total_iff_no_path (E := fun i j => s ∈ E i j) (hf s x hx)
  rw [e,← hE,Set.mem_compl_iff,not_not]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable [PolishSpace α]

theorem byUnique_iff (ha : Separated a) :
    ByUnique a P UniqueFix ↔ AnalyticSet Pᶜ := by
  refine ⟨fun h => (reflected_iff ha P).mp (h.reflected UniqueFix.noRoot),fun h => ?_⟩
  obtain ⟨f,hf⟩ := unique_family ha h
  exact ⟨f,fun s x hx => (hf s x hx).1⟩

theorem bySeeded_iff (ha : Separated a) :
    ByUnique a P Seeded ↔ AnalyticSet Pᶜ := by
  refine ⟨fun h => (reflected_iff ha P).mp (h.reflected UniqueFix.noRoot_seed),fun h => ?_⟩
  obtain ⟨f,hf⟩ := unique_family ha h
  exact ⟨f,fun s x hx => (hf s x hx).2⟩

/-- Neither sign of the property can be replaced by a uniform order test. -/
def BeyondOrder (U : Completion → Prop) :=
  (¬ ∃ f g, ∀ e, U e ↔ app f e ≤ app g e) ∧
  (¬ ∃ f g, ∀ e, (¬ U e) ↔ app f e ≤ app g e)

private theorem beyond_order {U : Completion → Prop} (h : ∀ Q, Reflected bit Q → ByUnique bit Q U) :
    BeyondOrder U := by
  constructor
  · rintro ⟨f,g,t⟩
    obtain ⟨l,r,lr⟩ := recurring_expresses
    have k : Reflected bit recurringᶜ := by
      refine ⟨comp K (Shallow.Basis.concrete.push (l ⊔ r) r),fun s x hx => ?_⟩
      rw [reflect_not_le,Set.mem_compl_iff,lr _ _ hx]
    obtain ⟨p,hp⟩ := h _ k
    apply finite_not_expresses
    refine ⟨comp f p,comp g p,fun s x hx => ?_⟩
    rw [comp_apply,comp_apply,← t,hp _ _ hx]
  rintro ⟨f,g,t⟩
  obtain ⟨p,hp⟩ := h _ ((reflected_iff_solvable_compl _ _).mpr finite_solvable)
  apply finite_not_expresses
  refine ⟨comp f p,comp g p,fun s x hx => ?_⟩
  rw [comp_apply,comp_apply,← t,Set.mem_compl_iff,hp _ _ hx]

theorem unique_beyond_order : BeyondOrder UniqueFix := beyond_order fun Q =>
  (byUnique_iff bit_separated).mpr ∘ (reflected_iff bit_separated Q).mp

theorem seeded_beyond_order : BeyondOrder Seeded := beyond_order fun Q =>
  (bySeeded_iff bit_separated).mpr ∘ (reflected_iff bit_separated Q).mp

end Hstar.Observation.Completion.StreamOrder
