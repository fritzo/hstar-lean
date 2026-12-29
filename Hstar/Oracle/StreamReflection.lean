module

public import Hstar.Oracle.EquationReflection
import Hstar.Oracle.FiniteProjection
import Hstar.Oracle.HornFamilies
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamWitness
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Hstar.Oracle.StreamAnalytic

/-! # Reflection by excluding equation solutions

One unary judgment on a program with a free parameter captures precisely
coanalytic stream properties. Neither this judgment nor its complement
reduces uniformly to comparison in the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Reflection MeasureTheory
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

variable {α : Type} (a : α → Completion)

def Reflected (P : Set (ℕ → α)) :=
  ∃ q, ∀ s x, Names a s x → (s ∈ P ↔ NoRoot (app q x))

theorem reflected_iff_solvable_compl (P : Set (ℕ → α)) :
    Reflected a P ↔ Solvable a Pᶜ := by
  constructor
  · rintro ⟨q,h⟩
    let u := app (app S (comp q concrete.hd)) concrete.tl
    refine ⟨comp concrete.hd u, comp concrete.tl u, fun s x hx => ?_⟩
    simp only [Set.mem_compl_iff, h s x hx, NoRoot, not_forall, not_not, u,
      comp_apply, subs_apply, hd_pair, tl_pair]
  rintro ⟨f,g,h⟩
  refine ⟨app Horn.curryConsumer (concrete.push f g), fun s x hx => ?_⟩
  have he := not_congr (h s x hx)
  simpa only [Set.mem_compl_iff, not_not, not_exists, NoRoot, Horn.curry_at,
    push_at, hd_pair, tl_pair] using he

theorem reflected_iff [TopologicalSpace α] [DiscreteTopology α] [PolishSpace α]
    {a : α → Completion} (ha : Separated a) (P : Set (ℕ → α)) :
    Reflected a P ↔ AnalyticSet Pᶜ :=
  (reflected_iff_solvable_compl _ _).trans (solvable_iff ha)

/-- The complement of an inequality already uses a constant equation. -/
theorem reflect_not_le (f g x : Completion) :
    NoRoot (app (comp K (concrete.push (f ⊔ g) g)) x) ↔ ¬ app f x ≤ app g x := by
  simp only [NoRoot, comp_apply, push_at, k_apply, hd_pair, tl_pair, sup_app,
    ne_eq, sup_eq_right, forall_const]

theorem noRoot_not_order :
    ¬ ∃ f g, ∀ e, NoRoot e ↔ app f e ≤ app g e := by
  rintro ⟨f,g,h⟩
  let q := comp K (concrete.push (allTails ⊔ positiveTails) positiveTails)
  apply finite_not_expresses
  refine ⟨comp f q, comp g q, fun s x hx => ?_⟩
  rw [comp_apply f q, comp_apply g q, ← h, reflect_not_le, Set.mem_compl_iff, recurring_iff hx]

theorem hasRoot_not_order :
    ¬ ∃ f g, ∀ e, (¬ NoRoot e) ↔ app f e ≤ app g e := by
  rintro ⟨f,g,h⟩
  have r := (reflected_iff_solvable_compl bit recurring).mpr finite_solvable
  obtain ⟨q,hq⟩ := r
  apply finite_not_expresses
  refine ⟨comp f q, comp g q, fun s x hx => ?_⟩
  rw [comp_apply f q, comp_apply g q, ← h, Set.mem_compl_iff, hq s x hx]

end Hstar.Observation.Completion.StreamOrder
