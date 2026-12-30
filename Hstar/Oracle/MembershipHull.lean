module

import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Lattice.Fold
public import Hstar.Oracle.MembershipMeaning
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.RelClasses
import Mathlib.Tactic.DeriveCountable

/-! # A countable elementary substructure of an infinite membership graph
-/

public noncomputable section
namespace Hstar.Membership

deriving instance Countable for Formula


variable {α : Type*} {n : ℕ}

private abbrev Input (s : Set α) := Σ n : ℕ, Formula (n + 1) × (Fin n → s)

private def stages (seed : ℕ → α) (f : ∀ k, Formula (k + 1) → (Fin k → α) → α) :
    ℕ → Set α
  | 0 => Set.range seed
  | n + 1 =>
    let s := stages seed f n
    s ∪ Set.range (fun a : Input s => f a.1 a.2.1 (fun i => (a.2.2 i).val))

private theorem hull (seed : ℕ → α) (inj : Function.Injective seed)
    (f : ∀ k, Formula (k + 1) → (Fin k → α) → α) :
    ∃ g : ℕ → α, Function.Injective g ∧
      ∀ k p (v : Fin k → ℕ), f k p (g ∘ v) ∈ Set.range g := by
  let s := stages seed f
  let u := ⋃ n, s n
  have a (n : ℕ) : (s n).Countable := by
    induction n with
    | zero => exact Set.countable_range _
    | succ n ih =>
      have : Countable (s n) := ih.to_subtype
      change (stages seed f (n + 1)).Countable
      rw [stages]
      exact ih.union (Set.countable_range _)
  have : Countable u := (Set.countable_iUnion a).to_subtype
  have : Infinite u :=
    Infinite.of_injective (fun i => (⟨seed i,Set.mem_iUnion.mpr ⟨0,i,rfl⟩⟩ : u))
      fun _ _ h => inj (congrArg Subtype.val h)
  obtain ⟨_⟩ := nonempty_denumerable u
  let e := (Denumerable.eqv u).symm
  have mono : Monotone s := monotone_nat_of_le_succ (fun _ _ j => Or.inl j)
  refine ⟨(fun i => (e i).val),fun _ _ h => e.injective (Subtype.ext h),?_⟩
  intro k p v
  have h (i : Fin k) : ∃ j, (e (v i)).val ∈ s j := Set.mem_iUnion.mp (e (v i)).property
  choose w hw using h
  let j := Finset.univ.sup w
  have b (i : Fin k) : (e (v i)).val ∈ s j := mono (Finset.le_sup (Finset.mem_univ i)) (hw i)
  let z := f k p (fun i => (e (v i)).val)
  have c : z ∈ u :=
    Set.mem_iUnion.mpr ⟨j + 1,Or.inr ⟨⟨k,p,fun i => ⟨_,b i⟩⟩,rfl⟩⟩
  exact ⟨e.symm ⟨z,c⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

private def Closed (r : α → α → Prop) (g : ℕ → α) :=
  ∀ {n : ℕ} (p : Formula (n + 1)) (v : Fin n → ℕ),
    (∃ x, p.trueAt r (Fin.cases x (g ∘ v))) → ∃ i, p.trueAt r (Fin.cases (g i) (g ∘ v))

private theorem lower (r : α → α → Prop) (seed : ℕ → α) (inj : Function.Injective seed) :
    ∃ g : ℕ → α, Function.Injective g ∧ Closed r g := by
  have h (k : ℕ) (p : Formula (k + 1)) (v : Fin k → α) :
      ∃ y, (∃ x, p.trueAt r (Fin.cases x v)) → p.trueAt r (Fin.cases y v) := by
    by_cases i : ∃ x, p.trueAt r (Fin.cases x v)
    · exact ⟨i.choose,fun _ => i.choose_spec⟩
    exact ⟨seed 0,fun j => (i j).elim⟩
  choose f hf using h
  obtain ⟨g,t,c⟩ := hull seed inj f
  refine ⟨g,t,?_⟩
  intro k p v i
  obtain ⟨j,e⟩ := c k p v
  exact ⟨j,e.symm ▸ hf k p (g ∘ v) i⟩

private theorem lift_env (g : ℕ → α) (x : ℕ) (v : Fin n → ℕ) :
    g ∘ Fin.cases x v = Fin.cases (g x) (g ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem preserve {r : α → α → Prop} {g : ℕ → α}
    (i : Function.Injective g) (c : Closed r g) (p : Formula n) (v : Fin n → ℕ) :
    p.trueAt (fun x y => r (g x) (g y)) v ↔ p.trueAt r (g ∘ v) := by
  induction p with
  | eq => exact i.eq_iff.symm
  | mem => rfl
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | ex p ih =>
    simp only [Formula.trueAt,ih,lift_env]
    exact ⟨fun ⟨j,h⟩ => ⟨g j,h⟩,c p v⟩
  | all p ih =>
    simp only [Formula.trueAt,ih,lift_env]
    refine ⟨fun h x => ?_,fun h j => h (g j)⟩
    by_contra k
    obtain ⟨j,z⟩ := c (.neg p) v ⟨x,k⟩
    exact z (h j)

/-- Restrict a structure to the natural numbers without losing any
sentence. The seed need only be an infinite sequence of distinct elements. -/
theorem countable_graph (r : α → α → Prop) (seed : ℕ → α) (inj : Function.Injective seed) :
    ∃ e : ℕ → ℕ → Prop, (WellFounded r → WellFounded e) ∧
      ∀ p, holds e p ↔ holds r p := by
  obtain ⟨g,i,c⟩ := lower r seed inj
  refine ⟨fun x y => r (g x) (g y),fun h => InvImage.wf g h,fun p => ?_⟩
  have d := preserve i c p Fin.elim0
  have h : (g ∘ Fin.elim0 : Fin 0 → α) = Fin.elim0 := by
    funext j
    exact j.elim0
  rw [h] at d
  exact d

end Hstar.Membership
