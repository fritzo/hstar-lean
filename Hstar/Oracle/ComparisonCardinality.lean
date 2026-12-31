module

public import Mathlib.Data.Set.Countable
public import Hstar.Oracle.ExceptionSearch
import Hstar.Oracle.ConditionalCorner
import Mathlib.Tactic.Bound.Init

/-! # An arbitrary comparison for universal success bounds every separated image -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

namespace Cover
variable {X : Set Completion} {R : Completion → Prop}

/-- All parameters, including both sides of the comparison, may be
arbitrary completed programs. -/
def Checks (X : Set Completion) (R : Completion → Prop) :=
  ∃ a b, ∀ f, (∀ x ∈ X, R (f •ₐ x)) ↔ a •ₐ f ≤ b •ₐ f

theorem count_reject {D : Completion → Prop} {α : Type*} {A : Set α} (h : Search X D)
    (exceptions : ∀ x ∈ X, D (exceptionAt X x))
    (sound : ∀ g, (∀ x ∈ X, g •ₐ x = TOP) → ¬ D g)
    (f : Completion → α) (onto : A ⊆ f '' X)
    (dist : ∀ x ∈ X, ∀ y ∈ X, f x ≠ f y → DistinctAt X x y) :
    A.Countable := by
  obtain ⟨p,k,i⟩ := h
  let bad := fun n => {x ∈ X | p n (exceptionAt X x)}
  refine Set.Countable.mono (s₂ := ⋃ n, f '' bad n) ?_ ?_
  · intro a v
    obtain ⟨x,j,rfl⟩ := onto v
    obtain ⟨n,m⟩ := (i _).mp (exceptions x j)
    exact Set.mem_iUnion.mpr ⟨n,x,⟨j,m⟩,rfl⟩
  apply Set.countable_iUnion
  intro n
  apply Set.Subsingleton.countable
  rintro _ ⟨x,⟨j,a⟩,rfl⟩ _ ⟨y,⟨l,c⟩,rfl⟩
  by_contra ne
  refine sound _ ?_ ((i _).mpr ⟨n,k n x j y l a c⟩)
  intro u m
  apply full_at
  by_cases e : f x = f u
  · exact .inr (dist y l u m (fun o => ne (e.trans o.symm)))
  exact .inl (dist x j u m e)

theorem count_image {α : Type*} {A : Set α} (h : Checks X R)
    (t : R TOP) (b : ¬ R BOT)
    (f : Completion → α) (onto : A ⊆ f '' X)
    (dist : ∀ x ∈ X, ∀ y ∈ X, f x ≠ f y → DistinctAt X x y) :
    A.Countable := by
  obtain ⟨a,c,e⟩ := h
  refine count_reject (negative X a c) ?_ ?_ f onto dist
  · intro x j m
    have v := (e _).mpr m x j
    unfold exceptionAt at v
    rw [(silent X x).2] at v
    exact b v
  intro g u n
  exact n ((e _).mp (fun x j => by rw [u x j]; exact t))

end Cover

end Hstar.Observation.Completion.Relabel
