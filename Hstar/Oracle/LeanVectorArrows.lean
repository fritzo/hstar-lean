module

public import Hstar.Oracle.LeanVectorValues
public import Hstar.Oracle.FamilyMaps
public import Hstar.Oracle.PresentedVectors

/-! # Full dependent typing, equality reflection and finite map programs on Lean vectors -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k

universe u v
variable {α : Type u} {β : Type v} {e : α → Completion} {d : β → Completion}

abbrev Arrow (α : Type u) (β : Type v) := (n : ℕ) → Vector α n → Vector β n

def Runs (e : α → Completion) (d : β → Completion) (f : Completion) (F : Arrow α β) :=
  ∀ n (x : Vector α n), f •ₐ size n •ₐ name e x = name d (F n x)

def mapType (p : Presentation (Set.range e)) (q : Equation (Set.range d)) :=
  pi numbers (familyArrow (vec p) (vectorGuard q))

theorem checked (p : Presentation (Set.range e)) (q : Equation (Set.range d)) (f : Completion) :
    value (mapType p q).left •ₐ f = value (mapType p q).right •ₐ f ↔ ∃ F, Runs e d f F := by
  rw [← (mapType p q).atPoint]
  constructor
  · intro h
    have v (n) (x : Vector α n) : ∃ y : Vector β n, f •ₐ size n •ₐ name e x = name d y := by
      have k : Set.MapsTo (app (f •ₐ size n)) (vectors (Set.range e) (size n))
          (vectors (Set.range d) (size n)) := h _ ((sizes _).mpr ⟨n,rfl⟩)
      rw [image,image] at k
      obtain ⟨y,i⟩ := k (Set.mem_range_self x)
      exact ⟨y,i.symm⟩
    choose F j using v
    exact ⟨F,j⟩
  rintro ⟨F,h⟩ x j
  obtain ⟨n,rfl⟩ := (sizes _).mp j
  change Set.MapsTo _ _ _
  rw [image,image]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,(h n v).symm⟩

def observe (p : Presentation (Set.range e)) := nested numbers.observer (vec p).observer

theorem reflect (p : Presentation (Set.range e)) (i : Function.Injective d)
    {f g : Completion} {F G : Arrow α β} (a : Runs e d f F) (b : Runs e d g G) :
    value (observe p) •ₐ f = value (observe p) •ₐ g ↔ F = G := by
  rw [observe,nested_eq numbers (vec p)]
  constructor
  · intro k
    funext n x
    apply faithful i
    have m := k _ ((sizes _).mpr ⟨n,rfl⟩)
    rw [image] at m
    exact (a n x).symm.trans ((m _ ⟨x,rfl⟩).trans (b n x))
  rintro rfl t j
  obtain ⟨n,rfl⟩ := (sizes _).mp j
  rw [image]
  rintro _ ⟨x,rfl⟩
  exact (a n x).trans (b n x).symm

theorem map_vector {f : Term} {F : α → β} (i : ∀ a, value f •ₐ e a = d (F a)) :
    Runs e d (value (K ▹ map f)) (fun _ => Vector.map F) := by
  intro n x
  rw [value_app,vk,name,map_at,name,Vector.toList_map,List.map_map,List.map_map]
  exact congrArg encode (List.map_inj_left.mpr fun a _ => i a)

end Hstar.Observation.Completion.ScottData.LeanVec
