module

public import Hstar.Oracle.LeanVectorValues
public import Hstar.Oracle.ListCasesByLength
public import Hstar.Oracle.PresentedVectors

/-! # All length-indexed Lean vectors up to agreement on length inputs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app

universe u
variable {α : Type u} {e : α → Completion}
abbrev Values (α : Type u) := (n : ℕ) → Vector α n

def Writes (e : α → Completion) (f : Completion) (F : Values α) :=
  ∀ n, f •ₐ size n = name e (F n)

theorem writes_iff (e : α → Completion) (f : Completion) :
    f ∈ sections lengths (vectors (Set.range e)) ↔ ∃ F, Writes e f F := by
  constructor
  · intro h
    have v (n) : ∃ x : Vector α n, f •ₐ size n = name e x := by
      have k := h (size n) ((sizes _).mpr ⟨n,rfl⟩)
      rw [image] at k
      obtain ⟨x,b⟩ := k
      exact ⟨x,b.symm⟩
    exact Classical.axiomOfChoice v
  rintro ⟨F,h⟩ x k
  obtain ⟨n,rfl⟩ := (sizes _).mp k
  rw [image]
  exact ⟨_,(h n).symm⟩

def expand (e : α → Completion) (F : Values α) :=
  lookup fun n => name e (F n)

theorem full (e : α → Completion) (F : Values α) : Writes e (expand e F) F := by
  intro n
  rw [expand,size,lookup_at,List.length_replicate]

theorem exact (p : Equation (Set.range e)) (f : Completion) :
    value (bySize p).left •ₐ f = value (bySize p).right •ₐ f ↔ ∃ F, Writes e f F := by
  rw [← (bySize p).atPoint,writes_iff]

theorem agrees {f g : Completion} {F G : Values α} (i : Function.Injective e)
    (a : Writes e f F) (b : Writes e g G) :
    value numbers.observer •ₐ f = value numbers.observer •ₐ g ↔ F = G := by
  rw [numbers.observes.eq]
  constructor
  · intro h
    funext n
    apply faithful i
    exact (a n).symm.trans ((h _ ((sizes _).mpr ⟨n,rfl⟩)).trans (b n))
  rintro rfl x j
  obtain ⟨n,rfl⟩ := (sizes _).mp j
  exact (a n).trans (b n).symm

end Hstar.Observation.Completion.ScottData.LeanVec
