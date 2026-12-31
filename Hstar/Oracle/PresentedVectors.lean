module

public import Hstar.Oracle.UniformPower
public import Hstar.Oracle.PresentedPairs

/-! # Length-indexed vectors form a uniformly presented family -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local notation "K" => Term.k

variable {X : Set Completion}

theorem vector_iff {n : ℕ} {t : Completion} :
    t ∈ vectors X (size n) ↔
      ∃ xs, (∀ a ∈ xs, a ∈ X) ∧ xs.length = n ∧ t = encode xs := by
  constructor
  · rintro ⟨⟨xs,h,rfl⟩,e⟩
    rw [count_at] at e
    exact ⟨xs,h,unique_size e,rfl⟩
  rintro ⟨xs,h,rfl,rfl⟩
  exact ⟨⟨xs,h,rfl⟩,count_at xs⟩

theorem built (X : Set Completion) (n : ℕ) :
    vectors X (size n) = after X (value cons) (value K) n := by
  induction n with
  | zero =>
    ext t
    simp [vector_iff,after,encode]
  | succ n ih =>
    ext t
    rw [vector_iff,after,← ih]
    constructor
    · rintro ⟨xs,h,k,rfl⟩
      cases xs with
      | nil => simp at k
      | cons a xs =>
        rw [List.forall_mem_cons] at h
        exact ⟨a,h.1,_,vector_iff.mpr ⟨xs,h.2,Nat.succ.inj k,rfl⟩,rfl⟩
    rintro ⟨a,h,u,k,rfl⟩
    obtain ⟨xs,hx,v,rfl⟩ := vector_iff.mp k
    exact ⟨a :: xs,List.forall_mem_cons.mpr ⟨h,hx⟩,congrArg Nat.succ v,rfl⟩

def vec (p : Presentation X) : Family lengths (vectors X) where
  toGuards := vectorGuard p.toEquation
  observer := power p.observer cons K
  observes := by
    intro n j
    obtain ⟨m,rfl⟩ := (sizes _).mp j
    rw [built]
    exact uniform p.observes _ _ _

def packed (p : Presentation X) : Presentation (pairs lengths (vectors X)) :=
  sigma numbers (vec p)

def bySize (p : Equation X) : Equation (sections lengths (vectors X)) :=
  pi numbers (vectorGuard p)

end Hstar.Observation.Completion.ScottData
