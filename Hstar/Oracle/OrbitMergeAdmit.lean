module

public import Hstar.Oracle.MixedRules

/-! # Checking a proposed shortcut by replay of all its instances
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
variable {r s : List Rule} {p : Fact}

def Admits (r : List Rule) (c : Rule) :=
  ∀ σ : ℕ → Term, (∀ q ∈ c.inputs, Derives r (instanceAt σ q)) →
    Derives r (instanceAt σ c.output)

theorem admit_member {c : Rule} (i : c ∈ r) : Admits r c :=
  fun σ j => .fire i σ j

theorem replay (m : ∀ c ∈ s, Admits r c) (i : Derives s p) : Derives r p := by
  induction i with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | convert _ _ h j => exact .convert h j
  | fire e σ _ h => exact m _ e σ h

theorem append_iff (m : ∀ c ∈ s, Admits r c) :
    Derives (s ++ r) p ↔ Derives r p := by
  refine ⟨replay ?_,fun i => i.weaken (fun _ h => List.mem_append_right _ h)⟩
  intro c i
  exact (List.mem_append.mp i).elim (m c) admit_member

end Mixed

end Hstar.Observation.Completion.Reflection
