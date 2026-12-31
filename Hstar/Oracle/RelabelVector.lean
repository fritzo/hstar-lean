module

public import Hstar.Oracle.RelabelCode
import Hstar.Oracle.RelabelCountable
import Hstar.Oracle.RelabelTwo

/-! # Natural transformations between finite or countable vectors -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

variable {κ : Type*} {r : (ι → Completion) → κ → Completion}

def Uniform (r : (ι → Completion) → κ → Completion) :=
  ∀ i, Commutes (fun x => r x i) push ∧ Commutes (fun x => r x i) dispatch

theorem selection [Countable ι] :
    Uniform r ↔ ∃ u : κ → ι, ∀ x i, r x i = x (u i) := by
  constructor
  · intro h
    choose u j using fun i => (unpack (h i).1 (h i).2).index
    exact ⟨u,fun x i => j i x⟩
  rintro ⟨u,k⟩ i
  exact ⟨fun x => by simp only [k],fun x => by simp only [k]⟩

theorem all_substitutions {label : ι → Completion} (j : Function.Injective label) :
    Uniform r ↔ ∃! u : κ → ι, ∀ x i, r x i = x (u i) := by
  constructor
  · intro h
    choose u k using fun i => (two j).mp (h i)
    exact ⟨u,fun x i => k i x,fun v l =>
      funext fun i => j ((l label i).symm.trans (k i label))⟩
  rintro ⟨u,k,_⟩ i
  exact (two j).mpr ⟨u i,fun x => k x i⟩

end Hstar.Observation.Completion.Relabel
