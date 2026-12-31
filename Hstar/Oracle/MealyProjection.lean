module

public import Hstar.Oracle.MealyCompile
import Hstar.Oracle.MealyCanonical

/-! # A projection onto causal operations using functions as states -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy

def Preserves (f : Word → Word) := ∀ u, (f u).length = u.length

variable {f : Word → Word}

theorem Preserves.tail (h : Preserves f) (u : Word) : Preserves (residual f u) := by
  intro v
  simp [residual,h _]

def online : Machine (Word → Word) where
  step f b := residual f [b]
  out f b := (f [b]).headD false

def project (f : Word → Word) := online.run f

theorem project_causal (f) : Causal (project f) := online.causal _

theorem project_iff : project f = f ↔ Causal f := by
  constructor
  · intro e
    exact e ▸ project_causal f
  intro h
  funext l
  induction l generalizing f with
  | nil =>
    exact (List.eq_nil_of_length_eq_zero (h.1 [])).symm
  | cons b l ih =>
    change (f [b]).headD false :: project (residual f [b]) l = _
    rw [ih (residual_causal h [b]), first h b l]

theorem idempotent (f) : project (project f) = project f :=
  project_iff.mpr (project_causal f)

def flatten (F : Arrow Bool Bool) (l : Word) :=
  (F l.length ⟨l.toArray,List.size_toArray⟩).toList

theorem flatten_length (F : Arrow Bool Bool) : Preserves (flatten F) :=
  fun _ => Vector.length_toList

theorem flatten_arrow (h : Causal f) : flatten (asArrow f h) = f := by
  funext l
  simp [flatten,asArrow]

theorem flatten_injective : Function.Injective flatten := by
  intro F G h
  funext n v
  apply Vector.toList_inj.mp
  have k := congrFun h v.toList
  unfold flatten at k
  generalize e : v.toList = l at k
  have z : l.length = n := e ▸ Vector.length_toList
  subst n
  have i : (⟨l.toArray,List.size_toArray⟩ : Vector Bool l.length) = v :=
    Vector.toList_inj.mp (by simp [e])
  rw [i] at k
  exact k

def restrict (F : Arrow Bool Bool) := asArrow _ (project_causal (flatten F))

theorem restrict_iff (F : Arrow Bool Bool) : restrict F = F ↔ Causal (flatten F) := by
  rw [← flatten_injective.eq_iff,restrict,flatten_arrow,project_iff]

theorem restrict_twice (F : Arrow Bool Bool) : restrict (restrict F) = restrict F := by
  rw [restrict_iff,restrict,flatten_arrow]
  exact project_causal _

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
