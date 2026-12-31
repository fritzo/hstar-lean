module

public import Hstar.Oracle.MealyProjection
import Hstar.Oracle.MealyCanonical

/-! # Projecting after precomposition by a causal operation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy

variable {f g : Word → Word}

theorem residual_comp (h : Causal g) (f : Word → Word) (u : Word) :
    residual (f ∘ g) u = residual f (g u) ∘ residual g u := by
  funext v
  rw [Function.comp_apply,residual,residual,Function.comp_apply,h.2 u v,h.1]

theorem project_comp (h : Causal g) (f : Word → Word) :
    project (f ∘ g) = project f ∘ g := by
  funext l
  induction l generalizing f g with
  | nil =>
    have k := List.eq_nil_of_length_eq_zero (h.1 [])
    rw [Function.comp_apply,k]
    rfl
  | cons b l ih =>
    have e : g [b] = [(g [b]).headD false] := by
      have j := h.1 [b]
      cases p : g [b] with
      | nil => simp [p] at j
      | cons a xs =>
        have z : xs = [] := by simpa [p] using j
        rw [z]
        rfl
    change (f (g [b])).headD false :: project (residual (f ∘ g) [b]) l = project f (g (b :: l))
    rw [residual_comp h,ih (residual_causal h [b]),Function.comp_apply,first h b l]
    conv => lhs; rw [e]
    rfl

def compose (F G : Arrow Bool Bool) : Arrow Bool Bool := fun n x => F n (G n x)

theorem flatten_comp (F G : Arrow Bool Bool) : flatten (compose F G) = flatten F ∘ flatten G := by
  funext l
  let x : Vector Bool l.length := G _ ⟨l.toArray,List.size_toArray⟩
  change (F _ x).toList = flatten F x.toList
  have u (n) (v : Vector Bool n) : (F n v).toList = flatten F v.toList := by
    unfold flatten
    generalize e : v.toList = w
    have z : w.length = n := e ▸ Vector.length_toList
    subst n
    have i : (⟨w.toArray,List.size_toArray⟩ : Vector Bool w.length) = v :=
      Vector.toList_inj.mp (by simp [e])
    rw [i]
  exact u _ x

theorem fusion (F G : Arrow Bool Bool) (h : Causal (flatten G)) :
    restrict (compose F G) = compose (restrict F) G := by
  apply flatten_injective
  rw [restrict,restrict,flatten_arrow,flatten_comp,flatten_comp,flatten_arrow,project_comp h]

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
