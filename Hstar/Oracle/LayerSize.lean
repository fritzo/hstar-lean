module

public import Hstar.Oracle.LayerShape
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Prod

/-! # An infinite tree carrier requires both a base and a recursive field
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer

namespace Shape

theorem based_of_mem (a : Shape) {x : Completion} (h : x ∈ a.layer ∅) : a.based := by
  induction a generalizing x with
  | atom => rfl
  | slot => exact (Set.notMem_empty _ h).elim
  | either a b l r =>
    rw [based,Bool.or_eq_true]
    rcases h with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · exact Or.inl (l hy)
    exact Or.inr (r hy)
  | both a b l r =>
    obtain ⟨_,u,_,v,rfl⟩ := h
    exact Bool.and_eq_true _ _ |>.mpr ⟨l u,r v⟩

theorem layer_finite (a : Shape) (h : ¬ a.recursive) (D : Set Completion) :
    (a.layer D).Finite := by
  induction a with
  | atom => exact Set.finite_singleton _
  | slot => exact (h rfl).elim
  | either a b l r =>
    rw [recursive,Bool.or_eq_true,not_or] at h
    exact ((l h.1).image _).union ((r h.2).image _)
  | both a b l r =>
    rw [recursive,Bool.or_eq_true,not_or] at h
    let _ := (l h.1).fintype
    let _ := (r h.2).fintype
    apply (Set.finite_range (fun t : a.layer D × b.layer D => pair t.1.val t.2.val)).subset
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),rfl⟩

theorem necessary {a : Shape} {f : Completion} (h : (carrier a.layer f).Infinite) :
    a.based ∧ a.recursive := by
  have g := generated a.regular.mono f
  constructor
  · by_contra b
    apply h
    apply Set.finite_empty.subset
    apply g.least
    rintro _ ⟨x,hx,rfl⟩
    exact (b (a.based_of_mem hx)).elim
  by_contra b
  exact h (((a.layer_finite b _).image _).subset (g.unfold a.regular).ge)

end Shape

end Hstar.Observation.Completion.Generation.Layer
