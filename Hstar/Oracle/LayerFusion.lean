module

public import Hstar.Oracle.LayerFold
import Hstar.Oracle.CompletedOrder

/-! # Transport and fusion without global equations or strictness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "L" => embed (Algebra.denote Term.inl)

namespace Shape
variable {a : Shape} {p q x : Completion} {D E : Set Completion}

theorem map_mem (h : ∀ y ∈ D, app p y ∈ E) (hx : x ∈ a.layer D) :
    app (a.map p) x ∈ a.layer E := by
  induction a generalizing x with
  | atom => rw [map_atom,identity_apply]; exact hx
  | slot => rw [map_slot]; exact h _ hx
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app L u) ∈ _
      rw [map_left]
      exact Or.inl ⟨_,l m,rfl⟩
    rw [map_right]
    exact Or.inr ⟨_,r n,rfl⟩
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both]
    exact ⟨_,l m,_,r n,rfl⟩

theorem map_comp (p q : Completion) (hx : x ∈ a.layer D) :
    app (a.map (comp p q)) x = app (a.map p) (app (a.map q) x) := by
  induction a generalizing x with
  | atom => simp only [map_atom,identity_apply]
  | slot => rw [map_slot,map_slot,map_slot,comp_apply]
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app L u) = app _ (app _ (app L u))
      rw [map_left,map_left,map_left,l m]
    rw [map_right,map_right,map_right,r n]
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both,map_both,map_both,l m,r n]

namespace Checks
variable {f dec : Term} {b c : Completion} (h : a.Checks f dec)
include h

theorem fold_mem (hc : ∀ y ∈ a.layer E, app b y ∈ E) (hx : x ∈ a.data f) :
    app (a.fold dec b) x ∈ E := by
  let X := {x ∈ a.data f | app (a.fold dec b) x ∈ E}
  have g := generated a.regular.mono (DataTerms.value f)
  suffices ∀ y ∈ a.layer X, app (DataTerms.value f) y ∈ X by
    have s : app (DataTerms.value f) '' a.layer X ⊆ X := by
      rintro _ ⟨y,m,rfl⟩
      exact this y m
    exact (g.least X s hx).2
  intro y hy
  have m := a.regular.mono (show X ⊆ a.data f from fun _ v => v.1) hy
  refine ⟨g.closed ⟨_,m,rfl⟩,?_⟩
  rw [h.computation m]
  exact hc _ (map_mem (fun _ v => v.2) hy)

theorem agree (p q : Completion) :
    app (a.restrictTo f) p = app (a.restrictTo f) q ↔
      ∀ x ∈ a.data f, app p x = app q x := by
  refine ⟨fun e y m => le_antisymm ((h.comparison ..).mp e.le y m)
    ((h.comparison ..).mp e.ge y m),fun e => ?_⟩
  exact le_antisymm ((h.comparison ..).mpr fun y m => (e y m).le)
    ((h.comparison ..).mpr fun y m => (e y m).ge)

/-- Only generated intermediate results have to satisfy the fusion law. -/
theorem fusion_on (hc : ∀ y ∈ a.layer E, app b y ∈ E)
    (law : ∀ y ∈ a.layer E, app p (app b y) = app c (app (a.map p) y)) :
    app (a.restrictTo f) (comp p (a.fold dec b)) = app (a.restrictTo f) (a.fold dec c) := by
  apply h.unique
  apply (h.agree ..).mpr
  intro y hy
  have g := generated a.regular.mono (DataTerms.value f)
  obtain ⟨z,n,rfl⟩ := (g.unfold a.regular).ge hy
  rw [body_at,(check_iff ..).mp h _ n,map_comp _ _ n,comp_apply,h.computation n]
  exact (law _ (map_mem (fun _ m => h.fold_mem hc m) n)).symm

theorem fusion (law : comp p b = comp c (a.map p)) :
    app (a.restrictTo f) (comp p (a.fold dec b)) = app (a.restrictTo f) (a.fold dec c) := by
  apply h.fusion_on (E := Set.univ) (fun _ _ => trivial)
  intro y _
  rw [← comp_apply,law,comp_apply]

end Checks
end Shape

end Hstar.Observation.Completion.Generation.Layer
