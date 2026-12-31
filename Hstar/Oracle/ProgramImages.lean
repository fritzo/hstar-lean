module

public import Hstar.Oracle.SmallAction
public import Hstar.Oracle.RelationPrograms
import Hstar.Oracle.CompletedLimits

/-! # Membership as an observation on maps

Map a relation to its box program, and observe the result of any set
operation through its membership table. Both factorization and action
can then be checked with ordinary composition.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
open Hstar.Membership.Relations
variable {α : Type} (A : DataPrograms α) {e r s f g : Rel α} {ok : Rel α → Prop}
local infixr:75 " ⋆ " => mul
local infixr:65 " ◆ " => comp
local notation "b(" x ")" => A.rel A x
local notation "E" => b(rev e)

theorem rel_order : b(r) ≤ b(s) ↔ r ≤ s := A.rel_le _ _ _

theorem rel_mul : b(r ⋆ s) = b(r) ◆ b(s) := (A.rel_comp A A _ _).symm

theorem rel_single : Single r ↔ b(rev r) ◆ b(r) ≤ A.project := by
  rw [single_iff,← A.rel_id,← A.rel_mul,rel_order]

theorem rel_total : Total r ↔ A.project ≤ b(r) ◆ b(rev r) := by
  rw [total_iff,← A.rel_id,← A.rel_mul,rel_order]

theorem rel_mapping :
    Mapping r ↔ b(rev r) ◆ b(r) ≤ A.project ∧ A.project ≤ b(r) ◆ b(rev r) :=
  and_congr (A.rel_single) (A.rel_total)

theorem rel_square : f ⋆ rev e = rev e ⋆ r ↔ b(f) ◆ E = E ◆ b(r) := by
  rw [← A.rel_mul,← A.rel_mul,(A.rel_injective A).eq_iff]

/-- Replacement and separation together are captured by a lifting property. -/
theorem lift_iff (h : Basis e ok) : Images e ok ↔
    ∀ r, ok r → b(rev r) ◆ b(r) ≤ A.project → ∃ f, ok f ∧
      b(rev f) ◆ b(f) ≤ A.project ∧ A.project ≤ b(f) ◆ b(rev f) ∧ b(f) ◆ E = E ◆ b(r) := by
  simp only [← A.rel_single,← A.rel_total,← A.rel_square]
  rw [h.images_iff]
  simp only [Factors,Mapping,and_assoc]

theorem lift_unique (h : Basis e ok) (i : Mapping f) (j : Mapping g)
    (u : b(f) ◆ E = b(g) ◆ E) : b(f) = b(g) := by
  rw [← A.rel_mul,← A.rel_mul,(A.rel_injective A).eq_iff] at u
  rw [h.cancel i j u]

/-- Union and power set are maps on the same representation. -/
theorem union_power (h : Universe e ok) :
    ∃ u p, ok u ∧ ok p ∧ Mapping u ∧ Mapping p ∧
      b(u) ◆ E = E ◆ E ∧ b(p) ◆ E = b(contains (rev e) (rev e)) := by
  obtain ⟨u,_,i,j,k⟩ := h.flatten
  obtain ⟨p,l,m,n⟩ := h.powerMap
  exact ⟨u,p,i,l,j,m,A.rel_square.mp k,by rw [← A.rel_mul,n]⟩

theorem naturality {u} (h : Universe e ok)
    (a : Acts e ok r f) (j : Acts e ok f g) (k : Acts e ok (rev e) u) :
    b(g) ◆ b(u) = b(u) ◆ b(f) := by
  rw [← A.rel_mul,← A.rel_mul,h.natural a j k]

/-- The empty and identity partial maps already preclude a monotone
choice of discrete image representatives. The composite E with the
argument is itself a uniform program for the rows of the image. -/
theorem no_lift_program (h : Universe e ok) :
    ¬ ∃ l, ∀ r, ok r → Single r → ∃ f, Acts e ok r f ∧ app l b(r) = b(f) := by
  rintro ⟨l,k⟩
  have z : ok EmptyRows := transport (h.neg h.any) (by simp [EmptyRows])
  obtain ⟨f,i,a⟩ := k _ z (by intro _ _ _ t; cases t)
  obtain ⟨g,j,c⟩ := k _ h.eq id_map.1
  have le : b(EmptyRows) ≤ b(Eq) := (A.rel_order).mpr (by intro _ _ t; cases t)
  have d := app_mono (le_refl l) le
  rw [a,c,rel_order] at d
  have fg : f = g := by
    apply Hstar.Membership.Relations.same
    intro x y
    refine ⟨d x y,fun v => ?_⟩
    obtain ⟨w,t⟩ := i.2.2.1.2 x
    exact (j.2.2.1.1 _ _ _ (d _ _ t) v) ▸ t
  rw [fg] at i
  have q := h.faithful i j
  obtain ⟨x,_⟩ := h.limit
  exact (show EmptyRows x x from q.symm ▸ (show Eq x x from rfl))

end Hstar.Observation.Completion.DataPrograms
