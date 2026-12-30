module

public import Hstar.Oracle.MembershipRelations

/-! # Generating a relation algebra from membership

Two operations suffice for the logical part. A pointwise Boolean
operation and comparison of rows generate equality by extensionality.
The projections needed by formula compilation follow from unordered
pairs. They need no distinguished pairing functions in the axioms.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop}

/-- The membership table faces from a set to its elements. -/
structure Basis (e : Rel α) (ok : Rel α → Prop) : Prop where
  ext : ∀ a b, (∀ x, e x a ↔ e x b) → a = b
  rows : ok (fun a x => e x a)
  point : ∀ a, ok (fun _ x => a = x)
  nor : ∀ {p q}, ok p → ok q → ok (fun x y => ¬ (p x y ∨ q x y))
  cross : ∀ {p q}, ok p → ok q → ok (fun x y => ∃ z, p x z ∧ q y z)

namespace Basis
variable (h : Basis e ok) {p q : Rel α}
include h

theorem neg (i : ok p) : ok (fun x y => ¬ p x y) :=
  transport (h.nor i i) (by simp)

theorem join (i : ok p) (j : ok q) : ok (fun x y => p x y ∨ q x y) :=
  transport (h.neg (h.nor i j)) (fun _ _ => Classical.not_not)

theorem meet (i : ok p) (j : ok q) : ok (fun x y => p x y ∧ q x y) :=
  transport (h.nor (h.neg i) (h.neg j)) (by simp)

theorem eq : ok (@Eq α) := by
  apply transport (h.nor (h.cross h.rows (h.neg h.rows)) (h.cross (h.neg h.rows) h.rows))
  intro x y
  constructor
  · intro k
    apply h.ext
    exact fun z => ⟨fun i => Classical.byContradiction fun j => k (.inl ⟨z,i,j⟩),
      fun j => Classical.byContradiction fun i => k (.inr ⟨z,i,j⟩)⟩
  rintro rfl (⟨_,i,j⟩|⟨_,j,i⟩) <;> exact j i

theorem converse (i : ok p) : ok (fun x y => p y x) :=
  transport (h.cross h.eq i) (by simp)

theorem comp (i : ok p) (j : ok q) : ok (fun x y => ∃ z, p x z ∧ q z y) :=
  h.cross i (h.converse j)

theorem any : ok (fun _ _ => True) :=
  transport (h.join h.eq (h.neg h.eq)) fun _ _ => iff_true_intro (Classical.em _)

theorem dom (i : ok p) : ok (fun x _ => ∃ y, p x y) :=
  transport (h.cross i h.any) (by simp)

/-- Keep singleton rows, sending all other inputs to a default point. -/
theorem complete (i : ok p) (d : α) :
    ∃ f, ok (Graph f) ∧ ∀ x y, (∀ z, p x z ↔ z = y) → f x = y := by
  classical
  let good := fun x y => p x y ∧ ¬ ∃ z, p x z ∧ z ≠ y
  have j : ok good := h.meet i (h.neg (h.comp i (h.neg h.eq)))
  have single {x y z} (a : good x y) (b : good x z) : y = z :=
    Classical.byContradiction fun k => b.2 ⟨y,a.1,k⟩
  let f := fun x => if t : ∃ y, good x y then t.choose else d
  refine ⟨f,transport (h.join j (h.meet (h.neg (h.dom j)) (h.point d))) ?_,?_⟩
  · intro x y
    change good x y ∨ ¬ (∃ z, good x z) ∧ d = y ↔ f x = y
    unfold f
    split
    · rename_i t
      exact ⟨fun k => single t.choose_spec (k.resolve_right fun a => a.1 t),
        fun e => .inl (e ▸ t.choose_spec)⟩
    rename_i t
    exact ⟨fun k => (k.resolve_left fun a => t ⟨_,a⟩).2,fun e => .inr ⟨t,e⟩⟩
  intro x y k
  have a : good x y := ⟨(k y).mpr rfl,by rintro ⟨z,b,c⟩; exact c ((k z).mp b)⟩
  have t : ∃ z, good x z := ⟨_,a⟩
  exact (dite_eq_left t).trans (single t.choose_spec a)

def Pairs (e : Rel α) := ∀ x y, ∃ a, ∀ u, e u a ↔ u = x ∨ u = y

/-- At {{x},{x,y}}, the first field is in every member. The second
is any remaining element of the union, defaulting to the first. -/
theorem closed (a : Pairs e) (d : α) : Closed e ok := by
  refine ⟨h.eq,h.converse h.rows,h.point,h.neg,h.meet,h.converse,h.comp,?_⟩
  let L := fun z x => ¬ ∃ w, e w z ∧ ¬ e x w
  let R := fun z x => (∃ w, e w z ∧ e x w) ∧ ¬ L z x
  have hl : ok L := h.neg (h.comp h.rows (h.neg h.rows))
  have hr : ok R := h.meet (h.comp h.rows h.rows) (h.neg hl)
  obtain ⟨l,i,il⟩ := h.complete hl d
  obtain ⟨r,j,jr⟩ := h.complete (h.join hr (h.meet hl (h.neg (h.dom hr)))) d
  refine ⟨l,r,i,j,fun x y => ?_⟩
  obtain ⟨s,hs⟩ := a x x
  obtain ⟨t,ht⟩ := a x y
  obtain ⟨z,hz⟩ := a s t
  have left (u) : L z u ↔ u = x := by
    constructor
    · intro k
      exact or_self_iff.mp ((hs u).mp (Classical.byContradiction fun n => k ⟨s,(hz s).mpr (.inl rfl),n⟩))
    rintro rfl ⟨w,m,n⟩
    rcases (hz w).mp m with rfl|rfl
    · exact n ((hs _).mpr (.inl rfl))
    exact n ((ht _).mpr (.inl rfl))
  have right (u) : R z u ↔ u = y ∧ u ≠ x := by
    unfold R
    rw [left]
    constructor
    · rintro ⟨⟨w,m,n⟩,k⟩
      rcases (hz w).mp m with rfl|rfl
      · exact (k (or_self_iff.mp ((hs _).mp n))).elim
      exact ⟨((ht _).mp n).resolve_left k,k⟩
    rintro ⟨rfl,k⟩
    exact ⟨⟨t,(hz _).mpr (.inr rfl),(ht _).mpr (.inr rfl)⟩,k⟩
  refine ⟨z,il _ _ left,jr _ _ fun u => ?_⟩
  simp only [right,left,exists_eq_left]
  by_cases m : y = x
  · simp [m]
  exact ⟨fun k => k.elim And.left (fun v => (v.2 m).elim),by rintro rfl; exact .inl ⟨rfl,m⟩⟩
end Basis
end Hstar.Membership.Relations
