module

public import Hstar.Oracle.LevelRestriction

/-! # The predicates of one level as sets of the next

The relevant power set is the one computed in the ambient model.
There is no assumption that this model contains every external subset.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {U V : α}

/-- Named unary predicates, presented as tables independent of the second field. -/
abbrev Predicates (e : Rel α) (ok : Rel α → Prop) (U : α) :=
  {p : Part e U → Prop // Restricted e ok U (fun x _ => p x)}

abbrev Subsets (e : Rel α) (U V : α) :=
  {a : α // e a V ∧ ∀ x, e x a → e x U}

namespace Cover
variable (s : Cover e ok V) (h : SelectionLaws e ok) (i : e U V)
include s h i

theorem diagonal {p} (j : ok p) :
    ∃ a, e a V ∧ ∀ x, e x a ↔ e x U ∧ p x x := by
  obtain ⟨a,k⟩ := h.universeOf.maps (h.meet h.eq j)
    (fun _ _ _ u v => u.1.symm.trans v.1) U
  have l (x) : e x a ↔ e x U ∧ p x x := by
    refine (k x).trans ⟨?_,fun m => ⟨x,m.1,rfl,m.2⟩⟩
    rintro ⟨_,m,rfl,n⟩
    exact ⟨m,n⟩
  exact ⟨a,s.down h.universeOf i (fun x t => ((l x).mp t).1),l⟩

theorem represent (p : Predicates e ok U) :
    ∃ a : Subsets e U V, ∀ x : Part e U, e x.val a.val ↔ p.val x := by
  obtain ⟨q,j,k⟩ := p.property
  obtain ⟨a,m,l⟩ := s.diagonal h i j
  refine ⟨⟨a,m,fun x t => ((l x).mp t).1⟩,fun x => (l _).trans ?_⟩
  exact (and_iff_right x.property).trans (iff_of_eq (congrFun (congrFun k x) x))

omit s i in
theorem unique {a b : Subsets e U V} (j : ∀ x : Part e U, e x.val a.val ↔ e x.val b.val) :
    a = b := by
  apply Subtype.ext
  apply h.ext
  intro x
  exact ⟨fun k => (j ⟨x,a.property.2 x k⟩).mp k,fun k => (j ⟨x,b.property.2 x k⟩).mpr k⟩

noncomputable def correspondence : Predicates e ok U ≃ Subsets e U V where
  toFun p := (s.represent h i p).choose
  invFun a := ⟨fun x => e x.val a.val,funProof a⟩
  left_inv p := Subtype.ext (funext fun x => propext ((s.represent h i p).choose_spec x))
  right_inv a := unique h ((s.represent h i _).choose_spec)
where
  funProof (a : Subsets e U V) :
      Restricted e ok U (fun x _ => e x.val a.val) := by
    have j : ok (fun _ y => e y a.val) :=
      transport (h.comp (h.point a.val) h.rows) (by simp)
    exact ⟨_,h.converse j,rfl⟩

theorem power_iff (p : Predicates e ok U) (x : Part e U) :
    e x.val (s.correspondence h i p).val ↔ p.val x := (s.represent h i p).choose_spec x

theorem inclusion (p q : Predicates e ok U) :
    Classes.Sub e (s.correspondence h i p).val (s.correspondence h i q).val ↔
      ∀ x, p.val x → q.val x := by
  constructor
  · exact fun k x j => (s.power_iff h i q x).mp (k _ ((s.power_iff h i p x).mpr j))
  intro k x j
  let y : Part e U := ⟨x,(s.correspondence h i p).property.2 x j⟩
  exact (s.power_iff h i q y).mpr (k y ((s.power_iff h i p y).mp j))

/-- Pointwise joint denial corresponds to the relative complement of the union. -/
theorem joint_denial (p q : Predicates e ok U) :
    ∃ r : Predicates e ok U, (∀ x, r.val x ↔ ¬ (p.val x ∨ q.val x)) ∧
      ∀ x, e x (s.correspondence h i r).val ↔ e x U ∧
        ¬ (e x (s.correspondence h i p).val ∨ e x (s.correspondence h i q).val) := by
  have b : Restricted e ok U (fun x _ => ¬(p.val x ∨ q.val x)) := by
    obtain ⟨a,j,k⟩ := p.property
    obtain ⟨d,l,m⟩ := q.property
    refine ⟨_,h.nor j l,same fun x y => not_congr (or_congr ?_ ?_)⟩
    · exact iff_of_eq (congrFun (congrFun k x) y)
    exact iff_of_eq (congrFun (congrFun m x) y)
  let r : Predicates e ok U := ⟨_,b⟩
  refine ⟨r,fun _ => Iff.rfl,fun x => ?_⟩
  by_cases j : e x U
  · let y : Part e U := ⟨x,j⟩
    exact (s.power_iff h i r y).trans ((not_congr (or_congr (s.power_iff h i p y).symm
      (s.power_iff h i q y).symm)).trans (and_iff_right j).symm)
  exact iff_of_false (fun k => j ((s.correspondence h i r).property.2 x k)) (fun k => j k.1)

/-- No single ambient table enumerates those sets using only small indices. -/
theorem escape {p} (j : ok p) :
    ∃ a, e a V ∧ (∀ x, e x a → e x U) ∧ ∀ x, e x U → (e x a ↔ ¬p x x) := by
  obtain ⟨a,m,l⟩ := s.diagonal h i (h.neg j)
  exact ⟨a,m,fun x k => ((l x).mp k).1,fun x k => (l x).trans (and_iff_right k)⟩

theorem no_table {p} (j : ok p) :
    ¬∀ a : Subsets e U V, ∃ x, e x U ∧ ∀ y, e y U → (p x y ↔ e y a.val) := by
  intro k
  obtain ⟨a,m,l,t⟩ := s.escape h i j
  obtain ⟨x,r,f⟩ := k ⟨a,m,l⟩
  exact iff_not_self ((f x r).trans (t x r))

end Cover
end Hstar.Membership.Hierarchy
