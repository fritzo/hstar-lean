module

public import Hstar.Oracle.ChoicesExact
public import Hstar.Oracle.SwitchTest

/-! # All minimal switch equations in the binary grammar
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices.Tree

def calls : Tree → ℕ
  | .tip _ => 0
  | .fork _ _ l r => 1 + l.calls + r.calls

def Good (t : Tree) := t.Fits ∧ t.Safe

variable {t : Tree}

theorem criterion : t.Good ↔ t.left = .first ∧ t.unequal = .second ∧ t.right ≠ .second := by
  constructor
  · rintro ⟨f,p⟩
    have j := (exact f).mp p
    exact ⟨f.1.resolve_right j.1,f.2,j.2⟩
  rintro ⟨e,h,j⟩
  have f : t.Fits := ⟨.inl e,h⟩
  exact ⟨f,(exact f).mpr ⟨e ▸ (by decide : Leaf.first ≠ Leaf.second),j⟩⟩

def Minimal (t : Tree) :=
  ∃ (i j : Bool) (v : Leaf), v ≠ .second ∧
    (t = .fork i (!i) (.tip .first) (.fork j j (.tip .second) (.tip v)) ∨
     t = .fork j j (.fork i (!i) (.tip .first) (.tip .second)) (.tip v))

theorem minimal_iff : t.Minimal ↔ t.Good ∧ t.calls ≤ 2 := by
  rw [criterion]
  constructor
  · rintro ⟨i,j,v,h,e|e⟩ <;> subst t <;> cases i <;> cases j <;> exact ⟨⟨rfl,rfl,h⟩,le_rfl⟩
  rintro ⟨⟨l,u,r⟩,n⟩
  unfold left at l
  unfold unequal at u
  unfold right at r
  cases t with
  | tip x => exact (r u).elim
  | fork a b x y =>
    simp only [follow,↓reduceIte,Bool.false_eq_true] at l r
    rw [calls] at n
    rw [follow] at u
    split at u
    next e =>
      have i : a = b := beq_iff_eq.mp e
      subst b
      cases x with
      | tip _ => exact (by cases l; cases u)
      | fork i j p q =>
        rw [calls] at n
        cases p <;> cases q <;> cases y <;> simp only [calls] at n <;> try omega
        simp only [follow,↓reduceIte] at l u r
        split at u
        next => exact (by cases l; cases u)
        next k =>
          cases i <;> cases j <;> simp_all only [beq_self_eq_true,not_true_eq_false] <;> exact ⟨_,a,_,r,.inr rfl⟩
    next e =>
      cases y with
      | tip _ => exact (r u).elim
      | fork i j p q =>
        rw [calls] at n
        cases p <;> cases q <;> cases x <;> simp only [calls] at n <;> try omega
        simp only [follow,↓reduceIte,Bool.false_eq_true] at l u r
        split at u
        next k =>
          have w : i = j := beq_iff_eq.mp k
          subst j
          cases a <;> cases b <;> simp_all only [beq_self_eq_true,not_true_eq_false] <;> exact ⟨_,i,_,r,.inl rfl⟩
        next => exact (r u).elim

theorem lower (g : t.Good) : 2 ≤ t.calls := by
  by_contra n
  obtain ⟨i,j,v,_,e|e⟩ := minimal_iff.mpr ⟨g,by omega⟩ <;> subst t <;> exact n le_rfl

def exampleTree : Tree :=
  .fork true false (.tip .first) (.fork true true (.tip .second) (.tip .low))

theorem example_good : exampleTree.Good ∧ exampleTree.calls = 2 :=
  ⟨criterion.mpr ⟨rfl,rfl,by decide⟩,rfl⟩

theorem example_iff (D : Completion → Prop) (m : Completion) :
    exampleTree.Law D m ↔ Diagonal.Switch D m := Iff.rfl

end Choices.Tree

end Hstar.Observation.Completion
