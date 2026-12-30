module

public import Hstar.Oracle.MembershipProof

/-! # Extend a consistent context while witnessing the selected formula
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
variable {n : Nat} {l : List (Formula n)} {p : Formula n}

def Good (l : List (Formula n)) := ∀ q, Proof l q → Proof l (.neg q) → False

theorem use_mem (h : p ∈ l) : Nonempty (Proof l p) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨.hyp⟩
    exact ⟨.weak (Classical.choice (ih k))⟩

theorem refute (h : ¬ Good (p :: l)) : Nonempty (Proof l (.neg p)) := by
  refine Classical.byContradiction fun k => ?_
  exact h (fun _ i j => k ⟨.negI i j⟩)

theorem decide (h : Good l) (p : Formula n) :
    ∃ g : List (Formula n), Good g ∧ l ⊆ g ∧ (p ∈ g ∨ .neg p ∈ g) := by
  by_cases t : Good (p :: l)
  · exact ⟨_,t,List.subset_cons_of_subset _ (List.Subset.refl _),Or.inl (.head _)⟩
  have u : Good (.neg p :: l) := by
    refine Classical.byContradiction fun k => ?_
    exact h _ (Classical.choice (refute t)) (Classical.choice (refute k))
  exact ⟨_,u,List.subset_cons_of_subset _ (List.Subset.refl _),Or.inr (.head _)⟩

theorem Good.shift (h : Good l) : Good (l.map Formula.shift) := by
  intro q i j
  let a : Formula n := .ex (.eq 0 0)
  have k : Proof l (.neg a) :=
    .exE (b := .eq 0 0) .inhabited (.negE (.weak i) (.weak j))
  exact h _ .inhabited k

theorem Good.witness (h : Good l) {b : Formula (n + 1)} (i : .ex b ∈ l) :
    Good (b :: l.map Formula.shift) := by
  obtain ⟨d⟩ := use_mem i
  exact fun _ j k => h _ d (.exE d (.negE j k))

theorem Good.counter (h : Good l) {b : Formula (n + 1)} (i : .neg (.all b) ∈ l) :
    Good (.neg b :: l.map Formula.shift) :=
  fun _ j k => h _ (.allI (.dne (.negI j k))) (Classical.choice (use_mem i))

def progress (p : Formula n) (g : List (Formula (n + 1))) : Prop :=
  (p.shift ∈ g ∨ p.neg.shift ∈ g) ∧
  (∀ b, p = .ex b → p.neg.shift ∈ g ∨ b ∈ g) ∧
  (∀ b, p = .all b → p.shift ∈ g ∨ .neg b ∈ g)

theorem advance (h : Good l) (p : Formula n) :
    ∃ g : List (Formula (n + 1)), Good g ∧ (l.map Formula.shift ⊆ g) ∧ progress p g := by
  obtain ⟨f,k,m,j⟩ := decide h p
  have u : l.map Formula.shift ⊆ f.map Formula.shift := List.map_subset _ m
  have a := j.imp (List.mem_map_of_mem (f := Formula.shift)) (List.mem_map_of_mem (f := Formula.shift))
  by_cases e : ∃ b, p = .ex b ∧ p ∈ f
  · obtain ⟨b,rfl,i⟩ := e
    exact ⟨_,k.witness i,List.subset_cons_of_subset _ u,
      Or.inl (.tail _ (List.mem_map_of_mem i)),(by intro _ w; cases w; exact Or.inr (.head _)),
      by intro _ w; cases w⟩
  by_cases d : ∃ b, p = .all b ∧ .neg p ∈ f
  · obtain ⟨b,rfl,i⟩ := d
    exact ⟨_,k.counter i,List.subset_cons_of_subset _ u,
      Or.inr (.tail _ (List.mem_map_of_mem i)),(by intro _ w; cases w),
      (by intro _ w; cases w; exact Or.inr (.head _))⟩
  refine ⟨_,k.shift,u,a,fun b hb => Or.inl ?_,fun b hb => Or.inl ?_⟩
  · exact List.mem_map_of_mem (j.resolve_left fun x => e ⟨b,hb,x⟩)
  exact List.mem_map_of_mem (j.resolve_right fun x => d ⟨b,hb,x⟩)

end Hstar.Membership.Henkin
