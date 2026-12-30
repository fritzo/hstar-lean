module

public import Hstar.Oracle.MembershipProof

/-! # Soundness of first-order membership deductions

The model is arbitrary and nonempty. In particular it need not have
countably many elements and need not have well-founded membership.
-/

@[expose] public section
namespace Hstar.Membership.Source

universe u
variable {α : Type u} {n m : Nat} (r : α → α → Prop)

theorem rename_truth (p : Formula n) (v : Fin m → α) (f : Fin n → Fin m) :
    (p.rename f).trueAt r v ↔ p.trueAt r (v ∘ f) := by
  have e {n m} (v : Fin m → α) (f : Fin n → Fin m) (x : α) :
      Fin.cases x v ∘ lift f = Fin.cases x (v ∘ f) := by
    funext j
    cases j using Fin.cases <;> rfl
  induction p generalizing m with
  | eq | mem => rfl
  | neg _ i => exact not_congr (i v f)
  | and _ _ i j => exact and_congr (i v f) (j v f)
  | or _ _ i j => exact or_congr (i v f) (j v f)
  | imp _ _ i j => exact imp_congr (i v f) (j v f)
  | iff _ _ i j => exact iff_congr (i v f) (j v f)
  | all _ i =>
    apply forall_congr'
    intro x
    exact (i (Fin.cases x v) (lift f)).trans (by rw [e])
  | ex _ i =>
    apply exists_congr
    intro x
    exact (i (Fin.cases x v) (lift f)).trans (by rw [e])

theorem fill_truth (p : Formula (n + 1)) (v : Fin n → α) (i : Fin n) :
    (p.fill i).trueAt r v ↔ p.trueAt r (Fin.cases (v i) v) := by
  have e : v ∘ Fin.cases i id = Fin.cases (v i) v := by
    funext j
    cases j using Fin.cases <;> rfl
  exact (rename_truth r p v (Fin.cases i id)).trans (by rw [e])

theorem shift_truth (p : Formula n) (v : Fin n → α) (x : α) :
    p.shift.trueAt r (Fin.cases x v) ↔ p.trueAt r v :=
  rename_truth r p (Fin.cases x v) Fin.succ

def Sat (v : Fin n → α) (l : List (Formula n)) := ∀ q ∈ l, q.trueAt r v

variable {r} {v : Fin n → α} {l : List (Formula n)} {p : Formula n}

theorem Sat.cons (h : Sat r v l) (i : p.trueAt r v) : Sat r v (p :: l) := by
  intro q j
  rcases List.mem_cons.mp j with rfl|k
  · exact i
  exact h _ k

theorem Sat.shift (h : Sat r v l) (x : α) :
    Sat r (Fin.cases x v) (l.map Formula.shift) := by
  intro q j
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp j
  exact (shift_truth r p v x).mpr (h _ i)

theorem sound [Nonempty α] (d : Proof l p) (h : Sat r v l) : p.trueAt r v := by
  induction d with
  | hyp => exact h _ (.head _)
  | weak _ i => exact i (fun q j => h q (.tail _ j))
  | impI _ i => exact fun j => i (h.cons j)
  | impE _ _ i j => exact i h (j h)
  | negI _ _ i j => exact fun k => j (h.cons k) (i (h.cons k))
  | negE _ _ i j => exact (j h (i h)).elim
  | dne _ i => exact Classical.byContradiction (i h)
  | andI _ _ i j => exact ⟨i h,j h⟩
  | andL _ i => exact (i h).1
  | andR _ i => exact (i h).2
  | orL _ i => exact Or.inl (i h)
  | orR _ i => exact Or.inr (i h)
  | orE _ _ _ i j k => exact (i h).elim (fun z => j (h.cons z)) (fun z => k (h.cons z))
  | iffI _ _ i j => exact Iff.intro (fun k => i (h.cons k)) (fun k => j (h.cons k))
  | iffL _ i => exact (i h).mp
  | iffR _ i => exact (i h).mpr
  | allI _ i => exact fun x => i (h.shift x)
  | allE x _ i => exact (fill_truth _ _ _ x).mpr (i h _)
  | exI x _ i => exact ⟨_,(fill_truth _ _ _ x).mp (i h)⟩
  | exE _ _ i j =>
    obtain ⟨x,k⟩ := i h
    exact (shift_truth _ _ _ x).mp (j ((h.shift x).cons k))
  | inhabited => exact ⟨Classical.choice (inferInstance : Nonempty α),rfl⟩
  | refl => rfl
  | @subst _ _ a b p _ _ i j =>
    have e := (fill_truth r p _ a).mp (j h)
    rw [show _ = _ from i h] at e
    exact (fill_truth r p _ b).mpr e

end Hstar.Membership.Source
