module

public import Hstar.Oracle.MembershipSyntax

/-! # The graph coding interprets every countably infinite structure
-/

@[expose] public section
namespace Hstar.Membership
open Power (Env push)
open Power.Base (num sets)
open Power.Source (Object)
variable {n : Nat}

private theorem smaller {x y u v : Nat} (h : x + y < u + v) : index x y < index u v := by
  have k := Nat.mul_le_mul h h
  unfold index
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at k
  omega

theorem index_eq {x y u v : Nat} (h : index x y = index u v) : x = u ∧ y = v := by
  have d : x + y = u + v := by
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun l => Nat.ne_of_lt (smaller l) h.symm)
      (Nat.le_of_not_gt fun l => Nat.ne_of_lt (smaller l) h)
  unfold index at h
  rw [d] at h
  omega

theorem decode_encode (e : Nat → Nat → Prop) : decode (encode e) = e := by
  funext x y
  apply propext
  refine ⟨?_,fun h => ⟨x,y,rfl,h⟩⟩
  rintro ⟨u,v,h,k⟩
  obtain ⟨rfl,rfl⟩ := index_eq h
  exact k

def assignments (ρ : Env (ctx n)) (i : Fin n) : Nat := ρ (slot i)
def relation (ρ : Env (ctx n)) := decode (ρ (edges n))

theorem assignments_push (ρ : Env (ctx n)) (x : Nat) :
    assignments (n := n + 1) (push (s := num) ρ x) = Fin.cases x (assignments ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Formula.meaning (p : Formula n) (ρ : Env (ctx n)) :
    p.render.trueAt ρ ↔ p.trueAt (relation ρ) (assignments ρ) := by
  induction p with
  | eq | mem => rfl
  | neg _ ih => exact not_congr (ih ρ)
  | and _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | or _ _ ih jh => exact or_congr (ih ρ) (jh ρ)
  | iff _ _ ih jh => exact iff_congr (ih ρ) (jh ρ)
  | imp _ _ ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all _ ih =>
    apply forall_congr'
    intro x
    have h := ih (push (s := num) ρ x)
    rw [assignments_push] at h
    exact h
  | ex _ ih =>
    apply exists_congr
    intro x
    have h := ih (push (s := num) ρ x)
    rw [assignments_push] at h
    exact h

universe u

def holds {α : Type u} (e : α → α → Prop) (p : Sentence) := p.trueAt e Fin.elim0

theorem sentence (p : Sentence) (ρ : Env []) (a : Nat → Prop) :
    p.render.trueAt (push (s := sets) ρ a) ↔ holds (decode a) p := by
  refine (Formula.meaning p (push (s := sets) ρ a)).trans ?_
  unfold holds
  have h : assignments (n := 0) (push (s := sets) ρ a) = (Fin.elim0 : Fin 0 → Nat) := by
    funext i
    exact i.elim0
  rw [h]
  rfl

end Hstar.Membership
