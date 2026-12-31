module

public import Hstar.Oracle.AbsoluteUniverse
import Hstar.Oracle.MembershipSound

/-! # Test all levels of a finite chain at once

The members of a set pass one common test. A short second condition
finds a membership path of the requested length within the set.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Classes (every someIn)
universe u v
variable {α : Type u} {β : Type v} {e : α → α → Prop} {r : β → β → Prop}
variable {P : α → Prop} {Q : β → Prop} {n : Nat}

def Trail (e : α → α → Prop) (P : α → Prop) : Nat → α → Prop
  | 0, x => P x
  | n + 1, x => P x ∧ ∃ y, e y x ∧ Trail e P n y

theorem Trail.map (f : α → β) (m : ∀ x y, e x y → r (f x) (f y))
    (g : ∀ x, P x → Q (f x)) {x : α} (h : Trail e P n x) : Trail r Q n (f x) := by
  induction n generalizing x with
  | zero => exact g _ h
  | succ n ih =>
    obtain ⟨a,y,b,c⟩ := h
    exact ⟨g _ a,_,m _ _ b,ih c⟩

theorem Trail.weaken {Q' : α → Prop} (g : ∀ x, P x → Q' x) {x : α} (h : Trail e P n x) :
    Trail e Q' n x := h.map id (fun _ _ i => i) g

def passes (e : α → α → Prop) (x : α) := Closed e x ∧ WithInfinity e x

def path : (n k : Nat) → Formula (k + 2)
  | 0, k => .mem 0 (Fin.last (k + 1))
  | n + 1, k => .and (.mem 0 (Fin.last (k + 1))) (someIn 0 (path n (k + 1)))

theorem path_iff (e : α → α → Prop) (n k : Nat) (v : Fin (k + 2) → α) :
    (path n k).trueAt e v ↔ Trail e (fun x => e x (v (Fin.last (k + 1)))) n (v 0) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    refine and_congr Iff.rfl (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [ih,← Fin.succ_last,Fin.cases_succ,Fin.cases_zero]

def chain : Nat → Sentence
  | 0 => .all (.eq 0 0)
  | n + 1 => .ex (.and (every 0 (universeAt.rename (fun _ => 0))) (.ex (path n 0)))

theorem chain_iff (e : α → α → Prop) (n : Nat) :
    holds e (chain (n + 1)) ↔
      ∃ s, (∀ u, e u s → passes e u) ∧ ∃ x, Trail e (fun y => e y s) n x := by
  apply exists_congr
  intro s
  refine and_congr (forall_congr' fun u => imp_congr Iff.rfl ?_)
    (exists_congr fun x => path_iff e n 0 (Fin.cases x (Fin.cases s Fin.elim0)))
  rw [Source.rename_truth,universe_iff]
  rfl

theorem extract (h : holds e (chain (n + 1))) : ∃ x, Trail e (passes e) n x := by
  obtain ⟨_,g,x,l⟩ := (chain_iff ..).mp h
  exact ⟨x,l.weaken g⟩

theorem collect {P : ZFSet.{u} → Prop} {x} (h : Trail relation P n x) :
    ∃ s : ZFSet.{u}, (∀ a ∈ s, P a) ∧ Trail relation (fun y => y ∈ s) n x := by
  induction n generalizing x with
  | zero =>
    exact ⟨{x},fun _ i => (ZFSet.mem_singleton.mp i).symm ▸ h,ZFSet.mem_singleton.mpr rfl⟩
  | succ n ih =>
    obtain ⟨j,y,k,t⟩ := h
    obtain ⟨s,m,l⟩ := ih t
    refine ⟨insert x s,?_,ZFSet.mem_insert _ _,y,k,l.weaken fun _ i =>
      ZFSet.mem_insert_of_mem _ i⟩
    intro a i
    rcases ZFSet.mem_insert_iff.mp i with rfl | i
    · exact j
    exact m a i

def Height (n : Nat) := ∃ x : ZFSet.{u}, Trail relation Strong n x

theorem Height.more (h : Height.{u} n) : Height.{u+1} (n + 1) := by
  obtain ⟨x,k⟩ := h
  exact ⟨level,strong,_,inside x,k.map (e := relation) (r := relation) (P := Strong) (Q := Strong)
    up (fun _ _ i => (reflects ..).mpr i)
    (fun _ s => Strong.lift s)⟩

theorem Height.valid (h : Height.{u} n) : holds relation.{u} (chain (n + 1)) := by
  obtain ⟨x,k⟩ := h
  obtain ⟨s,g,t⟩ := collect k
  exact (chain_iff ..).mpr ⟨s,fun _ i => ⟨(g _ i).closed,(g _ i).infinite⟩,x,t⟩

theorem first : Height.{u+1} 0 := ⟨_,strong.{u}⟩
theorem chain_three : holds relation.{3} (chain 3) := first.{0}.more.more.valid

end Hstar.Membership.Hierarchy
