module

public import Hstar.Oracle.MembershipSets
import Hstar.Oracle.MembershipSound

/-! # A proof source with the ordinary axiom schemas of set theory

Each derivation supplies a finite list of axiom instances, followed
by a first-order natural deduction. Membership is the only relation
symbol in addition to equality. Every parameter is universally closed.
-/

@[expose] public section
namespace Hstar.Membership.ZFC
open Classes

variable {n : Nat}

def universally : {n : Nat} → Formula n → Sentence
  | 0, p => p
  | _ + 1, p => universally (.all p)

def unary (p : Formula (n + 1)) : Formula (n + 3) :=
  p.rename (Fin.cases 0 (fun i => i.succ.succ.succ))

def binary (p : Formula (n + 2)) (x y : Fin (n + 4)) : Formula (n + 4) :=
  p.rename (Fin.cases x (Fin.cases y (fun i => i.succ.succ.succ.succ)))

def separate (p : Formula (n + 1)) : Sentence :=
  universally (.all (.ex (defines 0 (.and (.mem 0 2) (unary p)))))

def replace (p : Formula (n + 2)) : Sentence :=
  universally (.all (.imp
    (every 0 (.all (.all (.imp (.and (binary p 2 1) (binary p 2 0)) (.eq 1 0)))))
    (.ex (defines 0 (someIn 2 (binary p 0 1))))))

inductive Axiom : Sentence → Type where
  | ext : Axiom extensionality
  | empty : Axiom (.ex (.all (.neg (.mem 0 1))))
  | pair : Axiom (.all (.all (.ex (Classes.pair 0 2 1))))
  | union : Axiom (.all (.ex (Classes.union 0 1)))
  | power : Axiom (.all (.ex (defines 0 (sub 0 2))))
  | infinity : Axiom (.ex (.and (someIn 0 (.all (.neg (.mem 0 1))))
      (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2)))))))
  | foundation : Axiom Classes.foundation
  | separation {n : Nat} (p : Formula (n + 1)) : Axiom (separate p)
  | replacement {n : Nat} (p : Formula (n + 2)) : Axiom (replace p)
  | choice : Axiom (.all (.imp (every 0 (inhabited 0)) (.imp (Classes.separate 0)
      (.ex (every 1 (singleHit 0 1))))))

structure Derivation (p : Sentence) where
  assumptions : List Sentence
  instances : ∀ q ∈ assumptions, Axiom q
  proof : Proof assumptions p

variable {α : Type} (r : α → α → Prop)

private theorem close (p : Formula n) (h : ∀ v, p.trueAt r v) : holds r (universally p) := by
  induction n with
  | zero => exact h _
  | succ _ ih =>
    apply ih (.all p)
    exact fun v x => h (Fin.cases x v)

private theorem unary_truth (p : Formula (n + 1)) (v : Fin n → α) (x y z : α) :
    (unary p).trueAt r (Fin.cases x (Fin.cases y (Fin.cases z v))) ↔
      p.trueAt r (Fin.cases x v) := by
  refine (Source.rename_truth r _ _ _).trans ?_
  apply iff_of_eq
  apply congrArg (fun w => p.trueAt r w)
  funext i
  cases i using Fin.cases <;> rfl

private theorem binary_truth (p : Formula (n + 2)) (v : Fin n → α) (w x y z : α)
    (i j : Fin (n + 4)) :
    let u := Fin.cases w (Fin.cases x (Fin.cases y (Fin.cases z v)))
    (binary p i j).trueAt r u ↔ p.trueAt r (Fin.cases (u i) (Fin.cases (u j) v)) := by
  intro u
  refine (Source.rename_truth r _ _ _).trans ?_
  apply iff_of_eq
  apply congrArg (fun t => p.trueAt r t)
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

variable {r}

theorem Axiom.sound {q : Sentence} (a : Axiom q) (m : ZFC r) : holds r q := by
  cases a with
  | ext => exact m.ext
  | empty => exact m.empty
  | pair => exact m.pair
  | union => exact m.union
  | power => exact m.power
  | infinity => exact m.infinity
  | foundation => exact m.foundation
  | choice => exact m.choice
  | separation p =>
    apply close
    intro v
    refine fun x => ?_
    obtain ⟨y,h⟩ := m.separation p v x
    exact ⟨y,fun z => (h z).trans (and_congr Iff.rfl (unary_truth r p v z y x).symm)⟩
  | replacement p =>
    apply close
    intro v
    refine fun a k => ?_
    obtain ⟨b,h⟩ := m.replacement p v a (fun x e y z i j =>
      k x e y z ⟨(binary_truth r p v z y x a 2 1).mpr i,(binary_truth r p v z y x a 2 0).mpr j⟩)
    exact ⟨b,fun y => (h y).trans (exists_congr fun x =>
      and_congr Iff.rfl (binary_truth r p v x y b a 0 1).symm)⟩

theorem Derivation.valid {q : Sentence} (d : Derivation q) : Valid q := by
  intro β e h
  have : Nonempty β := ⟨h.empty.choose⟩
  exact Source.sound (r := e) (v := Fin.elim0) d.proof (fun p i => (d.instances p i).sound h)

end Hstar.Membership.ZFC
