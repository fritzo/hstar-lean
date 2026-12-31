module

public import Hstar.Oracle.FamilyLowering

/-! # Generating both inputs of a dependent function comparison -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}

def Fills (o : Ops A) (a : Ty) (p : Inputs) :=
  ∀ e x y, At o a e x y ↔ ∃ i, o.post p.gate (couple o i e) = o.const I ∧
    o.post p.left (couple o i e) = x ∧ o.post p.right (couple o i e) = y

def Gated (s : Bundle) (p : Term) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → ∀ x, Mask o (o.post p x)

structure Generates (s : Bundle) (a : Ty) (p : Inputs) : Prop where
  gated : Gated s p.gate
  covers : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Fills o a p

def some (a : Ty) := (Ty.any.every a.compl).compl

def admits (p : Inputs) (e x y : Term) :=
  ((Ty.equal (p.gate ◆ e) (K ▹ I)).both (Ty.equal (p.left ◆ e) x)).both
    (Ty.equal (p.right ◆ e) y)

def Inputs.context (p : Inputs) :=
  some (admits p first (first ◆ second) (second ◆ second))

def Inputs.fiber (p : Inputs) :=
  some (admits p (push first (second ◆ second))
    (first ◆ first ◆ second) (second ◆ first ◆ second))

variable (d : core b ⊆ s)
include d

theorem some_iff (m : Interprets o s) (a : Ty) (x : A) :
    Ty.Has o (some a) x ↔ ∃ y, Ty.Has o a (couple o y x) := by
  simp only [some,Ty.compl_iff m d,Ty.all_iff m d,not_forall,not_not]

theorem names (p : Inputs) (k : Gated s p.gate) : Enumerates s p.context p := by
  intro A _ o m
  refine ⟨k m,fun x y => ?_⟩
  simp only [Rel,Inputs.context,some_iff d m,admits,Ty.both_iff m d,Ty.equal_iff m d,
    m.dot,m.const,m.couple_first d,m.couple_second d,and_assoc]

theorem generates (p : Inputs) (k : Gated s p.gate) : Generates s p.fiber p := by
  refine ⟨k,?_⟩
  intro A _ o m e x y
  simp only [At,Ty.Fiber,Inputs.fiber,some_iff d m,admits,Ty.both_iff m d,Ty.equal_iff m d,
    m.dot,m.const,m.push_at,m.couple_first d,m.couple_second d,and_assoc]

theorem test (t u : Term) : Tests s (Ty.equal t u) t u := fun m _ _ _ => Ty.equal_iff m d _ _ _

def canonical := Inputs.mk (K ▹ I) first second

theorem contexts : Enumerates s Ty.any canonical := by
  intro A _ o m
  refine ⟨fun _ => .inl (m.const ..),fun x y => ⟨fun _ => ?_,fun _ => Ty.universal m d _⟩⟩
  exact ⟨couple o x y,m.const ..,m.couple_first d ..,m.couple_second d ..⟩

end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
