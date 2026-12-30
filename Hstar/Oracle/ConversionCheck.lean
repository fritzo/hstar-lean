module

public import Hstar.Oracle.FiniteConversion

/-! # Executable certificates for conversion of finite program indices

A tree proposes two endpoints. The checker verifies every intermediate
term at transitivity nodes and compares both requested endpoints.
The characterization is exact for the generated congruence.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Formal
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

inductive Certificate where
  | refl (x : Term)
  | symm (h : Certificate)
  | trans (h g : Certificate)
  | ap (h g : Certificate)
  | left (x : Term)
  | right (x : Term)
  | assoc (x y z : Term)
  | distribute (x y z : Term)
  | constant (x y : Term)
  | fst (x y : Term)
  | snd (x y : Term)
  | drop (x y : Term)
  | zero (x : Term)
  | zeroComp (x : Term)

namespace Certificate

def ends : Certificate → Term × Term
  | .refl x => (x,x)
  | .symm h => h.ends.swap
  | .trans h g => (h.ends.1,g.ends.2)
  | .ap h g => (h.ends.1 ▹ g.ends.1,h.ends.2 ▹ g.ends.2)
  | .left x => (Term.identity ◆ x,x)
  | .right x => (x ◆ Term.identity,x)
  | .assoc x y z => ((x ◆ y) ◆ z,x ◆ y ◆ z)
  | .distribute x y z => (pointwise x y ◆ z,pointwise (x ◆ z) (y ◆ z))
  | .constant x y => ((Term.k ▹ x) ◆ y,Term.k ▹ x)
  | .fst x y => (first ◆ push x y,x)
  | .snd x y => (second ◆ push x y,y)
  | .drop x y => (pointwise (Term.k ◆ x) y,x)
  | .zero x => (Term.bottom ▹ x,Term.bottom)
  | .zeroComp x => (Term.bottom ◆ x,Term.bottom)

def valid : Certificate → Bool
  | .symm h => h.valid
  | .trans h g => h.valid && g.valid && decide (h.ends.2 = g.ends.1)
  | .ap h g => h.valid && g.valid
  | _ => true

def check (c : Certificate) (x y : Term) : Bool :=
  c.valid && decide (c.ends = (x,y))

theorem sound {c : Certificate} (h : c.valid = true) : Converts c.ends.1 c.ends.2 := by
  induction c with
  | refl => exact .refl _
  | symm _ i => exact (i h).symm
  | trans f g i j =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (i h.1.1).trans (h.2.symm ▸ j h.1.2 : Converts f.ends.2 g.ends.2)
  | ap _ _ i j =>
    simp only [valid,Bool.and_eq_true] at h
    exact .ap (i h.1) (j h.2)
  | left => exact .left _
  | right => exact .right _
  | assoc => exact .assoc _ _ _
  | distribute => exact .distribute _ _ _
  | constant => exact .constant _ _
  | fst => exact .fst _ _
  | snd => exact .snd _ _
  | drop => exact .drop _ _
  | zero => exact .zero _
  | zeroComp => exact .zeroComp _

theorem complete {x y} (h : Converts x y) :
    ∃ c : Certificate, c.valid = true ∧ c.ends = (x,y) := by
  induction h with
  | refl x => exact ⟨.refl x,rfl,rfl⟩
  | symm _ i =>
    obtain ⟨c,hc,e⟩ := i
    exact ⟨.symm c,hc,by rw [ends,e]; rfl⟩
  | trans _ _ i j =>
    obtain ⟨c,hc,e⟩ := i
    obtain ⟨d,hd,f⟩ := j
    exact ⟨.trans c d,by simp [valid,hc,hd,e,f],by rw [ends,e,f]⟩
  | ap _ _ i j =>
    obtain ⟨c,hc,e⟩ := i
    obtain ⟨d,hd,f⟩ := j
    exact ⟨.ap c d,by simp [valid,hc,hd],by rw [ends,e,f]⟩
  | left x => exact ⟨.left x,rfl,rfl⟩
  | right x => exact ⟨.right x,rfl,rfl⟩
  | assoc x y z => exact ⟨.assoc x y z,rfl,rfl⟩
  | distribute x y z => exact ⟨.distribute x y z,rfl,rfl⟩
  | constant x y => exact ⟨.constant x y,rfl,rfl⟩
  | fst x y => exact ⟨.fst x y,rfl,rfl⟩
  | snd x y => exact ⟨.snd x y,rfl,rfl⟩
  | drop x y => exact ⟨.drop x y,rfl,rfl⟩
  | zero x => exact ⟨.zero x,rfl,rfl⟩
  | zeroComp x => exact ⟨.zeroComp x,rfl,rfl⟩

theorem exact_conversion (x y : Term) :
    code x = code y ↔ ∃ c : Certificate, c.check x y = true := by
  simp only [code_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨complete,?_⟩
  rintro ⟨c,h,e⟩
  simpa only [e] using sound h

example : (trans (left .s) (symm (right .s))).check (Term.identity ◆ .s)
    (Term.s ◆ .identity) = true := by decide

example : (trans (left .s) (symm (right .k))).check (Term.identity ◆ .s)
    (Term.k ◆ .identity) = false := by decide

end Certificate
end Hstar.Observation.Completion.Reflection.Formal
