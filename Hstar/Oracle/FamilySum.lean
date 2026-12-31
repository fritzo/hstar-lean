module

public import Hstar.Oracle.FamilyContext

/-! # Extensional dependent pairs

The projections determine equality, including on programs which are
not themselves syntactic pairs. The representation law for the second
field uses the left projection as index.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc

def sigma (a c : Ty) :=
  let l := first ◆ first
  let r := second ◆ first
  let left := push (first ◆ l) (first ◆ r)
  let right := push (second ◆ l) (second ◆ r)
  let index := push (first ◆ l) second
  (a.pull (push left second)).both (c.pull (push right index))

variable {g a c : Ty} {t u v w : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem sigma_at (a c : Ty) (e x y : A) :
    At o (sigma a c) e x y ↔ At o a e (o.post first x) (o.post first y) ∧
      At o c (couple o (o.post first x) e) (o.post second x) (o.post second y) := by
  simp only [At,sigma,Ty.Fiber,Ty.both_iff m d,Ty.Has,m.push_at,m.dot,
    m.couple_first d,m.couple_second d]

theorem Good.sigma (i : Good o g a) (k : Good o (Family.extend g a) c) :
    Good o g (Family.sigma a c) := by
  refine ⟨i.ctx,?_,?_⟩
  · intro e r
    constructor
    · intro x y p
      obtain ⟨h,j⟩ := (sigma_at m d ..).mp p
      have l := (extended m d g a ..).mpr ⟨r,h⟩
      exact (sigma_at m d ..).mpr ⟨(i.fiber r).symm h,k.move l ((k.fiber (k.ctx.left l)).symm j)⟩
    intro x y z p q
    obtain ⟨h,j⟩ := (sigma_at m d ..).mp p
    obtain ⟨h',j'⟩ := (sigma_at m d ..).mp q
    have l := (extended m d g a ..).mpr ⟨r,h⟩
    exact (sigma_at m d ..).mpr ⟨(i.fiber r).trans h h',
      (k.fiber (k.ctx.left l)).trans j (k.move (k.ctx.symm l) j')⟩
  intro e e' x y r p
  obtain ⟨h,j⟩ := (sigma_at m d ..).mp p
  exact (sigma_at m d ..).mpr ⟨i.move r h,
    k.move ((extended m d ..).mpr ⟨r,(i.fiber (i.ctx.left r)).left h⟩) j⟩

end

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d

theorem Well.sigma (i : Well s g a) (k : Well s (Family.extend g a) c) :
    Well s g (Family.sigma a c) := fun m => Good.sigma m d (i m) (k m)

include j

theorem Related.pair_iff :
    Related s g (sigma a c) (push t u) (push v w) ↔
      Related s g a t v ∧ Related s g (inst c t) u w := by
  rw [related_iff d j,related_iff d j,related_iff d j]
  constructor
  · intro h
    constructor
    · intro A _ o m e e' i
      have p := h m _ _ i
      rw [sigma_at m d,m.push_at,m.push_at,m.couple_first d,m.couple_first d] at p
      exact p.1
    intro A _ o m e e' i
    have p := h m _ _ i
    rw [sigma_at m d,m.push_at,m.push_at,m.couple_first d,m.couple_first d,
      m.couple_second d,m.couple_second d] at p
    exact (inst_at m d ..).mpr p.2
  rintro ⟨h,k⟩ A _ o m e e' i
  rw [sigma_at m d,m.push_at,m.push_at,m.couple_first d,m.couple_first d,
    m.couple_second d,m.couple_second d]
  exact ⟨h m _ _ i,(inst_at m d ..).mp (k m _ _ i)⟩

theorem Related.fst (h : Related s g (sigma a c) t u) :
    Related s g a (first ◆ t) (first ◆ u) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  rw [m.dot,m.dot]
  exact ((sigma_at m d ..).mp ((related_iff d j).mp h m _ _ i)).1

theorem Related.snd (h : Related s g (sigma a c) t u) :
    Related s g (inst c (first ◆ t)) (second ◆ t) (second ◆ u) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  rw [inst_at m d,m.dot,m.dot,m.dot]
  exact ((sigma_at m d ..).mp ((related_iff d j).mp h m _ _ i)).2

theorem Typed.eta_pair (h : Typed s g (sigma a c) t) :
    Related s g (sigma a c) t (push (first ◆ t) (second ◆ t)) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  rw [sigma_at m d,m.push_at,m.couple_first d,m.couple_second d,m.dot,m.dot]
  exact (sigma_at m d ..).mp ((related_iff d j).mp h m _ _ i)

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
