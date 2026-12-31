module

public import Hstar.Oracle.DependentFields

/-! # Dependent products and sums without type constructors in the algebra

Functions are raw programs, pairs are canonical Church pairs. Type formation
uses only the apartness observation, arrow and inverse image. Binding,
application and pairing are the existing operations on programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr

def pi (a c : Ty) :=
  let input := push first (second ◆ second)
  let output := push (pointwise (first ◆ second) first) input
  any.every ((a.pull input).implies (c.pull output))

def sigma (a c : Ty) :=
  let input := push (first ◆ first) second
  let output := push (second ◆ first) input
  (paired.pull first).both ((a.pull input).both (c.pull output))

variable {g a c : Ty} {t u : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem pi_at (a c : Ty) (e f : A) :
    (a.pi c).Fiber o e f ↔ ∀ x, a.Fiber o e x → c.Fiber o (couple o x e) (o.ap f x) := by
  simp only [pi,Fiber,all_iff m d,implies_iff m d,Has,m.push_at,m.dot,m.sub,
    m.couple_first d,m.couple_second d]

theorem sigma_at (a c : Ty) (e x y : A) : (a.sigma c).Fiber o e (couple o x y) ↔
    a.Fiber o e x ∧ c.Fiber o (couple o x e) y := by
  simp only [sigma,Fiber,both_iff m d,Has,paired_iff m d,m.push_at,m.dot,m.couple_first d,
    m.couple_second d,true_and]

theorem sigma_iff (a c : Ty) (e w : A) : (a.sigma c).Fiber o e w ↔
    ∃ x y, a.Fiber o e x ∧ c.Fiber o (couple o x e) y ∧ couple o x y = w := by
  constructor
  · intro h
    have p : Has o paired (o.post first (couple o w e)) := ((both_iff m d ..).mp h).1
    rw [m.couple_first d,paired_iff m d] at p
    have k := (sigma_at m d a c e _ _).mp (p.symm ▸ h)
    exact ⟨_,_,k.1,k.2,p⟩
  rintro ⟨x,y,i,k,rfl⟩
  exact (sigma_at m d ..).mpr ⟨i,k⟩

end

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

/-- Abstraction is reversible on derivations. -/
theorem Section.lam_iff :
    Section s g (a.pi c) (U ▹ t) ↔ Section s (g.extend a) c t := by
  rw [section_iff d j,section_iff d j]
  constructor
  · intro h A _ o m w p
    obtain ⟨e,x,i,k,rfl⟩ := (extend_iff m d ..).mp p
    have r := (pi_at m d ..).mp (h m e i) x k
    rwa [m.beta d] at r
  intro h A _ o m e i
  apply (pi_at m d ..).mpr
  intro x k
  rw [m.beta d]
  exact h m _ ((extend_at m d ..).mpr ⟨i,k⟩)

theorem Section.apply (f : Section s g (a.pi c) t) (x : Section s g a u) :
    Section s g (c.inst u) (pointwise t u) := by
  apply (section_iff d j).mpr
  intro A _ o m e i
  rw [inst_at m d,m.sub]
  exact (pi_at m d ..).mp ((section_iff d j).mp f m e i) _ ((section_iff d j).mp x m e i)

theorem Section.pair_iff :
    Section s g (a.sigma c) (push t u) ↔ Section s g a t ∧ Section s g (c.inst t) u := by
  constructor
  · intro h
    constructor
    · apply (section_iff d j).mpr
      intro A _ o m e i
      have k := (section_iff d j).mp h m e i
      rw [m.push_at,sigma_at m d] at k
      exact k.1
    apply (section_iff d j).mpr
    intro A _ o m e i
    have k := (section_iff d j).mp h m e i
    rw [m.push_at,sigma_at m d] at k
    exact (inst_at m d ..).mpr k.2
  rintro ⟨x,y⟩
  apply (section_iff d j).mpr
  intro A _ o m e i
  rw [m.push_at,sigma_at m d]
  exact ⟨(section_iff d j).mp x m e i,(inst_at m d ..).mp ((section_iff d j).mp y m e i)⟩

theorem Section.projections (z : Section s g (a.sigma c) t) :
    Section s g a (first ◆ t) ∧ Section s g (c.inst (first ◆ t)) (second ◆ t) := by
  apply (pair_iff d j).mp
  apply (section_iff d j).mpr
  intro A _ o m e i
  obtain ⟨x,y,p,q,k⟩ := (sigma_iff m d ..).mp ((section_iff d j).mp z m e i)
  rw [m.push_at,m.dot,m.dot,← k,m.couple_first d,m.couple_second d,sigma_at m d]
  exact ⟨p,q⟩

end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
