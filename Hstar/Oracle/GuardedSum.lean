module

public import Hstar.Oracle.GuardedSubstitution
import Hstar.Oracle.CompletedOrder

/-! # Extension of a context of observations by a dependent variable -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)

def Admits (r x : Completion) := ∀ f, r ⋅ f ⋅ x = f ⋅ x

structure Context (r : Completion) : Prop where
  action : Guarded r
  idem : r ◆ r = r

structure Extension (r t : Completion) : Prop where
  base : Context r
  family : ∀ x, Admits r x → Context (t ⋅ x)

def gateMap := C ◆ L ⋅ K

theorem gateMap_at (r : Completion) : gateMap ⋅ r = status r := by
  rw [gateMap,comp_apply,tran_apply]; rfl

/-- Admit the first projection and use its normalized value to select the second gate. -/
def extend (r t : Completion) :=
  let x := (r ⋅ I) ◆ hd
  let p := keep (status r ◆ hd) (keep ((gateMap ◆ t) ◆ x) tl)
  let y := keep (C ⋅ t ⋅ I ◆ x) tl
  S ⋅ p ◆ L ⋅ (push x y)

namespace Extension
variable (a : Extension r t)

theorem point (h : a.base.action.source.Has x) : Admits r x :=
  (a.base.action.allowed a.base.idem).mp h

theorem checks (x : Completion) (h : a.base.action.source.Has x) : Test ((gateMap ◆ t) ⋅ x) := by
  rw [comp_apply,gateMap_at]
  exact (a.family x (a.point h)).action.1

def total (a : Extension r t) := a.base.action.source.total (gateMap ◆ t) (C ⋅ t ⋅ I) a.checks

theorem equation : a.total.observe = extend r t := rfl

include a

theorem fiber (i : Admits r x) :
    (∃ j, Pass ((gateMap ◆ t) ⋅ x) j ∧ C ⋅ t ⋅ I ⋅ x ⋅ j = y) ↔ Admits (t ⋅ x) y := by
  rw [comp_apply,gateMap_at,tran_apply]
  exact (a.family _ i).action.allowed (a.family _ i).idem

theorem has : a.total.Has y ↔ ∃ x z, Admits r x ∧ Admits (t ⋅ x) z ∧ pair x z = y := by
  rw [total,Source.total_iff]
  constructor
  · rintro ⟨x,z,i,j,e⟩
    exact ⟨x,z,a.point i,(a.fiber (a.point i)).mp j,e⟩
  rintro ⟨x,z,i,j,e⟩
  exact ⟨x,z,(a.base.action.allowed a.base.idem).mpr i,(a.fiber i).mpr j,e⟩

theorem split : a.total.Split := by
  intro y i
  obtain ⟨x,z,k,j,rfl⟩ := a.has.mp i
  have e (v : Completion) (h : Context v) (u : Completion) (l : Admits v u) :
      Pass (status v) u ∧ v ⋅ I ⋅ u = u :=
    h.action.split.mpr h.idem _ ((h.action.allowed h.idem).mpr l)
  obtain ⟨w,h⟩ := e r a.base x k
  obtain ⟨b,c⟩ := e _ (a.family x k) z j
  change status r ⋅ x = I at w
  change status (t ⋅ x) ⋅ z = I at b
  simp only [total,Source.total,Guarded.source,Pass,keep_apply,push_at,comp_apply,hd_pair,tl_pair,
    tran_apply,w,h,gateMap_at,b,c,identity_apply,and_self]

theorem context : Context (extend r t) := by
  rw [← a.equation]
  exact ⟨guarded_source _,a.total.split_iff.mp a.split⟩

theorem extension : Admits (extend r t) y ↔
    ∃ x z, Admits r x ∧ Admits (t ⋅ x) z ∧ pair x z = y := by
  rw [← a.has]
  constructor
  · intro i
    rw [a.split.has]
    have k := i I
    rw [← a.equation,read_at,identity_apply,identity_apply] at k
    have j := i (K ⋅ I)
    rw [← a.equation,read_at,k_apply,k_apply] at j
    rcases test_iff.mp a.total.test y with w|w|w
    · rw [w,bot_apply] at j; exact (bot_ne_id j).elim
    · exact ⟨w,by rwa [w,identity_apply] at k⟩
    rw [w,top_apply] at j; exact (top_ne_id j).elim
  intro h f
  rw [← a.equation,a.split.at_member h]

theorem compare : extend r t ⋅ f ≤ extend r t ⋅ g ↔
    ∀ x, Admits r x → ∀ z, Admits (t ⋅ x) z → f ⋅ (pair x z) ≤ g ⋅ (pair x z) := by
  rw [← a.equation,Source.le_iff]
  constructor
  · exact fun h x i z j => h _ (a.has.mpr ⟨x,z,i,j,rfl⟩)
  intro h y k
  obtain ⟨x,z,i,j,rfl⟩ := a.has.mp k
  exact h x i z j

end Extension
end Domain
end Dependent
end Hstar.Observation.Completion
