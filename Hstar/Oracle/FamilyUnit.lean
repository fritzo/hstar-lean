module

public import Hstar.Oracle.DependentFunctionLimit
public import Hstar.Oracle.FamilyProduct
public import Hstar.Oracle.FamilyProof

/-! # Recovering function extensionality on the same two programs

Identity and constant identity are related as maps out of the one-point
family. Proofs of their typed equality can be erased completely. A family
asking whether this function is literally identity fails invariance.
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
open Ty.UnitExample (left right call_left call_right distinct)
local notation "K" => Term.k

def discrete (a : Ty) := ((a.pull (push (first ◆ first) second)).both
  (Ty.equal (first ◆ first) (second ◆ first)))

def one := discrete Ty.UnitExample.one

variable {g a : Ty}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem discrete_iff (a : Ty) (e x y : A) :
    At o (discrete a) e x y ↔ a.Fiber o e x ∧ x = y := by
  simp only [At,Ty.Fiber,discrete,Ty.both_iff m d,Ty.equal_iff m d,Ty.Has,m.push_at,m.dot,
    m.couple_first d,m.couple_second d]

theorem one_iff (e x y : A) : At o one e x y ↔ x = o.const I ∧ x = y := by
  rw [one,discrete_iff m d,Ty.UnitExample.unit_iff m d]

end

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d

theorem any_ctx : Context s Ty.any := fun m =>
  ⟨fun _ => Ty.universal m d _,fun _ _ => Ty.universal m d _⟩

theorem unit (h : Context s g) : Well s g one := by
  intro A _ o m
  refine ⟨h m,?_,?_⟩
  · intro e _
    constructor
    · intro x y k
      obtain ⟨l,rfl⟩ := (one_iff m d ..).mp k
      exact (one_iff m d ..).mpr ⟨l,rfl⟩
    intro x y z k i
    obtain ⟨l,rfl⟩ := (one_iff m d ..).mp k
    exact i
  exact fun i k => (one_iff m d ..).mpr ((one_iff m d ..).mp k)

theorem arrows : Well s Ty.any (pi one one) :=
  have p : Well s Ty.any one := unit d (any_ctx d)
  Well.pi d p (unit d (Well.context d p))

include j

theorem same_functions : Related s Ty.any (pi one one) left right := by
  apply (related_iff d j).mpr
  intro A _ o m e f _
  apply (pi_at m d ..).mpr
  intro x y h
  have k := ((one_iff m d ..).mp h).1
  rw [call_left m,call_right m,one_iff m d]
  exact ⟨k,k⟩

theorem any_proof (t u : Term) :
    Related s Ty.any (prop (eq (pi one one) left right)) t u := by
  have h := same_functions d j
  have v : Well s Ty.any (pi one one) := arrows d
  exact (erased d j (any_ctx d) t u).mpr
    ((identity_iff d j v ((equality d j v).right h)).mpr h)

/-- The putative predicate inspects a representative in an extended
environment. It cannot be used as a proposition there. -/
theorem unstable (k : Certified s) :
    ¬ Stable s (extend Ty.any (pi one one)) (Ty.equal first (K ▹ I)) := by
  intro z
  apply distinct d j k
  apply (Ty.eqIn_iff d j).mpr
  intro A _ o m e _
  have r : Rel o Ty.any e e := Ty.universal m d _
  have l := (related_iff d j).mp (same_functions d j) m _ _ r
  have t := (extended m d ..).mpr ⟨r,l⟩
  have p := z m t ((Ty.equal_iff m d ..).mpr (by rw [m.couple_first d,left,m.const,m.const]))
  rw [Ty.equal_iff m d,m.couple_first d,m.const] at p
  rw [left,m.const,p]

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
