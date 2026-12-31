module

public import Hstar.Oracle.GuardedSum
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteRange
import Hstar.Oracle.ObserverCollectionLimit
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.TestLimit

/-! # Refining a retract by a test and eliminating a Boolean -/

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
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

def refineBy (c p : Completion) := L ⋅ c ◆ S ⋅ p

namespace Refinement
variable (i : c ◆ c = c) (a : Test p)

def src (c : Completion) (a : Test p) : Source := ⟨p ◆ c,c,a.pull c⟩

theorem action (c : Completion) (a : Test p) : (src c a).observe = refineBy c p := by
  apply ext_app; intro g; apply ext_app; intro x
  rw [read_at,refineBy,comp_apply,lift_at,comp_apply,subs_apply]
  simp only [src,comp_apply]

include i a

theorem context : Context (refineBy c p) := by
  rw [← action c a]
  refine ⟨guarded_source _,(src c a).split_iff.mp ?_⟩
  rintro _ ⟨x,k,rfl⟩
  have e : c ⋅ (c ⋅ x) = c ⋅ x := by rw [← comp_apply,i]
  simp only [src,Pass,comp_apply,e] at k ⊢
  exact ⟨k,trivial⟩

omit i in
theorem exactly : Admits (refineBy c p) x ↔ c ⋅ x = x ∧ Pass p x := by
  constructor
  · intro h
    have j (f : Completion) : p ⋅ (c ⋅ x) ⋅ (f ⋅ (c ⋅ x)) = f ⋅ x := by
      have k := h f
      rwa [refineBy,comp_apply,lift_at,comp_apply,subs_apply] at k
    have k := j (K ⋅ I)
    rw [k_apply,k_apply] at k
    rcases test_iff.mp a (c ⋅ x) with w|w|w
    · rw [w,bot_apply] at k; exact (bot_ne_id k).elim
    · have z := j I
      simp only [w,identity_apply] at z
      exact ⟨z,z ▸ w⟩
    rw [w,top_apply] at k; exact (top_ne_id k).elim
  rintro ⟨e,j⟩ f
  rw [refineBy,comp_apply,lift_at,comp_apply,subs_apply,e,show p ⋅ x = I from j,identity_apply]

end Refinement

namespace Two
local notation "F" => K ⋅ I
local notation "Q" => embed Behavior.boolCast

def check := SEMI ◆ E ⋅ I ◆ E ⋅ I
def bit := refineBy Q check

theorem check_test : Test check := semi_test.pull _

theorem cast : Q ◆ Q = Q := by
  have j : V ⋅ Q = Q := by rw [app_embed]; exact congrArg embed Behavior.closure_boolCast
  apply ext_app; intro x; rw [comp_apply,idempotent j]

theorem context : Context bit := Refinement.context cast check_test

theorem check_at (x : Completion) : check ⋅ x = SEMI ⋅ (x ⋅ I ⋅ I) := by
  rw [check,comp_apply,comp_apply,evaluate_at,evaluate_at]

theorem boolean : Admits bit x ↔ x = K ∨ x = F := by
  have e : embed Behavior.falseSelector = F := by rw [app_embed]; rfl
  rw [bit,Refinement.exactly check_test,bool_fixed_iff,Pass,check_at]
  constructor
  · rintro ⟨⟨y,rfl,h⟩,i⟩
    rcases h with rfl|rfl|rfl|rfl
    · rw [bot_apply,bot_apply,semi_bottom] at i; exact (bot_ne_id i).elim
    · exact .inl rfl
    · exact .inr e
    rw [top_apply,top_apply,completed_semi_fixed_iff.mpr (.inr (.inr rfl))] at i
    exact (top_ne_id i).elim
  rintro (rfl|rfl)
  · exact ⟨⟨_,rfl,.inr (.inl rfl)⟩,by rw [k_apply,semi_identity]⟩
  exact ⟨⟨_,e.symm,.inr (.inr (.inl rfl))⟩,by rw [k_apply,identity_apply,semi_identity]⟩

theorem separate : ¬ ∃ r, Code r ∧ ∀ x, Has r x ↔ Admits bit x := by
  rintro ⟨r,a,j⟩
  have i := a.cross ((j _).mpr (boolean.mpr (.inl rfl))) ((j _).mpr (boolean.mpr (.inr rfl)))
  rw [j,bit,Refinement.exactly check_test] at i
  have k := i.2
  rw [Pass,check_at,bot_apply,bot_apply,semi_bottom] at k
  exact bot_ne_id k

theorem compare : bit ⋅ f ≤ bit ⋅ g ↔ f ⋅ K ≤ g ⋅ K ∧ f ⋅ F ≤ g ⋅ F := by
  rw [context.action.compare context.idem]
  change (∀ x, Admits bit x → _) ↔ _
  simp only [boolean,or_imp,forall_and,forall_eq]

def casesOn (x y : Completion) := E ⋅ y ◆ E ⋅ x

theorem eliminate {P : Completion → Completion → Prop} (l : P K x) (m : P F y) :
    ∀ z, Admits bit z → P z (casesOn x y ⋅ z) := by
  intro z i
  rw [casesOn,comp_apply,evaluate_at,evaluate_at]
  rcases boolean.mp i with rfl|rfl
  · rwa [k_apply]
  rwa [k_apply,identity_apply]

end Two
end Domain
end Dependent
end Hstar.Observation.Completion
