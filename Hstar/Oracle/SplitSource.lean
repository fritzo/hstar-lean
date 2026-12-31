module

public import Hstar.Oracle.TypeSource
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LaxTest

/-! # Partial images that admit their own values as indices

The condition is precisely idempotence of the restriction on functions.
The two parameters of a source can be tested by ordinary comparisons.
-/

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
namespace Source
variable (D : Source) {f g b c x : Completion}

def Split := ∀ x, D.Has x → Pass D.gate x ∧ D.read ⋅ x = x

theorem split_iff : D.Split ↔ D.observe ◆ D.observe = D.observe := by
  have e : D.observe ◆ D.observe = D.observe ↔ ∀ f x, D.Has x → D.observe ⋅ f ⋅ x = f ⋅ x := by
    constructor
    · intro j f
      apply D.eq_iff.mp
      rw [← comp_apply,j]
    intro j
    apply ext_app
    intro f
    rw [comp_apply]
    exact D.eq_iff.mpr (j f)
  rw [e]
  constructor
  · intro h f x k
    obtain ⟨i,j⟩ := h x k
    rw [observe_at,i.read,comp_apply,j]
  intro h x k
  have t := h (K ⋅ I) x k
  rw [observe_at,keep_apply,comp_apply,k_apply,k_apply] at t
  have a : Pass D.gate x := by
    rcases test_iff.mp D.test x with z|z|z
    · rw [z,bot_apply] at t
      exact (bot_ne_id t).elim
    · exact z
    rw [z,top_apply] at t
    exact (top_ne_id t).elim
  have i := h I x k
  rw [observe_at,a.read,comp_apply,identity_apply,identity_apply] at i
  exact ⟨a,i⟩

variable {D}
namespace Split
variable (h : D.Split)
include h

theorem has : D.Has x ↔ Pass D.gate x ∧ D.read ⋅ x = x :=
  ⟨h x,fun k => ⟨x,k.1,k.2⟩⟩

theorem at_member (e : D.Has x) (f : Completion) : D.observe ⋅ f ⋅ x = f ⋅ x := by
  obtain ⟨i,j⟩ := h x e
  rw [observe_at,i.read,comp_apply,j]

theorem idem (f : Completion) : D.observe ⋅ (D.observe ⋅ f) = D.observe ⋅ f :=
  D.eq_iff.mpr fun _ k => h.at_member k f

def restriction (h : D.Split) : Projection := ⟨D.observe,h.idem⟩

end Split

theorem checked_split {p : Completion} (a : Test p) : (checked a).Split := fun x i =>
  ⟨(checked_iff _).mp i,identity_apply x⟩

theorem image_split (a : Projection) : (image a.pr).Split := fun _ i =>
  ⟨k_apply ..,(retract_iff _).mp i⟩

theorem test_order {p : Completion} (k : p ≤ B ◆ p) : Test p := (Choice.rows p).mp k

def fromOrder (p a : Completion) (k : p ≤ B ◆ p) : Source := ⟨p,a,test_order k⟩

theorem finite_conditions (p a : Completion) (k : p ≤ B ◆ p) :
    (fromOrder p a k).Split ↔
    let r := S ⋅ p ◆ (C ⋅ B ⋅ a)
    r ◆ r = r := (fromOrder p a k).split_iff

end Source
end Dependent
end Hstar.Observation.Completion
