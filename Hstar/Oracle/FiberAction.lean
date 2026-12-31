module

public import Hstar.Oracle.SplitSource
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Acting on sections one fiber at a time

A split source turns pointwise operations on the represented domain
into actual equalities of closed programs. Restriction acts as identity.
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

def act (b : Completion) := D.observe ◆ (S ⋅ b)

def product (b c : Completion) := keep (B ◆ b) c

theorem product_at (b c x : Completion) : product b c ⋅ x = (b ⋅ x) ◆ (c ⋅ x) := by
  rw [product,keep_apply,comp_apply]
  rfl

theorem act_at (b f : Completion) : D.act b ⋅ f = D.observe ⋅ (keep b f) :=
  comp_apply ..

theorem act_le : D.act b ≤ D.act c ↔ ∀ x, D.Has x → b ⋅ x ≤ c ⋅ x := by
  constructor
  · intro h x i
    apply le_of_app_le
    intro y
    have k := app_mono h (le_refl (K ⋅ y))
    rw [act_at,act_at,D.le_iff] at k
    simpa only [keep_apply,k_apply] using k x i
  intro h
  apply le_of_app_le
  intro f
  rw [act_at,act_at,D.le_iff]
  intro x i
  rw [keep_apply,keep_apply]
  exact app_mono (h x i) le_rfl

theorem act_eq : D.act b = D.act c ↔ ∀ x, D.Has x → b ⋅ x = c ⋅ x := by
  simp only [le_antisymm_iff,act_le,forall_and]

theorem unit : D.act (K ⋅ I) = D.observe := by
  apply ext_app
  intro f
  rw [act_at,D.eq_iff]
  intro x _
  rw [keep_apply,k_apply,identity_apply]

theorem act_join (b c : Completion) : D.act (b ⊔ c) = D.act b ⊔ D.act c := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  simp only [sup_app,act_at,observe_at,keep_apply,comp_apply]
  rcases test_iff.mp D.test x with k|k|k <;>
    simp only [k,bot_apply,top_apply,identity_apply,sup_idem]

variable {D}
namespace Split
variable (s : D.Split)
include s

theorem eval (i : D.Has x) (b f : Completion) : D.act b ⋅ f ⋅ x = b ⋅ x ⋅ (f ⋅ x) := by
  rw [act_at,s.at_member i,keep_apply]

theorem comp (b c : Completion) : D.act b ◆ D.act c = D.act (product b c) := by
  apply ext_app
  intro f
  rw [comp_apply,D.act_at,D.act_at (product ..),D.eq_iff]
  intro x i
  rw [keep_apply,keep_apply,s.eval i,product_at,comp_apply]

theorem idem_iff : D.act b ◆ D.act b = D.act b ↔
    ∀ x, D.Has x → (b ⋅ x) ◆ (b ⋅ x) = b ⋅ x := by
  rw [s.comp,D.act_eq]
  simp only [product_at]

theorem left (b : Completion) : D.observe ◆ D.act b = D.act b := by
  apply ext_app
  intro f
  rw [comp_apply,act_at,s.idem]

theorem right (b : Completion) : D.act b ◆ D.observe = D.act b := by
  apply ext_app
  intro f
  rw [comp_apply,act_at,act_at,D.eq_iff]
  intro x i
  rw [keep_apply,keep_apply,s.at_member i]

end Split
end Source
end Dependent
end Hstar.Observation.Completion
