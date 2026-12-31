module

public import Hstar.Oracle.TestBand
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RestrictedDomain
import Hstar.Oracle.StackOrder

/-! # The fixed points of composition are exactly the three test outcomes

The two directions compare with identity via finite observation stacks.
Neither requires a program computing the closure onto the three outcomes.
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

variable {p : Completion}

theorem below_B (h : p ≤ B ⋅ p) : p = TOP ∨ p ≤ I := by
  have a (x y : Completion) : p ⋅ x ⋅ y ≤ p ⋅ (x ⋅ y) := by
    have k := app_mono (app_mono h (le_refl x)) (le_refl y)
    exact k.trans_eq (comp_apply ..)
  have e := a BOT TOP
  rw [bot_apply] at e
  rcases extreme e with z | t
  · right
    have k (x : Completion) (l : List Code) : run (p ⋅ x) l ≤ p ⋅ run x l := by
      induction l generalizing x with
      | nil => exact le_rfl
      | cons _ _ ih => exact (run_mono (a _ _) _).trans (ih _)
    apply le_of_app_le
    intro x
    rw [identity_apply,stack_order]
    intro l b j
    have u := k x l
    rw [j,z] at u
    exact b (le_antisymm u (embed_bot_le _))
  exact .inl (le_antisymm (le_embed_top _) (top_of_bot t.ge))

theorem above_B (h : B ⋅ p ≤ p) : p = BOT ∨ I ≤ p := by
  have a (x y : Completion) : p ⋅ (x ⋅ y) ≤ p ⋅ x ⋅ y :=
    (comp_apply p x y).ge.trans (app_mono (app_mono h le_rfl) le_rfl)
  have e := a TOP BOT
  rw [top_apply] at e
  have q := e.trans (app_mono e (le_refl BOT))
  rcases double_bot q with t | z
  · right
    have k (x : Completion) (l : List Code) : p ⋅ run x l ≤ run (p ⋅ x) l := by
      induction l generalizing x with
      | nil => exact le_rfl
      | cons _ _ ih => exact (ih _).trans (run_mono (a _ _) _)
    have live' (x : Completion) (i : x ≠ BOT) : p ⋅ x ≠ BOT := by
      obtain ⟨n,r⟩ := expose i
      intro j
      have u := k x (List.replicate n Code.top)
      rw [r,t,j,run_bot] at u
      exact bot_ne_top (le_antisymm (embed_bot_le _) u)
    apply le_of_app_le
    intro x
    rw [identity_apply,stack_order]
    intro l b j
    exact live' _ b (le_antisymm ((k _ _).trans_eq j) (embed_bot_le _))
  exact .inl (le_antisymm (bot_of_top z) (embed_bot_le _))

theorem composition_iff : B ⋅ p = p ↔ p = BOT ∨ p = I ∨ p = TOP := by
  constructor
  · intro h
    rcases below_B h.ge with t | l
    · exact .inr (.inr t)
    exact (above_B h.le).imp_right fun k => .inl (le_antisymm l k)
  rintro (rfl|rfl|rfl) <;> apply ext_app <;> intro f <;> apply ext_app <;> intro x <;>
    change comp _ _ ⋅ x = _ <;> rw [comp_apply] <;>
    simp only [bot_apply,identity_apply,top_apply]

theorem composition_semi (p : Completion) : B ⋅ p = p ↔ SEMI ⋅ p = p :=
  composition_iff.trans completed_semi_fixed_iff.symm

theorem composition_test : B ◆ p = p ↔ Test p := by
  rw [test_iff]
  constructor
  · intro h x
    exact composition_iff.mp ((comp_apply ..).symm.trans (congrArg (app · x) h))
  intro h
  apply ext_app
  intro x
  rw [comp_apply]
  exact composition_iff.mpr (h x)

end Dependent
end Hstar.Observation.Completion
