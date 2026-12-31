module

public import Hstar.Oracle.FiberAction
public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Least points, closure and uniqueness of sections -/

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
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)

variable {D}
namespace Split
variable (s : D.Split)
include s

theorem loop (b : Completion) : Y ⋅ (D.act b) = D.observe ⋅ (Y ◆ b) := by
  have fixed (x : Completion) (i : D.Has x) :
      Y ⋅ D.act b ⋅ x = b ⋅ x ⋅ (Y ⋅ D.act b ⋅ x) :=
    (congrArg (app · x) (UniqueFix.unfold _)).trans (s.eval i ..)
  apply le_antisymm
  · apply Y_le
    rw [act_at,D.le_iff]
    intro x i
    rw [keep_apply,s.at_member i,comp_apply]
    exact (UniqueFix.unfold _).ge
  conv_rhs => rw [UniqueFix.unfold]
  rw [act_at,D.le_iff]
  intro x i
  rw [keep_apply,comp_apply,← fixed x i]
  exact Y_le (fixed _ i).ge

theorem loop_at (b : Completion) (i : D.Has x) : Y ⋅ D.act b ⋅ x = Y ⋅ (b ⋅ x) := by
  rw [s.loop,s.at_member i,comp_apply]

theorem unique (h : ∀ x, D.Has x → UniqueFix (b ⋅ x)) : UniqueFix (D.act b) := by
  apply UniqueFix.iff_upper.mpr
  intro f u
  apply u.trans
  rw [s.loop,act_at,D.le_iff]
  intro x i
  have a := app_mono u (le_refl x)
  rw [s.eval i] at a
  rw [keep_apply,comp_apply]
  exact app_mono le_rfl ((h _ i).upper a) |>.trans_eq (UniqueFix.unfold _).symm

theorem closure (b : Completion) : V ⋅ (D.act b) ◆ D.observe = D.act (V ◆ b) := by
  apply ext_app
  intro f
  rw [comp_apply,act_at]
  apply le_antisymm
  · apply closure_le
    · rw [D.le_iff]
      intro x _
      rw [keep_apply,comp_apply]
      exact le_closure ..
    rw [act_at,D.le_iff]
    intro x i
    rw [keep_apply,s.at_member i,keep_apply,comp_apply]
    exact map_closure_le ..
  let w := V ⋅ D.act b ⋅ (D.observe ⋅ f)
  have l : D.observe ⋅ f ≤ w := le_closure ..
  have j : D.act b ⋅ w ≤ w := map_closure_le ..
  have r : D.observe ⋅ w ≤ w := by
    have k : D.observe ⋅ w ≤ D.act b ⋅ w ⊔ D.observe ⋅ f := by
      have e : w = D.act b ⋅ w ⊔ D.observe ⋅ f := by
        refine le_antisymm (closure_le le_sup_right ?_) (sup_le j l)
        exact (app_mono le_rfl (sup_le j l)).trans le_sup_left
      conv_lhs => rw [e]
      have u : D.observe ⋅ (D.act b ⋅ w ⊔ D.observe ⋅ f) =
          D.act b ⋅ w ⊔ D.observe ⋅ f := by
        rw [act_at]
        have jn (a c : Completion) :
            D.observe ⋅ (a ⊔ c) = D.observe ⋅ a ⊔ D.observe ⋅ c := by
          apply ext_app
          intro y
          simp only [observe_at,keep_apply,comp_apply,sup_app]
          rcases test_iff.mp D.test y with q|q|q <;>
            simp only [q,bot_apply,top_apply,identity_apply,sup_idem]
        rw [jn,s.idem,s.idem]
      exact u.le
    exact k.trans (sup_le j l)
  apply le_trans _ r
  rw [D.le_iff]
  intro x i
  rw [keep_apply,comp_apply]
  apply closure_le
  · have a := app_mono l (le_refl x)
    rwa [s.at_member i] at a
  have a := app_mono j (le_refl x)
  rwa [s.eval i] at a

end Split
end Source
end Dependent
end Hstar.Observation.Completion
