module

public import Hstar.Oracle.SamplingSubstitution
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.UniqueFix

/-! # Transport recursion through an observation without assuming strictness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Fusion
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app
local notation "S" => Completion.embed (Algebra.denote Term.s)
local notation "B" => Completion.embed (Algebra.denote Term.b)
local notation "K" => Completion.embed (Algebra.denote Term.k)
variable {f g r : Completion}
theorem forward (h : r ◆ f ≤ (r ◆ g) ◆ r) : r ▹ (Y ▹ f) ≤ Y ▹ (r ◆ g) := by
  apply app_Y_le
  intro n
  have k := UniqueFix.unfold (r ◆ g)
  induction n with
  | zero =>
    rw [iter]
    refine le_trans ?_ k.ge
    rw [comp_apply]
    exact app_mono le_rfl (embed_bot_le _)
  | succ n ih =>
    rw [iter,← comp_apply]
    exact (app_mono h le_rfl).trans ((comp_apply ..).le.trans
      ((app_mono le_rfl ih).trans k.ge))

theorem backward (h : (r ◆ g) ◆ r ≤ r ◆ f) : Y ▹ (r ◆ g) ≤ r ▹ (Y ▹ f) := by
  apply Y_le
  rw [← comp_apply]
  have e := app_mono h (le_refl (Y ▹ f))
  rwa [comp_apply r f,← UniqueFix.unfold] at e

theorem equality (h : (r ◆ g) ◆ r = r ◆ f) : Y ▹ (r ◆ g) = r ▹ (Y ▹ f) :=
  le_antisymm (backward h.le) (forward h.ge)

theorem point (f : Completion) : Y ▹ (S ▹ f) = Y ◆ f := by
  apply le_antisymm
  · apply Y_le
    apply le_of_app_le
    intro x
    rw [subs_apply,comp_apply]
    exact (UniqueFix.unfold _).ge
  apply le_of_app_le
  intro x
  rw [comp_apply]
  apply Y_le
  have e := congrArg (fun z => app z x) (UniqueFix.unfold (S ▹ f))
  exact (e.trans (subs_apply ..)).ge

theorem lift (h : Samples.Substitution r) (f : Completion) :
    (r ◆ (S ▹ f)) ◆ r = r ◆ S ▹ f := by
  apply ext_app
  intro x
  simp only [comp_apply]
  exact h _ _

theorem post (h : Samples.Substitution r) (f : Completion) :
    (r ◆ (B ▹ f)) ◆ r = r ◆ B ▹ f := by
  apply ext_app
  intro x
  rw [comp_apply,comp_apply,comp_apply]
  exact h.post _ _

theorem solve (h : Samples.Substitution r) (f : Completion) :
    Y ▹ (r ◆ S ▹ f) = r ▹ (Y ◆ f) := by
  rw [equality (lift h f),point]

end Fusion

end Hstar.Observation.Completion.Reflection.Work
