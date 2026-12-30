module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.KernelPower
public import Hstar.Oracle.Profile
public import Hstar.Archive.PlotkinRE
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A finite program embedding the entire completion in canonical names of sets

The code of a value records which finite tests vanish there. This is an
order embedding, even when the input has no finite spelling.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ProfileInjection

open ClosedLambda (termOf denote_termOf)
open DataTerms (value value_app value_comp)
open PartrecCompiler (num encodeTerm_surjective)
open Quoting (EVAL EVAL_quote)
open PlotkinFlat (decP decP_num)
open Kernel (project extent reprSet)
local notation "BOT" => embed (⊥ : Behavior)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def evaluate := termOf EVAL ◆ termOf decP

theorem evaluate_at (n : ℕ) :
    app (value evaluate) (embed (num n)) = embed (Profile.val n) := by
  obtain ⟨t,rfl⟩ := encodeTerm_surjective n
  rw [evaluate,value_comp,comp_apply,value,value,denote_termOf,denote_termOf,
    app_embed,app_embed,decP_num,EVAL_quote,Profile.val_encode]

def normalize := termOf natGuard ◆ (Term.b ▹ Term.div)

theorem normalize_value : value normalize = project := by
  rw [normalize,value_comp,value,value_app,denote_termOf]
  rfl

def code := normalize ◆ (Term.c ▹ evaluate)

theorem canonical (x : Completion) : app project (app (value code) x) = app (value code) x := by
  rw [code,value_comp,normalize_value,comp_apply]
  exact Kernel.idem _

theorem zero_iff (x : Completion) (n : ℕ) :
    n ∈ extent (app (value code) x) ↔ app (embed (Profile.val n)) x = BOT := by
  rw [code,value_comp,normalize_value,comp_apply,Kernel.extent_project,value_app]
  change app (app (app (embed (Algebra.denote Term.c)) (value evaluate)) x) (embed (num n)) = BOT ↔ _
  rw [tran_apply,evaluate_at]

theorem reflects (x y : Completion) :
    app (value code) x ≤ app (value code) y ↔ x ≤ y := by
  refine ⟨fun h => ?_,app_mono le_rfl⟩
  have e := (Kernel.project_order _ _).mp (show
      app project (app (value code) x) ≤ app project (app (value code) y) by
    rwa [canonical,canonical])
  rw [← annihilator_apply_eq_bot, ← iSup_embed_below (annihilator y), iSup_app_left]
  refine le_antisymm (iSup_le fun u => ?_) (embed_bot_le _)
  obtain ⟨n,hu⟩ := Profile.onto u.val
  rw [← hu]
  exact ((zero_iff x n).mp (e ((zero_iff y n).mpr
    (le_annihilator_iff.mp (hu.symm ▸ u.property))))).le

theorem injective : Function.Injective (app (value code)) :=
  fun x y e => le_antisymm ((reflects x y).mp e.le) ((reflects y x).mp e.ge)

end Hstar.Observation.Completion.ProfileInjection
