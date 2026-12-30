module

import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.LoopCollect
import Hstar.Oracle.OrbitData

/-! # Decoder outputs already suffice for the power sort
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Generation Shallow Shallow.Splits DataTerms
open Reflection.Finite (Alphabet)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
variable {z s k : Completion}

def lens (k : Completion) : ℕ → Completion
  | 0 => inspect I I BOT
  | n+1 => inspect I BOT (Splits.probe k n)

theorem lens_at (k x : Completion) (n : ℕ) :
    app (lens k n) (app k x) = app (Splits.probe k n) x := by
  cases n <;> simp only [lens,Splits.probe,inspect,comp_apply,identity_apply]

theorem lens_join (k : Completion) (n : ℕ) {ι : Type} (f : ι → Completion) :
    app (lens k n) (⨆ i, f i) = ⨆ i, app (lens k n) (f i) := by
  cases n <;> simp only [lens,inspect,comp_apply,identity_apply,Trees.casesOf,box_at,iSup_app_left]

/-- The first case analysis is the only use of the input.
Later decoding may duplicate the predecessor. -/
theorem decoder_power (h : OrbitSplit z s k) : Upper.Sufficient z s k := by
  apply Upper.realizes_iff.mpr
  intro n d
  have w := app_mono (le_refl (lens k n)) d
  dsimp only [Upper.span] at w
  rw [lens_at,h.probe_run,ite_eq_left rfl,lens_join] at w
  have bad : I ≤ BOT := by
    refine w.trans (iSup_le fun i => ?_)
    rw [lens_at,h.probe_run,ite_eq_right (Ne.symm i.property)]
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm bad (embed_bot_le _)))

theorem unboxed {a : Alphabet} (h : a.OrbitValid) :
    Represents a (Term.comp .j a.k) :=
  order a.k (decoder_power h.toOrbitSplit)

end Loop

end Hstar.Observation.Completion.Reflection
