module

public import Hstar.Oracle.WorkReplay
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # Replay the bridge from failed order through a negative proof key and back
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Replay

local notation "M" => Fusion.mask
local notation "ic" => Completion.embed (Algebra.denote I)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "kc" => Completion.embed (Algebra.denote K)

theorem failure : (Claim.nle I (D ◆ BOT)).True := by
  simp only [Claim.True,value_comp,DataTerms.value_bot]
  intro h
  have j := app_mono h (le_refl ic)
  change app ic ic ≤ app (comp (Completion.embed Behavior.div) bot) ic at j
  rw [identity_apply,comp_apply,bot_apply,Reflection.Complement.div_zero] at j
  exact MaskStream.id_ne (le_antisymm j (embed_bot_le _))

def negativeMask : Test where
  known := [.nle I (D ◆ BOT)]
  trace := [.row Menu.nonzero ⟨1,by decide⟩ BOT I,
    .row Menu.maskFail ⟨0,by decide⟩ BOT I]
  goal := .nle (M I) (M BOT)
  seeds := failure
  ready := ⟨.head _,.head _,.head _⟩

def positiveMask : Test where
  known := [strict D]
  trace := [.row Menu.strict ⟨1,by decide⟩ D BOT,
    .row Menu.maskOrder ⟨0,by decide⟩ I D]
  goal := .le (M D) (M I)
  seeds := by
    change app v(D) v(BOT) = v(BOT)
    rw [DataTerms.value_bot]
    exact Reflection.Complement.div_zero
  ready := ⟨.head _,.head _,.head _⟩

theorem constantLive : (Claim.no .strict (K ▹ I)).True := by
  change ¬ app v(K ▹ I) v(BOT) = v(BOT)
  rw [value_app,DataTerms.value_bot]
  change app (app kc ic) bot ≠ bot
  rw [k_apply]
  exact MaskStream.id_ne

def collapseMask : Test where
  known := [.no .strict (K ▹ I)]
  trace := [.row Menu.maskUnique ⟨1,by decide⟩ (K ▹ I) BOT,
    .row Menu.mask ⟨0,by decide⟩ (K ▹ I) BOT,
    .row Menu.notUnique ⟨14,by decide⟩ (M (K ▹ I)) BOT]
  goal := .eq (M (K ▹ I)) TOP
  seeds := constantLive
  ready := ⟨.head _,True.intro,⟨.head _,.tail _ (.head _)⟩,.head _⟩

end Replay

end Hstar.Observation.Completion.Reflection.Work
