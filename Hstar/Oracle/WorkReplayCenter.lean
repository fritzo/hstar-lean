module

public import Hstar.Oracle.WorkReplay
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Detect two different bits of the same finite program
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

local notation "F" => Center.canonicalize
local notation "a" => MaskStream.zero
local notation "P" => MaskStream.putR ▹ I
local notation "Q" => MaskStream.readR ▹ (P)
local notation "ic" => Completion.embed (Algebra.denote I)

theorem firstEmpty : (Claim.le ((P) ▹ I) BOT).True := by
  simp only [Claim.True,value_app]
  change app (app v(MaskStream.putR) ic) ic ≤ v(BOT)
  apply le_of_app_le
  intro x
  apply le_of_app_le
  intro y
  rw [MaskStream.putR_at,identity_apply,identity_apply,DataTerms.value_bot,bot_apply,bot_apply,bot_apply]

theorem secondFull : (Claim.nle ((Q) ▹ I) BOT).True := by
  simp only [Claim.True,value_app]
  change ¬ app (app v(MaskStream.readR) (app v(MaskStream.putR) ic)) ic ≤ v(BOT)
  rw [MaskStream.right,identity_apply,DataTerms.value_bot]
  exact fun h => MaskStream.id_ne (le_antisymm h (embed_bot_le _))

theorem below : (Claim.le (P) I).True := by
  simp only [Claim.True,value_app]
  exact MaskStream.right_le (le_refl ic)

def emptyBit : Test where
  known := [.le (P) I,.le ((P) ▹ I) BOT]
  trace := [.row Menu.access ⟨2,by decide⟩ (P) BOT]
  goal := .nle a (F ▹ (P))
  seeds := ⟨below,firstEmpty⟩
  ready := ⟨⟨.head _,.tail _ (.head _)⟩,.head _⟩

def fullBit : Test where
  known := [.le (P) I,.nle ((Q) ▹ I) BOT]
  trace := [.row Menu.access ⟨4,by decide⟩ (P) BOT,
    .row Menu.access ⟨0,by decide⟩ (Q) BOT]
  goal := .le a (F ▹ (Q))
  seeds := ⟨below,secondFull⟩
  ready := ⟨.head _,⟨.head _,.tail _ (.tail _ (.head _))⟩,.head _⟩

end Replay

end Hstar.Observation.Completion.Reflection.Work
