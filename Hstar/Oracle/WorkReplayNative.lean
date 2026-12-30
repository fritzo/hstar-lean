module

public import Hstar.Oracle.WorkNativeMenu
public import Hstar.Oracle.WorkReplayMasks

/-! # Alternate routes through the support laws and shape consequences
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

def nativeFailure : Test where
  known := negativeMask.known
  trace := [.row Menu.compare ⟨3,by decide⟩ BOT I]
  goal := negativeMask.goal
  seeds := negativeMask.seeds
  ready := ⟨.head _,.head _⟩

def nativeCollapse : Test where
  known := collapseMask.known
  trace := [.row Menu.signs ⟨1,by decide⟩ (K ▹ I) BOT]
  goal := collapseMask.goal
  seeds := collapseMask.seeds
  ready := ⟨.head _,.head _⟩

def exportKey : Test where
  known := []
  trace := [.row Menu.forms ⟨2,by decide⟩ I BOT,.row Menu.requests ⟨0,by decide⟩ (zero I) BOT,
    .row Menu.exports ⟨2,by decide⟩ (Alias.request ▹ zero I) BOT]
  goal := .eq (Y ◆ (Alias.request ▹ zero I)) BOT
  seeds := True.intro
  ready := ⟨True.intro,.head _,.head _,.head _⟩

def exportCover : Test where
  known := []
  trace := [.row Menu.forms ⟨2,by decide⟩ I BOT,.row Menu.collect ⟨0,by decide⟩ (zero I) BOT,
    .row Menu.exports ⟨2,by decide⟩ (Cover.key ▹ (Cover.spec ▹ zero I)) BOT]
  goal := .eq (Y ◆ (Cover.key ▹ (Cover.spec ▹ zero I))) BOT
  seeds := True.intro
  ready := ⟨True.intro,.head _,.head _,.head _⟩

theorem sameExport {s : Bundle} (h : Alias.background ⊆ s) :
    Proves s exportKey.goal ↔ Proves s exportCover.goal := by
  have d := Proves.ap (.refl (.app .b Y)) (Alias.basic h (Cover.split (zero I)))
  exact ⟨fun i => .trans (.symm d) i,fun i => .trans d i⟩

end Replay

end Hstar.Observation.Completion.Reflection.Work
