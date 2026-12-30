module

public import Hstar.Oracle.WorkReplay
import Hstar.Oracle.CompletedOrder

/-! # Short and expanded routes to the same callback equation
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
local notation "R" => Fusion.callback
local notation "S" => Term.s
local notation "q" => S ▹ I
local notation "c" => R ◆ (S ▹ I)

def directCallback : Test where
  known := []
  trace := [.row Menu.callbacks ⟨3,by decide⟩ I BOT]
  goal := .eq (Y ▹ (c)) (R ▹ (Y ◆ I))
  seeds := True.intro
  ready := ⟨True.intro,.head _⟩

def expandedCallback : Test where
  known := []
  trace := [.row Menu.callbacks ⟨1,by decide⟩ I BOT,
    .row Menu.transport ⟨2,by decide⟩ R (q),
    .row Menu.transport ⟨3,by decide⟩ I BOT,
    .apply R (Y ▹ (q)) (Y ◆ I),
    .chain (Y ▹ (c)) (R ▹ (Y ▹ (q))) (R ▹ (Y ◆ I))]
  goal := directCallback.goal
  seeds := True.intro
  ready := ⟨True.intro,.head _,True.intro,.head _,⟨.tail _ (.tail _ (.head _)),.head _⟩,.head _⟩

def guardedFailure : Test where
  known := [strict I]
  trace := [.row Menu.live ⟨0,by decide⟩ BOT BOT,
    .row Menu.conditional ⟨2,by decide⟩ I R,
    .row Menu.notUnique ⟨2,by decide⟩ (Fusion.whenStrict I R) BOT]
  goal := .nle TOP (Y ▹ Fusion.whenStrict I R)
  seeds := by
    change app (Completion.embed (Algebra.denote I)) _ = _
    rw [identity_apply]
  ready := ⟨True.intro,⟨.tail _ (.head _),.head _⟩,.head _,.head _⟩

end Replay

end Hstar.Observation.Completion.Reflection.Work
