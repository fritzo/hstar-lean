module

public import Hstar.Oracle.WorkReplay
public import Hstar.Oracle.WorkDirectPlans

/-! # Two actual rows of each direct foundation for the same comprehension task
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

def logic (a : Direct.Plan) : Block :=
  (Block.mk _ (Direct.model false a)).drop Alias.background.length

def obligation (a : Direct.Plan) : List Step :=
  [.row (logic a) ⟨1,by change 1 < 16; decide⟩ I BOT,.row (logic a) ⟨14,by change 14 < 16; decide⟩ (zero I) BOT]

def named : Test where
  known := []
  trace := obligation (Direct.small false)
  goal := proves (Alias.request ▹ zero I)
  seeds := True.intro
  ready := ⟨True.intro,.head _,.head _⟩

def expanded : Test where
  known := []
  trace := obligation Direct.plain
  goal := proves (Alias.key (Direct.plain Flat.Annihilator.collectRule)
    Flat.Annihilator.collectRule.output (assign (zero I) BOT))
  seeds := True.intro
  ready := ⟨True.intro,.head _,.head _⟩

theorem sameRequest {s : Bundle} (h : Alias.background ⊆ s) :
    Proves s named.goal ↔ Proves s expanded.goal := by
  exact Alias.exchange h (Direct.small false Annihilator.collectRule)
    (assign (zero I) BOT) (.fact () Annihilator.collectRule.output)

end Replay

end Hstar.Observation.Completion.Reflection.Work
