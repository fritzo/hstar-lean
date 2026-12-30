module

public import Hstar.Oracle.WorkCoverSpec
public import Hstar.Oracle.WorkReplace
public import Hstar.Oracle.WorkDirectPlans
import Hstar.Oracle.WorkDirectTransfer

/-! # Exact replacement of the comprehension request with arbitrary additional rules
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
namespace Cover
open Shallow.Basis (hd_pair tl_pair push_at)

open Direct (support small row)
open UnaryHorn (Clause)
open Annihilator (collectRule)

def before (b f : Bool) :=
  Alias.background ++ support ++
    ((Direct.list b).take 10).map (fun c => row (small f c) c)
def lastRow (f : Bool) := [row (small f Double.separation) Double.separation]
def old (f : Bool) := [row (small f collectRule) collectRule]
def theory (b f : Bool) := before b f ++ collect ++ lastRow f

theorem partition (b f : Bool) :
    Direct.theory b (small f) = before b f ++ old f ++ lastRow f := by
  rw [before,List.append_assoc,List.append_assoc]
  rfl

theorem model (b f : Bool) : Certified (theory b f) := by
  have h := Direct.model b (small f)
  rw [partition] at h
  exact ((h.sub (fun _ i => List.mem_append_left _ (List.mem_append_left _ i))).append
    collect_ok).append (h.sub (fun _ i => List.mem_append_right _ i))

variable {s : Bundle} {f : Bool} (d : Alias.background ⊆ s)
include d

theorem old_new (j : collect ⊆ s) : Replays (old f) s := by
  intro c m σ
  obtain rfl := List.mem_singleton.mp m
  refine ⟨_,j (.head _),?_,?_⟩ <;> rw [Direct.namedRequest]
  · rfl
  exact Or.inr ⟨_,_,rfl,rfl,Alias.basic d (split (σ 0))⟩

theorem new_old (j : old f ⊆ s) : Replays collect s := by
  intro c m σ
  obtain rfl := List.mem_singleton.mp m
  refine ⟨_,j (.head _),?_,?_⟩ <;> rw [Direct.namedRequest]
  · rfl
  exact Or.inr ⟨_,_,rfl,rfl,.symm (Alias.basic d (split (σ 0)))⟩

omit d

theorem exact (b f : Bool) (t : Bundle) (c : Claim) :
    Proves (Direct.theory b (small f) ++ t) c ↔ Proves (theory b f ++ t) c := by
  rw [partition,theory]
  constructor
  · apply Replays.apply
    refine ((Replays.append (.same ?_) (old_new ?_ ?_)).append (.same ?_)).append (.same ?_)
    all_goals intro x i; simp only [before,List.mem_append] at *; tauto
  apply Replays.apply
  refine ((Replays.append (.same ?_) (new_old (f := f) ?_ ?_)).append (.same ?_)).append (.same ?_)
  all_goals intro x i; simp only [before,List.mem_append] at *; tauto

theorem arithmetic (b f : Bool) {t : Bundle} (m : Certified t)
    {Γ : Power.Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves (theory b f ++ t) (target q)) ∧
    (Proves (theory b f ++ t) (target q) → ∀ ρ : Power.Env Γ, q.trueAt ρ) := by
  rw [← exact]
  exact Direct.arithmetic (b := b) (a := small f) (fun _ i => List.mem_append_left _ i)
    ((Direct.model b _).append m) q

end Cover

end Hstar.Observation.Completion.Reflection.Work
