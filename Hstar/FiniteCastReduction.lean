module

public import Hstar.Bool
public import Hstar.Bohm.Strictness
import Hstar.BinarySelectors
import Hstar.Semi.Repair
import Hstar.CombinatorEquations
import Hstar.Div
import Hstar.Semi

/-!
# Deterministic reduction of three casts on finite normal trees

Return a single tag. The arguments are already finite Böhm trees, possibly
containing joins. No normalization procedure for arbitrary terms is assumed.
-/

@[expose] public section

namespace Hstar.FiniteCastReduction

open Observation (Behavior)
open Observation.Behavior
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "F" => falseSelector
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

inductive Result where
  | bot | top | identity | first | second
  deriving DecidableEq, Repr

def Result.denote : Result → Behavior
  | .bot => BOT
  | .top => TOP
  | .identity => I
  | .first => K
  | .second => F

def dead (b : Bohm 0) : Bool := (Bohm.kon b).strictHeads (b.weight + 1)

theorem dead_iff (b : Bohm 0) : dead b = true ↔ b.denote Fin.elim0 = BOT := by
  rw [dead, ← Bohm.denote_kon_apply Fin.elim0 b BOT]
  exact strictHeads_iff b.kon

def reduceDiv (b : Bohm 0) : Result := if dead b then .bot else .top

def reduceSemi (b : Bohm 0) : Result :=
  if dead b then .bot else if identityCompare b.weight b then .identity else .top

theorem reduceDiv_eq (b : Bohm 0) :
    (reduceDiv b).denote = app div (b.denote Fin.elim0) := by
  unfold reduceDiv
  classical
  simp only [dead_iff]
  split
  · rename_i h
    rw [h, div_bot]; rfl
  · rename_i h
    rcases div_range (b.denote Fin.elim0) with hb | ht
    · exact False.elim (h (le_bot_iff.mp ((le_div _).trans_eq hb)))
    · exact ht.symm

theorem reduceSemi_eq (b : Bohm 0) :
    (reduceSemi b).denote = app semiCandidate (b.denote Fin.elim0) := by
  unfold reduceSemi
  classical
  simp only [dead_iff, identityCompare_iff _ _ le_rfl]
  split
  · rename_i h
    rw [h, semiCandidate_bot]; rfl
  · rename_i h
    split
    · exact (semiCandidate_eq_identity_of_le h ‹_›).symm
    · exact (semiCandidate_raise ‹_›).symm

def diagonal (b : Bohm 0) : Bohm 0 := .lam ((b.etaBody 2).rename fun _ => 0)

def swap (b : Bohm 0) : Bohm 0 :=
  .lam (.lam ((b.etaBody 2).rename fun i => Fin.rev i))

theorem swap_apply (b : Bohm 0) (x y : Behavior) :
    app (app ((swap b).denote Fin.elim0) x) y = app (app (b.denote Fin.elim0) y) x := by
  rw [swap, Bohm.denote_lam_apply, Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_etaBody]
  rfl

def belowJoin (b : Bohm 0) : Bool := identityCompare (diagonal b).weight (diagonal b)

theorem belowJoin_iff (b : Bohm 0) : belowJoin b = true ↔ b.denote Fin.elim0 ≤ J := by
  have he : (diagonal b).denote Fin.elim0 = app (Algebra.denote .w) (b.denote Fin.elim0) := by
    apply Observation.Behavior.ext
    intro z
    rw [diagonal, Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_etaBody,
      selectorDiagonal_apply]
    rfl
  rw [belowJoin, identityCompare_iff _ _ le_rfl, he, diagonal_le_identity_iff]

def reduceBool (b : Bohm 0) : Result :=
  if dead b then .bot
  else if belowJoin b then
    if b.strictHeads b.weight then .first
    else if (swap b).strictHeads (swap b).weight then .second
    else .top
  else .top

private theorem strict_iff {f : Behavior} (h : f ≤ J) :
    app f BOT = BOT ↔ f ≤ K := by
  constructor
  · intro e
    apply (rawBoool_extensive f).trans
    apply rawBoool_le_k h
    apply Observation.Behavior.ext
    intro x
    rw [rightSlice_apply, e, bot_apply]
  · intro le
    apply le_bot_iff.mp
    apply le_of_app_le
    intro x
    rw [bot_apply]
    exact (app_mono (app_mono le le_rfl) le_rfl).trans_eq (k_apply _ _)

private theorem swapped_iff (b : Bohm 0) (h : b.denote Fin.elim0 ≤ J) :
    app ((swap b).denote Fin.elim0) BOT = BOT ↔ b.denote Fin.elim0 ≤ F := by
  constructor
  · intro e
    apply (rawBoool_extensive _).trans
    apply rawBoool_le_false h
    apply Observation.Behavior.ext
    intro x
    rw [leftSlice_apply, ← swap_apply, e]
  · intro le
    apply le_bot_iff.mp
    apply le_of_app_le
    intro x
    rw [swap_apply, bot_apply]
    exact (app_mono (app_mono le le_rfl) le_rfl).trans_eq (falseSelector_apply _ _)

private theorem classified {f : Behavior} (live : f ≠ BOT) :
    (app boolCast f = K ↔ f ≤ K) ∧ (app boolCast f = F ↔ f ≤ F) ∧
    (¬ f ≤ K → ¬ f ≤ F → app boolCast f = TOP) := by
  have hk : app boolCast f ≤ K ↔ f ≤ K :=
    ⟨(boolCast_extensive f).trans, fun h => (app_mono le_rfl h).trans_eq boolCast_k⟩
  have hf : app boolCast f ≤ F ↔ f ≤ F :=
    ⟨(boolCast_extensive f).trans, fun h => (app_mono le_rfl h).trans_eq boolCast_false⟩
  rw [← hk, ← hf]
  rcases boolCast_range f with e | e | e | e
  · rw [e]
    exact ⟨⟨fun h => h.le, fun h => h.antisymm _root_.le_top⟩,
      ⟨fun h => h.le, fun h => h.antisymm _root_.le_top⟩, fun _ _ => rfl⟩
  · rw [e]
    exact ⟨iff_of_true rfl le_rfl, ⟨fun h => h.le, fun h => (not_k_le_f h).elim⟩,
      fun h => (h le_rfl).elim⟩
  · rw [e]
    exact ⟨⟨fun h => h.le, fun h => (not_f_le_k h).elim⟩, iff_of_true rfl le_rfl,
      fun _ h => (h le_rfl).elim⟩
  · exact (live e).elim

theorem reduceBool_eq (b : Bohm 0) :
    (reduceBool b).denote = app boolCast (b.denote Fin.elim0) := by
  classical
  simp only [reduceBool, dead_iff, belowJoin_iff, strictHeads_iff]
  split
  · rename_i h
    rw [h, boolCast_bot]; rfl
  rename_i hn
  obtain ⟨hk, hf, ht⟩ := classified hn
  split
  · rename_i h
    simp only [strict_iff h, swapped_iff b h]
    split
    · exact (hk.mpr ‹_›).symm
    split
    · exact (hf.mpr ‹_›).symm
    · exact (ht ‹_› ‹_›).symm
  · rename_i h
    exact (ht (fun l => h (l.trans k_le_join)) (fun l => h (l.trans false_le_join))).symm

end Hstar.FiniteCastReduction
