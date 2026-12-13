module

public import Hstar.Oracle.Game
public import Hstar.Oracle.GoalStage
public import Hstar.Oracle.Representation
import Hstar.Oracle.QLessPredicates
import Hstar.Oracle.CompletedLimits

/-! # The alternating subgoal operator has full strength -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num encodeTerm primrec_encodeNum)
open Hstar.PlotkinFlat (quote)
open Behavior (box)

local notation "ap" => Behavior.app
local notation "K" => (Algebra.denote Term.k : Behavior)

variable (d : GoalCode)

def double := lam1 (cst (Algebra.denote .pair) ⋆ (cst d.pack ⋆ v0) ⋆ (cst d.pack ⋆ v0))

theorem double_quote (t : Term) :
    ap d.double (quote t) = Algebra.pair (d.code t) (d.code t) := by
  unfold double Algebra.pair code
  beta

/-- Use the graph compiler with the same alternative twice. -/
def diagonal : GoalCode where
  pack := d.double
  index := Algebra.comp d.index (box K)
  eval := Algebra.comp d.eval (box K)
  number t := by
    rw [Behavior.comp_apply, double_quote, Behavior.box_apply, Behavior.pair_k_apply]
    exact d.number _
  execute t := by
    rw [Behavior.comp_apply, double_quote, Behavior.box_apply, Behavior.pair_k_apply]
    exact d.execute _

theorem diagonal_code (t : Term) :
    embed (box (d.diagonal.code t)) = d.fork t t := by
  unfold fork
  change embed (box (ap d.double (quote t))) = _
  rw [double_quote]

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem game_accessible (he : Trees.ComputesChild e r) (n : ℕ) :
    embed (box (d.code (d.diagonal.goal e n))) ≤ d.game ↔ Acc r n := by
  let t := d.diagonal.goal e
  let p := fun x => ∀ i, ap (d.probe (encodeTerm (t i))) x ≠ ⊥ → Acc r i
  have hb : d.game ≤ enumeration p := by
    apply game_le
    intro x hx i hi
    have hh := ((d.probe_bound (d.choice_proper p) hx (t i)).resolve_left hi).2
    have hs := (d.diagonal.goal_le he i _).mp hh
    apply Acc.intro
    intro j hj
    have hl := hs j hj
    rw [diagonal_code] at hl
    obtain ⟨y, hy, hp⟩ := or_self_iff.mp (d.fork_elim p _ _ hl)
    exact hy j hp
  constructor
  · intro h
    have hh := (d.game_eval _).mp h
    have hs := (d.diagonal.goal_le he n _).mp (hh.trans (app_mono le_rfl hb))
    apply Acc.intro
    intro j hj
    have hl := hs j hj
    rw [diagonal_code] at hl
    obtain ⟨y, hy, hp⟩ := or_self_iff.mp (d.fork_elim p _ _ hl)
    exact hy j hp
  · intro h
    induction h with
    | intro i _ ih =>
      rw [game_eval, goal_le _ he]
      intro j hj
      rw [diagonal_code, fork_iff]
      exact .inl (ih j hj)

theorem game_answers (p : ℕ → Prop) : Answers d.game p ↔ Coanalytic p := by
  classical
  constructor
  · exact Answers.coanalytic
  · intro h
    obtain ⟨edge, root, hedge, hroot, ha⟩ := h.has_computable_accessibility
    obtain ⟨a, he⟩ := Trees.exists_computesChild hedge.to_comp
    have ht : Primrec fun n => encodeTerm (d.diagonal.goal a (root n)) :=
      primrec_appIndex.comp (Primrec.const (encodeTerm (Quoting.fixTerm (d.diagonal.family a))))
        (primrec_encodeNum.comp hroot)
    obtain ⟨b, hb⟩ := Trees.realizes_nat ht.to_comp
    let f := lam2 (cst Reach.lookup ⋆ (cst b ⋆ v1) ⋆ (cst d.tag ⋆ v0))
    refine ⟨f, fun n => ?_⟩
    have hf : ap f (num n) = d.probe (encodeTerm (d.diagonal.goal a (root n))) := by
      apply Behavior.ext
      intro x
      rw [probe, Behavior.comp_apply, ← hb]
      unfold f
      beta
    rw [hf, game_readout, game_accessible _ he, ← ha]

theorem game_boolean (p : ℕ → Prop) : (∃ t, Decides d.game t p) ↔ Hyperarithmetical p :=
  ⟨fun ⟨_, ht⟩ => ht.hyper,
    fun h => decide_of_answers ((d.game_answers _).mpr h.1) ((d.game_answers _).mpr h.2)⟩

theorem game_universal : Universal d.game :=
  fun _ => ⟨diagram_covariant _ _, fun h => h.relative fun p => (d.game_answers p).mpr⟩

end Hstar.Observation.Completion.GoalCode
