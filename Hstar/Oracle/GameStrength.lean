module

public import Hstar.Oracle.Game
public import Hstar.Oracle.GoalStage
public import Hstar.Oracle.Representation
import Hstar.Oracle.QLessPredicates
import Hstar.Oracle.CompletedLimits

/-! # The alternating subgoal operator has full strength -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Arena

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num)
open Hstar.PlotkinFlat (quote)
open Behavior (box)

local notation "ap" => Behavior.app

variable (d : Arena)

def double := lam1 (cst (Algebra.denote .pair) ⋆ (cst d.pack ⋆ v0) ⋆ (cst d.pack ⋆ v0))

theorem double_quote (t : Term) :
    ap d.double (quote t) = Algebra.pair (d.code t) (d.code t) := by
  unfold double Algebra.pair code
  beta

/-- Use the graph compiler with the same alternative twice. -/
def diagonal : GraphOutput := ⟨d.double⟩

theorem diagonal_code (t : Term) :
    embed (box (d.diagonal.code t)) = d.fork t t := by
  unfold fork
  change embed (box (ap d.double (quote t))) = _
  rw [double_quote]

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem game_accessible (he : Trees.ComputesChild e r) (n : ℕ) :
    embed (box (d.code (d.diagonal.goal e n))) ≤ d.game ↔ Acc r n := by
  let t := d.diagonal.goal e
  let p := fun x => ∀ i, ap (d.probe (t i)) x ≠ ⊥ → Acc r i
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
      rw [game_eval, GraphOutput.goal_le _ he]
      intro j hj
      rw [diagonal_code, fork_iff]
      exact .inl (ih j hj)

/-- Numerical inputs occur only in this external reduction. Construct the
syntax by application directly, without numbering or decoding programs. -/
theorem queries (p : ℕ → Prop) (h : Coanalytic p) :
    ∃ (f : Behavior) (t : ℕ → Term), ∀ n, ap f (num n) = d.code (t n) ∧
      (embed (box (d.code (t n))) ≤ d.game ↔ p n) := by
  obtain ⟨edge, root, hedge, hroot, ha⟩ := h.has_computable_accessibility
  obtain ⟨a, he⟩ := Trees.exists_computesChild hedge.to_comp
  obtain ⟨b, hb⟩ := Trees.realizes_nat hroot.to_comp
  let f := lam1 (cst Quoting.QAPP ⋆ cst (quote (Quoting.fixTerm (d.diagonal.family a))) ⋆
    (cst Trees.quoteNumeral ⋆ (cst b ⋆ v0)))
  refine ⟨Algebra.comp d.pack f, fun n => d.diagonal.goal a (root n), fun n => ⟨?_, ?_⟩⟩
  · rw [Behavior.comp_apply]
    unfold f
    simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    change ap d.pack (ap (ap Quoting.QAPP _) (ap Trees.quoteNumeral (ap b (num n)))) = _
    rw [hb, Trees.quoteNumeral_num, Quoting.QAPP_quote]
    rfl
  · rw [game_accessible _ he, ← ha]

theorem game_answers (p : ℕ → Prop) : Answers d.game p ↔ Coanalytic p := by
  classical
  refine ⟨Answers.coanalytic, fun h => ?_⟩
  obtain ⟨f, t, hf⟩ := d.queries p h
  refine ⟨Algebra.comp d.matchCode f, fun n => ?_⟩
  rw [Behavior.comp_apply, (hf n).1]
  change app d.game (embed (d.probe (t n))) = _
  rw [game_readout, (hf n).2]

theorem game_boolean (p : ℕ → Prop) : (∃ t, Decides d.game t p) ↔ Hyperarithmetical p :=
  ⟨fun ⟨_, ht⟩ => ht.hyper,
    fun h => decide_of_answers ((d.game_answers _).mpr h.1) ((d.game_answers _).mpr h.2)⟩

theorem game_universal : Universal d.game :=
  fun _ => ⟨diagram_covariant _ _, fun h => h.relative fun p => (d.game_answers p).mpr⟩

end Hstar.Observation.Completion.Arena
