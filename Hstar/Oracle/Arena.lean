module

public import Hstar.Oracle.GoalCode
import Hstar.Oracle.GoalLaws

/-! # A presentation of subgoal programs independent of their representation -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.QLess Hstar.PartrecCompiler
open Hstar.PlotkinFlat (quote decP decP_num)
open Hstar.Plotkin (idB id_app)
open Hstar.TestingLogic.Testable (natTest natType)
local notation "ap" => Behavior.app
local notation "TOP" => (Top.top : Behavior)

/-- A pure presentation. Only the probe bound constrains contributions from
arbitrary inputs to successful canonical queries. -/
structure Arena where
  pack : Behavior
  transition : Behavior
  valid : Behavior
  matchCode : Behavior
  enumCode : Behavior
  transition_code : ∀ t, ap transition (ap pack (quote t)) = ap Behavior.rawBoox (Algebra.denote t)
  valid_code : ∀ t, ap valid (ap pack (quote t)) = idB
  clash : ∀ {t u}, t ≠ u → ap valid (ap pack (quote t) ⊔ ap pack (quote u)) = TOP
  probe_value : ∀ t u, ap (ap matchCode (ap pack (quote t))) (ap pack (quote u)) =
    if t = u then idB else ⊥
  probe_bound : ∀ {x : Behavior} {z : Completion}, (¬ embed TOP ≤ z) →
    embed (ap transition x) ≤ z → ∀ t, ap (ap matchCode (ap pack (quote t))) x = ⊥ ∨
      ap (ap matchCode (ap pack (quote t))) x = idB ∧ embed (Algebra.denote t) ≤ z
  enum_le : ∀ f z, embed (ap enumCode f) ≤ z ↔ ∀ t, embed (ap f (ap pack (quote t))) ≤ z

namespace Arena

variable (d : Arena)

abbrev code (t : Term) := ap d.pack (quote t)
abbrev probe (t : Term) := ap d.matchCode (d.code t)

theorem probe_code (t : Term) : ap (d.probe t) (d.code t) = idB :=
  (d.probe_value t t).trans (ite_eq_left rfl)

end Arena

namespace GoalCode

variable (d : GoalCode)

def matchCode := lam2 (cst Reach.lookup ⋆ (cst d.tag ⋆ v1) ⋆ (cst d.tag ⋆ v0))

theorem match_code (t : Term) : ap d.matchCode (d.code t) = d.probe (encodeTerm t) := by
  apply Behavior.ext
  intro x
  rw [probe, Behavior.comp_apply, ← d.tag_code t]
  unfold matchCode
  beta

def enumerate := lam1 (cst Trees.rows ⋆
  (cst (Algebra.denote .b) ⋆ v0 ⋆ cst (Algebra.comp d.pack decP)))

def arena : Arena where
  pack := d.pack
  transition := d.transition
  valid := Algebra.comp natTest (Algebra.comp natType d.tag)
  matchCode := d.matchCode
  enumCode := d.enumerate
  transition_code := d.transition_code
  valid_code t := by
    rw [Behavior.comp_apply, Behavior.comp_apply]
    exact (congrArg Reach.valid (d.tag_code t)).trans (Reach.valid_num _)
  clash h := by
    rw [Behavior.comp_apply, Behavior.comp_apply]
    exact d.tag_clash h
  probe_value t u := by
    change ap (ap d.matchCode (d.code t)) (d.code u) = _
    rw [match_code, probe, Behavior.comp_apply, tag_code, Reach.lookup_num]
    simp only [encodeTerm_injective.eq_iff]
  probe_bound hz hx t := by
    rw [show ap d.matchCode (ap d.pack (quote t)) = _ from d.match_code t]
    exact d.probe_bound hz hx t
  enum_le f z := by
    have he : ap d.enumerate f = ap Trees.rows (Algebra.comp f (Algebra.comp d.pack decP)) := by
      unfold enumerate Algebra.comp
      beta
    rw [he, Trees.embed_rows_le]
    constructor
    · intro h t
      simpa only [Behavior.comp_apply, decP_num] using h (encodeTerm t)
    · intro h n
      obtain ⟨t, rfl⟩ := encodeTerm_surjective n
      rw [Behavior.comp_apply, Behavior.comp_apply, decP_num]
      exact h t

end GoalCode
end Hstar.Observation.Completion
