module

public import Hstar.Oracle.Saturation

/-! # An alternative code using two order queries

Each component can be queried on demand, before an equality is known.
Intersection here is on syntax trees, before packing.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open ClosedLambda Observation Observation.Behavior PlotkinFlat Quoting
open QLess (Table qlessTable)
open Completion (embed)

def lower (x : Behavior) : Set Term := {u | Algebra.denote u ≤ x}
def upper (x : Behavior) : Set Term := {u | x ≤ Algebra.denote u}

/-- One unary index with two projections. Both components grow as more
comparison certificates arrive. -/
def bounds (x : Behavior) : Set Term × Set Term := (lower x, upper x)

theorem bounds_le_iff (x y : Behavior) : bounds x ≤ bounds y ↔ x = y := by
  constructor
  · intro h
    have hl : termOf x ∈ lower x := (denote_termOf x).le
    have hu : termOf x ∈ upper x := (denote_termOf x).ge
    exact le_antisymm ((denote_termOf x).ge.trans (h.1 hl)) ((h.2 hu).trans (denote_termOf x).le)
  · rintro rfl
    exact le_rfl

theorem pack_bounds (x : Behavior) : pack (lower x ∩ upper x) = name x := by
  unfold name
  congr 1
  ext t
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => And.intro (Eq.le h) (Eq.ge h)⟩

/-- Evaluation needs only the lower half. -/
theorem eval_lower (x : Behavior) :
    Completion.app (pack (lower x)) (embed EVAL) = embed x := by
  rw [consume_pure]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_)
    (le_iSup_of_le (termOf x) (le_iSup_of_le (show termOf x ∈ lower x from (denote_termOf x).le) ?_))
  · rw [EVAL_quote, Completion.embed_le_iff]
    exact ht
  · rw [EVAL_quote, denote_termOf]

/-- The lower and upper queries share this curried comparison program.
Swap the two arguments to change direction. -/
def probe : OTerm := QLess.prog (lam3 (v2 ⋆ v1 ⋆ (cst QAPP ⋆ cst (quote .k) ⋆ v0)))

theorem probe_stage (R : Table) (t u : Term) :
    QLess.meaning R (.app (.app probe (.const (quote t))) (.const (quote u))) =
      QLess.verdict ((t, Term.app .k u) ∈ R) := by
  rw [← QLess.meaning_ask_quote]
  unfold QLess.meaning OTerm.osem
  refine iSup_congr fun i => congrArg embed ?_
  simp only [probe, QLess.prog, OTerm.interp, lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero,
    QLess.ask]
  change app (app _ (quote t)) (app (app QAPP (quote .k)) (quote u)) = _
  rw [QAPP_quote]
  rfl

theorem probe_spec (t u : Term) :
    QLess.meaning qlessTable (.app (.app probe (.const (quote t))) (.const (quote u))) =
      QLess.verdict (u ∈ upper (Algebra.denote t)) := by
  rw [probe_stage, QLess.mem_qlessTable_const]
  rfl

/-- One-sided evidence can be kept without adding a spelling to the seed’s set of spellings. -/
theorem staged_bounds (R : Table) (t : Term) :
    neighbors R t = insert t ({u | (u, Term.app .k t) ∈ R} ∩ {u | (t, Term.app .k u) ∈ R}) := by
  ext u
  exact or_congr Iff.rfl and_comm

/-- Intersecting completed elements instead would keep partial observations
common to distinct trees. -/
theorem pack_inf_counterexample :
    pack ({.s} ∩ {.k}) ≠ pack {.s} ⊓ pack {.k} := by
  intro he
  have hl (t : Term) : embed (box ⊥) ≤ pack {t} := by
    rw [pack_singleton, Completion.embed_le_iff]
    exact app_mono le_rfl bot_le
  have hb : embed (box ⊥) ≤ pack ({.s} ∩ {.k}) := (le_inf (hl _) (hl _)).trans he.ge
  have h0 : ({.s} ∩ {.k} : Set Term) = ∅ := by ext; simp
  rw [h0, pack] at hb
  have hbot := hb.trans (show (⨆ t ∈ (∅ : Set Term), embed (box (quote t))) ≤ embed ⊥ by simp)
  have h := app_mono ((Completion.embed_le_iff _ _).mp hbot) (le_refl (Top.top : Behavior))
  rw [box_apply, top_apply, bot_apply] at h
  exact (not_le_of_gt bot_lt_top) h

end Hstar.Semiset
