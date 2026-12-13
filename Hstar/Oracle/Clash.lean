module

public import Hstar.Oracle.AllNum
public import Hstar.Oracle.Residual
import Hstar.Oracle.CompletedOrder

/-! # Two individually silent programs clash at their join -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.AllNum

open Hstar.ClosedLambda
open Hstar.PlotkinFlat (quote)
open Hstar.Plotkin (idB idB_ne_bot)
local notation "BOT" => embed (⊥ : Behavior)

private def silent (t : Term) := Term.app (.app .k (termOf ⊥)) t

private theorem silent_query (t : Term) : app oracle (embed (quote (silent t))) = BOT := by
  have hr (n : ℕ) : row oracle (silent t) n = BOT := by
    have he : (Algebra.denote (silent t) : Behavior) = ⊥ := by
      exact (Behavior.k_apply (Algebra.denote (termOf ⊥)) (Algebra.denote t)).trans (denote_termOf _)
    rw [row, run, he, bot_apply, bot_apply]
  have hn : ¬ passes oracle (silent t) := by
    intro h
    have hh := h 0
    rw [hr, embed_le_iff] at hh
    exact idB_ne_bot (le_antisymm hh _root_.bot_le)
  rw [query, answer, ite_eq_left (show safe oracle (silent t) from fun n =>
    (hr n).trans_le (embed_bot_le _)), ite_eq_right hn]

theorem not_additive : ¬ Additive oracle := by
  intro h
  have he := h.join (embed (quote (silent .k))) (embed (quote (silent .s)))
  rw [← embed_sup, on_error (Quoting.CODE_pair (show silent .k ≠ silent .s by
    simp [silent])), silent_query, silent_query, sup_idem] at he
  exact Behavior.bot_ne_top (embedding.injective he.symm)

end Hstar.Observation.Completion.AllNum
