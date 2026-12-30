module

public import Hstar.Oracle.DiagonalStrict
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.DiagonalDemand

/-! # Detection of equality need not give a certificate

Two pairs carrying the convergence test in opposite coordinates
admit a finite detector, but no completed selector for the second pair.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "I" => embed (Algebra.denote Term.identity)
local infixl:70 " ▹ " => Term.app

def split (x : Completion) := x = pair DIV BOT ∨ x = pair BOT DIV

private theorem different : pair DIV BOT ≠ pair BOT DIV :=
  fun e => div_live (Cut.OpenModel.pair_eq.mp e).1

/-- Compose corresponding coordinates, then join the two answers. -/
def detector := Term.j ▹ twice (Term.box ▹ Term.k) ▹
  twice (Term.box ▹ (Term.k ▹ Term.identity))

private theorem detector_at (a b x y : Completion) :
    app (app (value detector) (pair a b)) (pair x y) = comp a x ⊔ comp b y := by
  rw [detector,value_app,value_app,show value .j = embed (Algebra.denote Term.j) from rfl,
    j_apply,sup_app,sup_app,twice_at,twice_at]
  have f : value (Term.box ▹ Term.k) = Cut.OpenModel.hd := by
    simp only [Term.box,value_app]
    rfl
  have g : value (Term.box ▹ (Term.k ▹ Term.identity)) = Cut.OpenModel.tl := by
    simp only [Term.box,value_app]
    rfl
  simp only [f,g,Cut.OpenModel.hd_pair,Cut.OpenModel.tl_pair]

theorem detector_spec : StrictDetects split (value detector) := by
  apply strict_of_div
  rintro _ (rfl|rfl)
  · refine ⟨by rw [detector_at,div_gate,zero_left,sup_eq_left.mpr (embed_bot_le _)],?_⟩
    rintro _ (rfl|rfl) n
    · exact (n rfl).elim
    rw [detector_at,zero_right,zero_left,sup_idem]
  refine ⟨by rw [detector_at,zero_left,div_gate,sup_eq_right.mpr (embed_bot_le _)],?_⟩
  rintro _ (rfl|rfl) n
  · rw [detector_at,zero_left,zero_right,sup_idem]
  exact (n rfl).elim

theorem detection_insufficient : ¬ ∃ s, Certified split s := by
  rintro ⟨s,h⟩
  have l : split (pair DIV BOT) := .inl rfl
  have r : split (pair BOT DIV) := .inr rfl
  let p := comp (app s (pair BOT DIV)) (app (embed (Algebra.denote Term.pair)) BOT)
  have e (x : Completion) : app p x = app (app s (pair BOT DIV)) (pair BOT x) := comp_apply ..
  have z : app p BOT = BOT := by
    rw [e]
    refine le_antisymm ((app_mono le_rfl ?_).trans_eq (h.off r l different.symm)) (embed_bot_le _)
    exact app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl
  have v : app p DIV = I := (e _).trans (h.1 _ r)
  exact Plotkin.idB_ne_bot (embedding.injective (v.symm.trans (strict_div z v.le)))

end Hstar.Observation.Completion.Diagonal
