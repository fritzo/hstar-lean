module

public import Hstar.Oracle.ObserverPullback
public import Hstar.Oracle.StreamArrow
import Hstar.Oracle.CompletedOrder

/-! # A failure of binary intersection even for split graph retractions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)

open Dependent StreamOrder
open Cut.OpenModel (hd)

theorem no_stream_observer (r : Completion) : ¬ Observes Baire.streams.Has r := by
  intro h
  apply Baire.no_bound (R := (· = I)) rfl (fun k => Dependent.bot_ne_id k)
    (Bound.equate r (K •ₐ (r •ₐ (K •ₐ I))))
  intro f
  simp only [Bound.equate_iff,k_apply,h.eq,Baire.arrow]
  rfl

/-- One fixed pair of particularly simple idempotents suffices.
Their images are individually observable, even by precomposition. -/
theorem no_pullback (r : Completion) :
    ¬ Observes (fixed (graph checkLeft) ∩ fixed (graph checkRight)) r := by
  intro h
  have i := h.image hd
  rw [pullback] at i
  apply no_stream_observer (r ○ (C •ₐ B •ₐ hd))
  have a : (Baire.streams.Has : Set Completion) =
      {x | checkLeft •ₐ x = checkRight •ₐ x} := by
    ext x
    exact Bound.equate_iff ..
  rwa [a]

theorem intersection_limit :
    ∃ p q, p ○ p = p ∧ q ○ q = q ∧ p ○ q = p ∧ q ○ p = q ∧
      Observes (fixed p) (C •ₐ B •ₐ p) ∧ Observes (fixed q) (C •ₐ B •ₐ q) ∧
      ¬ ∃ r, Observes (fixed p ∩ fixed q) r :=
  ⟨_,_,absorb ..,absorb ..,absorb ..,absorb ..,graph_test _,graph_test _,
    fun ⟨r,h⟩ => no_pullback r h⟩

end Hstar.Observation.Completion.TraceTest
