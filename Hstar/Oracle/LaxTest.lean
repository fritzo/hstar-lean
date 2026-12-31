module

public import Hstar.Oracle.CompositionAdjoint
public import Hstar.Oracle.SamplingOutput
public import Hstar.Oracle.TestBand
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompositionTest
import Hstar.Oracle.TestLimit

/-! # One direction of the composition law suffices

Below identity the binder can be replaced by a constant argument.
Removing output projections one by one recovers identity from every
nonzero approximation. No closure or detector is needed in the test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Z" => embed (Algebra.denote boundPairs)
namespace Choice
open Samples.Deflation

theorem small (p : Completion) (h : p ≤ I) : L ⋅ p = out p := by
  have k (q : Completion) : L ⋅ p ≤ q ↔ out p ≤ q :=
    (adjoint ..).trans (retain_le_iff h)
  exact le_antisymm ((k _).mpr le_rfl) ((k _).mp le_rfl)

theorem peel {p : Completion} (d : p ≤ I) (a : out p ≤ p) : p = BOT ∨ p = I := by
  by_cases r : I ≤ p
  · exact .inr (le_antisymm d r)
  left
  apply le_antisymm _ (embed_bot_le _)
  apply dense d
  intro t
  induction t with
  | bot => exact fun _ => le_rfl
  | identity => exact fun e => (r e).elim
  | join f g hf hg =>
    rw [show piece (.join f g) = piece f ⊔ piece g from embed_sup ..]
    exact fun e => sup_le (hf (le_sup_left.trans e)) (hg (le_sup_right.trans e))
  | arrow f g _ hg =>
    intro e
    have t := (out_mono e).trans a
    rw [out_arrow] at t
    apply le_of_app_le
    intro x
    apply le_of_app_le
    intro y
    rw [arrow,bot_apply,bot_apply]
    exact (app_mono (hg t) le_rfl).trans_eq (bot_apply _)

theorem lax (p : Completion) : p ≤ B ⋅ p ↔ B ⋅ p = p := by
  refine ⟨fun h => ?_,fun e => e.ge⟩
  apply composition_iff.mpr
  rcases below_B h with k | k
  · exact .inr (.inr k)
  exact (peel k ((retain_le_iff k).mp h)).imp_right Or.inl

theorem row (p : Completion) : p ≤ B ⋅ p ↔ SEMI ⋅ p = p :=
  (lax p).trans (composition_semi p)

theorem rows (p : Completion) : p ≤ B ◆ p ↔ Test p := by
  refine ⟨fun h => ?_,fun a => (composition_test.mpr a).ge⟩
  apply test_iff.mpr
  intro x
  exact composition_iff.mp ((lax _).mp ((app_mono h le_rfl).trans_eq (comp_apply ..)))

theorem collapse : V ⋅ L = SEMI := by
  apply ext_app
  intro p
  have w (x : Completion) : L ⋅ x ≤ x ↔ SEMI ⋅ x = x := (adjoint ..).trans (row x)
  apply le_antisymm (closure_le (extensive semi_closed _) ((w _).mpr (idempotent semi_closed p)))
  exact (app_mono le_rfl (le_closure ..)).trans_eq ((w _).mp (map_closure_le ..))

theorem simpler : embed (Algebra.denote (.app .closure term)) = SEMI :=
  (app_embed ..).symm.trans collapse

end Choice
end Dependent
end Hstar.Observation.Completion
