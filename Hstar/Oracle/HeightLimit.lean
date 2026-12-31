module

public import Hstar.A.CompletedPairs
public import Hstar.Oracle.FiniteHeight
import Hstar.Bohm.Cover
import Hstar.Div
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.HeightStrict

/-! # A strict map cannot turn a two-valued test into identity -/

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
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Sparse
variable {f g h k x y p q : Completion}
open Behavior.Height

theorem strict_ends (a : f ⋅ BOT = BOT) {n : ℕ} {v : Behavior}
    (e : Ends n v) (b : f ⋅ embed v ≤ I) : f ⋅ embed v = BOT := by
  refine le_antisymm ?_ (embed_bot_le _)
  rw [app_left]
  refine iSup_le fun z => ?_
  obtain ⟨t,i⟩ := Behavior.ofCode_surjective z.val
  have l := z.property
  rw [← i] at l ⊢
  intro args h
  obtain ⟨z',rfl⟩ := Behavior.ofCode_surjective v
  obtain ⟨r,k,c⟩ := bohm_head_cover t (z' :: args)
    ((Behavior.mem_traces_app (Behavior.ofCode t) z' args).mp h)
  have w := ((embed_le_iff ..).mpr k).trans l
  have d : Behavior.app (r.denote Fin.elim0) ⊥ = ⊥ :=
    le_bot_iff.mp ((embed_le_iff ..).mp ((embed_app_le w le_rfl).trans_eq a))
  have m := no_piece r d e ((embed_le_iff ..).mp ((embed_app_le w le_rfl).trans b))
  change args ∈ (⊥ : Behavior).traces
  rw [← m,← code_compile_bohm]
  exact (Behavior.mem_traces_app _ z' args).mpr c

theorem strict_test (a : f ⋅ BOT = BOT) (i : D ◆ p = p)
    (b : f ⋅ p ≤ I) : f ⋅ p = BOT := by
  rw [← i]
  have e := Approx.apply (Approx.value f) (Approx.compose (Approx.constant Behavior.div)
    (Approx.value p))
  rw [← e.eq]
  refine le_antisymm (iSup_le fun j => ?_) (embed_bot_le _)
  let v := Algebra.comp Behavior.div (j p).val
  have k : embed v ≤ p := by
    rw [← i]
    change embed (Behavior.app (Behavior.app (Algebra.denote .b) Behavior.div) (j p).val) ≤ B ⋅ D ⋅ p
    exact embed_app_le (embed_app_le le_rfl le_rfl) (j p).property
  have t : Ends 1 v := by
    intro y
    rw [show Behavior.app v y = Behavior.app Behavior.div (Behavior.app (j p).val y) from
      Behavior.comp_apply ..]
    exact Behavior.div_range _
  exact (embed_app_le (j f).property le_rfl).trans_eq
    (strict_ends a t ((app_mono le_rfl k).trans b))

end Sparse
end Dependent
end Hstar.Observation.Completion
