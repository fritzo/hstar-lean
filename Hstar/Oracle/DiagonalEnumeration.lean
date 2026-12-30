module

public import Hstar.Oracle.DataTerms
import Hstar.Archive.PlotkinRE

/-! # A finite callback enumerator from computable term names -/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms ClosedLambda PartrecCompiler QLess.Trees
open Quoting (EVAL EVAL_quote)
open PlotkinFlat (decP decP_num)
local notation "ap" => Behavior.app

/-- A computable sequence of term names has a finite evaluator. -/
theorem compile_names {f : ℕ → Term}
    (h : Computable (fun i => encodeTerm (f i))) :
    ∃ t, ∀ i, app (value t) (embed (num i)) = value (f i) := by
  obtain ⟨c,u⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨termOf (Algebra.comp EVAL (Algebra.comp decP (compile c))),fun i => ?_⟩
  rw [value,denote_termOf,app_embed,Behavior.comp_apply,Behavior.comp_apply,compile_spec,u]
  change embed (ap EVAL (ap decP (natCode.val (Part.some (encodeTerm (f i)))))) = _
  rw [natCode_val_some,decP_num,EVAL_quote]
  rfl

/-- Join the boxes of a computable sequence of values.
The callback may be any completed value. -/
theorem enumerate_names {f : ℕ → Term}
    (h : Computable (fun i => encodeTerm (f i))) :
    ∃ t, Enumerates (fun x => ∃ i, x = value (f i)) (value t) := by
  obtain ⟨t,u⟩ := compile_names h
  let g : Behavior := Algebra.comp (Algebra.denote Term.box) (Algebra.denote t)
  have at_g (i : ℕ) : embed (ap g (num i)) = app box (value (f i)) := by
    rw [← u,show box = value Term.box by rw [Term.box,value_app]; rfl,
      value,value,app_embed,app_embed]
    exact congrArg embed (Behavior.comp_apply ..)
  refine ⟨termOf (ap rows g),?_⟩
  rw [value,denote_termOf]
  suffices embed (ap rows g) = boxes (fun x => ∃ i, x = value (f i)) by
    rw [this]
    exact boxes_enumerates _
  refine le_antisymm ((embed_rows_le _ _).mpr fun i => ?_) (iSup_le ?_)
  · rw [at_g]
    exact le_iSup_of_le ⟨_,i,rfl⟩ le_rfl
  rintro ⟨_,i,rfl⟩
  exact (at_g i).symm.le.trans ((embed_rows_le g _).mp le_rfl i)

end Hstar.Observation.Completion.Diagonal
