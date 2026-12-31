module

public import Hstar.Oracle.ObserverNaturality
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.SubstitutionLaws

/-! # The least partial substitution above a transformer -/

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
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

def substitutions := S ⋅ (B ◆ J ◆ (B ⋅ (Y ◆ SEMI) ◆ C ◆ L ⋅ K))
  ⋅ (L ◆ B ⋅ extract ◆ C)

local notation "W" => substitutions

theorem sub_at (f : Completion) : W ⋅ f = restrict (need f) (fail f) := by
  have z : B ⋅ (Y ◆ SEMI) ⋅ (C ⋅ (L ⋅ K ⋅ f)) = fail f := by
    rw [lift_at]; rfl
  have w : B ⋅ extract ⋅ (C ⋅ f) = need f := rfl
  simp only [substitutions,comp_apply,subs_apply,z,w]
  rfl

theorem fail_binary (f : Completion) : D ◆ fail f = fail f := by
  apply binary_of
  intro y
  rw [fail,comp_apply]
  exact dichotomy (Sparse.names_iff.mp Sparse.name_id).2.2 _

theorem sub_lax (f : Completion) : Lax (W ⋅ f) := by
  rw [sub_at]
  exact restrict_lax (fail_binary _) _

theorem sub_up (f : Completion) : f ≤ W ⋅ f := by
  apply le_of_app_le; intro g; apply le_of_app_le; intro x
  rw [sub_at,at_point]
  rcases dichotomy (fail_binary f) x with i|i
  · have a : C ⋅ f ⋅ x ≤ E ⋅ (need f ⋅ x) := by
      rw [evaluation,need,comp_apply]
      exact ⟨(fail_at ..).mp i,le_rfl⟩
    have k := app_mono a (le_refl g)
    rw [tran_apply,evaluate_at] at k
    exact k.trans le_sup_right
  exact (le_embed_top _).trans (i.ge.trans le_sup_left)

theorem sub_fixed : W ⋅ r = r ↔ Lax r := by
  refine ⟨fun h => h ▸ sub_lax _,fun a => le_antisymm ?_ (sub_up _)⟩
  apply le_of_app_le; intro g; apply le_of_app_le; intro x
  rw [sub_at,at_point]
  have j := app_mono (app_mono (le_refl r) (embed_bot_le g)) (le_refl x)
  rcases dichotomy a.binary x with i|i
  · have h := (fail_at ..).mpr (a.constants i)
    rw [h,sup_eq_right.mpr (embed_bot_le _),need,comp_apply]
    have k := a.act g I x
    rw [show g ◆ I = g by apply ext_app; intro z; rw [comp_apply,identity_apply]] at k
    exact (app_mono le_rfl (a.argument _)).trans k
  exact (le_embed_top _).trans (i.ge.trans j)

theorem sub_closure : V ⋅ W = W :=
  closure_of_extensive sub_up fun f => (sub_fixed.mpr (sub_lax f)).le

theorem sub_least (a : Lax r) : W ⋅ f ≤ r ↔ f ≤ r :=
  ⟨(sub_up f).trans,fun i => (app_mono le_rfl i).trans_eq (sub_fixed.mpr a)⟩

theorem sub_iterate (i : I ≤ f) : V ⋅ (W ⋅ f) = U ⋅ f := by
  have a := classify_code f
  have e : f ≤ U ⋅ f := (least_U a).mp le_rfl
  apply le_antisymm
  · exact (app_mono le_rfl ((sub_least a.lax).mpr e)).trans_eq a.closed
  apply (least_U ((sub_lax f).iterate (i.trans (sub_up _)))).mpr
  apply le_of_app_le
  intro x
  exact (app_mono (sub_up _) le_rfl).trans
    ((app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _))

theorem sandwich : V ◆ W ◆ V = U := by
  apply ext_app
  intro f
  have i : I ≤ V ⋅ f := le_of_app_le fun x => (identity_apply _).le.trans (le_closure ..)
  rw [comp_apply,comp_apply,sub_iterate i]
  apply le_antisymm
  · apply (least_U (classify_code _)).mpr
    exact (app_mono le_rfl ((least_U (classify_code f)).mp le_rfl)).trans_eq
      (classify_code _).closed
  apply app_mono le_rfl
  apply le_of_app_le
  intro x
  exact (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)

namespace Spell
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def substitutionsKey :=
  let l := Term.c ▹ .b
  let n := Term.leastFixedPoint ∙ Term.rawSemi
  let p := (.b ▹ n) ∙ Term.c ∙ (l ▹ .k)
  Term.s ▹ (Term.b ∙ Term.j ∙ p) ▹ (l ∙ (.b ▹ extractKey) ∙ Term.c)

theorem substitutions_value : value substitutionsKey = W := by
  simp only [substitutionsKey,value_app,value_comp,extract_value]
  rfl

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
