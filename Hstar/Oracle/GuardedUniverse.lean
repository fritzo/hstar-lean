module

public import Hstar.Oracle.GuardedSubstitution
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.TestLimit

/-! # The least guarded substitution above any transformer -/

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

def parsed (f : Completion) : Source :=
  ⟨SEMI ◆ status f,need f,by exact semi_test.pull _⟩

def guards := S ⋅ (B ◆ S ◆ B ⋅ SEMI ◆ C ◆ L ⋅ K) ⋅ (L ◆ B ⋅ extract ◆ C)

local notation "G" => guards

theorem guards_at (f : Completion) : G ⋅ f = (parsed f).observe := by
  have z : B ⋅ SEMI ⋅ (C ⋅ (L ⋅ K ⋅ f)) = SEMI ◆ status f := by
    rw [lift_at]; rfl
  have w : B ⋅ extract ⋅ (C ⋅ f) = need f := rfl
  simp only [guards,comp_apply,subs_apply,z,w]
  rfl

theorem guards_row (f g x : Completion) :
    G ⋅ f ⋅ g ⋅ x = SEMI ⋅ (status f ⋅ x) ⋅ (g ⋅ (extract ⋅ (C ⋅ f ⋅ x))) := by
  rw [guards_at,read_at]
  simp only [parsed,need,comp_apply]

theorem guards_up (f : Completion) : f ≤ G ⋅ f := by
  apply le_of_app_le; intro g; apply le_of_app_le; intro x
  rw [guards_row]
  have i := extensive semi_closed (status f ⋅ x)
  rcases test_iff.mp semi_test (status f ⋅ x) with e|e|e
  · have k : g ≤ K ⋅ TOP := le_of_app_le fun y => (le_embed_top _).trans_eq (k_apply ..).symm
    rw [e,bot_apply]
    apply (app_mono (app_mono le_rfl k) le_rfl).trans
    rw [← status_at]
    exact (app_mono (i.trans_eq e) le_rfl).trans_eq (bot_apply _)
  · rw [e,identity_apply]
    rw [status_row] at i e
    have k := app_mono (evaluation.mpr ⟨i.trans_eq e,le_rfl⟩) (le_refl g)
    rwa [tran_apply,evaluate_at] at k
  rw [e,top_apply]; exact le_embed_top _

theorem guards_fixed : G ⋅ r = r ↔ Guarded r := by
  refine ⟨fun e => e ▸ (guards_at r).symm ▸ guarded_source _,fun a => ?_⟩
  apply ext_app; intro g; apply ext_app; intro x
  have k : SEMI ⋅ (status r ⋅ x) = status r ⋅ x :=
    (comp_apply ..).symm.trans (congrArg (fun p => p ⋅ x) a.1)
  rw [guards_row,k,a.2.row g]
  rcases test_iff.mp a.1 x with e|e|e
  · simp only [e,bot_apply]
  · have j : C ⋅ r ⋅ x = E ⋅ (r ⋅ I ⋅ x) := by
      apply ext_app; intro y
      rw [tran_apply,evaluate_at,a.2.row y,e,identity_apply]
    rw [e,j,decode,identity_apply,identity_apply]
  simp only [e,top_apply]

theorem guard_closure : V ⋅ G = G :=
  closure_of_extensive guards_up fun f =>
    (guards_fixed.mpr (by rw [guards_at]; exact guarded_source _)).le

theorem guard_least (a : Guarded r) : G ⋅ f ≤ r ↔ f ≤ r :=
  ⟨(guards_up f).trans,fun i => (app_mono le_rfl i).trans_eq (guards_fixed.mpr a)⟩

theorem guard_empty : G ⋅ BOT = BOT := by
  apply guards_fixed.mpr
  constructor
  · apply test_iff.mpr; intro x; left
    apply ext_app; intro y; rw [status_at,bot_apply,bot_apply,bot_apply]
  intro g h
  apply ext_app; intro x; simp only [subs_apply,bot_apply]

namespace Spell
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def guardsKey :=
  let l := Term.c ▹ .b
  let p := (.b ▹ Term.rawSemi) ∙ Term.c ∙ (l ▹ .k)
  Term.s ▹ (Term.b ∙ Term.s ∙ p) ▹ (l ∙ (.b ▹ extractKey) ∙ Term.c)

theorem guards_value : value guardsKey = G := by
  simp only [guardsKey,value_app,value_comp,extract_value]
  rfl

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
