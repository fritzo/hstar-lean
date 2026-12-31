module

public import Hstar.Oracle.ClosureUniverse
public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.ObserverHull
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.ObserverOrbit

/-! # A finite Scott closure whose members are exactly observer types -/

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

theorem inflate (g : Completion) : V ⋅ (I ⊔ g) = V ⋅ g := by
  apply le_antisymm _ (app_mono le_rfl le_sup_right)
  apply le_of_app_le
  intro x
  apply closure_le (le_closure _ _)
  rw [sup_app,identity_apply]
  exact sup_le le_rfl (map_closure_le ..)

theorem hull_step (f : Completion) :
    V ⋅ (restrict (I ⊔ need f) (fail f)) = hull f := by
  rw [iteration le_sup_left,inflate,hull]

def U := V ◆ S ⋅ (B ◆ J ◆ (B ⋅ (Y ◆ SEMI) ◆ C ◆ L ⋅ K))
  ⋅ (L ◆ J ⋅ I ◆ B ⋅ extract ◆ C)

theorem apply_U (f : Completion) : U ⋅ f = hull f := by
  have z : B ⋅ (Y ◆ SEMI) ⋅ (C ⋅ (L ⋅ K ⋅ f)) = fail f := by
    rw [lift_at]; rfl
  have w : B ⋅ extract ⋅ (C ⋅ f) = need f := rfl
  simp only [U,comp_apply,subs_apply,z,w,j_apply]
  rw [← hull_step]
  rfl

theorem codes : V ⋅ U = U := by
  apply closure_of_extensive
  · intro x; rw [apply_U]; exact hull_ge _
  intro x
  rw [apply_U,apply_U,hull_fixed.mpr (hull_code x)]

theorem member_U : U ⋅ r = r ↔ Code r := by rw [apply_U,hull_fixed]

theorem has_U : Has scott U := scott_iff.mpr codes

theorem classify : Has (L ⋅ U) r ↔ Code r := by rw [has_lift,member_U]

theorem least_U (a : Code r) : U ⋅ f ≤ r ↔ f ≤ r := by rw [apply_U,hull_le a]

theorem universal : Has (U ⋅ f) x ↔ ∀ g, f ⋅ g ⋅ x ≤ g ⋅ x := by
  rw [apply_U,hull_iff]

namespace Spell
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

def extractKey := Term.aConstructor ∙ (.c ▹ .b)

def classifier :=
  let l := Term.c ▹ .b
  let n := Term.leastFixedPoint ∙ Term.rawSemi
  let p := (.b ▹ n) ∙ Term.c ∙ (l ▹ .k)
  Term.closure ∙ (.s ▹ (Term.b ∙ Term.j ∙ p) ▹
    (l ∙ (.j ▹ .identity) ∙ (.b ▹ extractKey) ∙ Term.c))

theorem extract_value : value extractKey = extract := by
  rw [extractKey,value_comp,value_app]; rfl

theorem classifier_value : value classifier = U := by
  simp only [classifier,value_app,value_comp,extract_value]
  rfl

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
