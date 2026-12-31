module

public import Hstar.Oracle.ObserverUniverse
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverIntersection
import Hstar.Oracle.ObserverLeast
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.ObserverOrbit
import Hstar.Oracle.SparseSeeds

/-! # Observer classification on precomposition, join and substitution -/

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

theorem classify_code (f : Completion) : Code (U ⋅ f) := by rw [apply_U]; exact hull_code _

theorem at_zero : U ⋅ BOT = I := by
  apply (classify_code _).ext whole
  intro x
  rw [universal]
  exact iff_of_true (fun g => by rw [bot_apply,bot_apply]; exact embed_bot_le _) (has_whole _)

theorem precompose (f : Completion) : U ⋅ (L ⋅ f) = L ⋅ (V ⋅ f) := by
  apply (classify_code _).ext (lift_code (closure_closed _))
  intro x
  rw [universal,has_lift,pre_iff]
  simp only [lift_at,comp_apply]
  refine ⟨fun k => ?_,fun k g => app_mono le_rfl k⟩
  simpa only [identity_apply] using k I

theorem intersection (f g : Completion) : U ⋅ (f ⊔ g) = P ⋅ (U ⋅ f) ⋅ (U ⋅ g) := by
  apply (classify_code _).ext ((classify_code _).inter (classify_code _))
  intro x
  rw [(classify_code _).has_inter (classify_code _)]
  simp only [universal,sup_app,sup_le_iff,forall_and]

theorem const_type (f : Completion) : U ⋅ (K ⋅ f) = J ⋅ (D ◆ f) := by
  have b : D ◆ D ◆ f = D ◆ f := by
    apply binary_of
    intro x
    rw [comp_apply]
    exact dichotomy (Sparse.names_iff.mp Sparse.name_bot).2.2 _
  have e : restrict I (D ◆ f) = J ⋅ (D ◆ f) := by
    apply ext_app
    intro g
    rw [at_arg,j_apply]
    congr 1
    apply ext_app; intro x; rw [comp_apply,identity_apply]
  rw [← e]
  apply (classify_code _).ext (restrict_code whole.closed b (by
    apply le_of_app_le; intro x; rw [comp_apply,identity_apply]))
  intro x
  rw [universal,has_restrict,identity_apply,and_iff_left rfl,comp_apply,Sparse.name_bot.zero]
  simp only [k_apply]
  exact ⟨fun i => (i BOT).trans_eq (bot_apply _),fun i _ => i.trans (embed_bot_le _)⟩

theorem substitution (d : Completion) :
    U ⋅ (S ⋅ d) = J ⋅ ((Y ◆ SEMI) ◆ d) := by
  let p := (Y ◆ SEMI) ◆ d
  have i : D ◆ p = p := by
    apply binary_of
    intro x
    rw [show p = _ ◆ _ from rfl,comp_apply]
    exact dichotomy (Sparse.names_iff.mp Sparse.name_id).2.2 _
  change _ = J ⋅ p
  rw [← i,← const_type]
  apply (classify_code _).ext (classify_code _)
  intro x
  rw [universal,universal]
  simp only [subs_apply,k_apply,p,comp_apply]
  constructor
  · intro h g
    have e : d ⋅ x ≤ I := by
      apply le_of_app_le
      intro y
      simpa only [k_apply,identity_apply] using h (K ⋅ y)
    have l := Sparse.name_id.zero.mpr e
    rw [comp_apply] at l
    rw [l]
    exact embed_bot_le _
  intro h g
  have k := le_antisymm ((h BOT).trans_eq (bot_apply _)) (embed_bot_le _)
  have z : d ⋅ x ≤ I := Sparse.name_id.zero.mp ((comp_apply ..).trans k)
  exact (app_mono z le_rfl).trans_eq (identity_apply _)

end Domain
end Dependent
end Hstar.Observation.Completion
