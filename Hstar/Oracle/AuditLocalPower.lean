module

public import Hstar.Oracle.AuditLocalExact
public import Hstar.Oracle.PowerArithmeticModel

/-! # The power set seed is independent of the conversion rules

The case decoder for power sets starts with a join. Interpret the join
symbol by the greatest behavior. The two absorption rules still hold
but this decoder can never return the first selector.
-/

namespace Hstar.Observation.Completion.Reflection.Audit
open LocalData (hierarchy tags)
local infixl:70 " ▹ " => Term.app
local notation "TOP" => (Top.top : Behavior)

@[instance_reducible] noncomputable def changed : CombinatoryAlgebra Behavior :=
  { (inferInstance : CombinatoryAlgebra Behavior) with j := TOP }

local notation "v(" t ")" => (@Algebra.denote Behavior changed t)

theorem changed_base : @Base Behavior changed := by
  refine @Base.mk Behavior changed (fun e => Behavior.ext e) ?_
  intro x
  change Behavior.app (Algebra.denote .bottom) x = Algebra.denote .bottom
  rw [Behavior.denote_bottom,Behavior.bot_apply]

theorem changed_top (x : Behavior) : changed.app v(.top) x = v(.top) := by
  have t : v(.top) = TOP :=
    (@Algebra.fixedPoint_apply Behavior changed v(.j)).trans (Behavior.top_apply _)
  rw [t]
  exact Behavior.top_apply _

public theorem not_closed_join_seed (f g z : Term) :
    ¬ Closed (Term.j ▹ f ▹ g ▹ z) .k := by
  intro h
  have e : v(Term.j ▹ f ▹ g ▹ z) = v(.k) :=
    @Equal.sound Behavior changed changed_base changed_top _ _ h (fun _ => ⊥)
  change Behavior.app (Behavior.app (Behavior.app TOP v(f)) v(g)) v(z) =
    Algebra.denote .k at e
  rw [Behavior.top_apply,Behavior.top_apply,Behavior.top_apply] at e
  have b := congrArg (fun t => Behavior.app (Behavior.app t ⊥) ⊥) e
  rw [Behavior.top_apply,Behavior.top_apply,Behavior.k_apply] at b
  exact Behavior.bot_ne_top b.symm

public theorem not_closed_hierarchy_seed (label : Term) :
    let a := hierarchy label
    ¬ Closed (a.k ▹ a.z) .k :=
  not_closed_join_seed _ _ _

public theorem not_derived_hierarchy_seed (label : Term) :
    let a := hierarchy label
    ¬ Basis.Derives (a.k ▹ a.z) .k :=
  fun d => not_closed_hierarchy_seed label ((Basis.exact_iff ..).mp d)

/-- Semantic orbit validity does not imply elimination of the finite
conversion schemes, even for the standard power set presentation. -/
public theorem hierarchy_gap (label : Term) :
    let a := hierarchy label
    a.OrbitValid ∧ ¬ (∀ {x y}, Finite.Converts (tags a) x y → Closed x y) :=
  ⟨LocalData.admissible label,fun h => not_closed_hierarchy_seed label ((tags_iff _).mp h).1⟩

end Hstar.Observation.Completion.Reflection.Audit
