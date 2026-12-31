module

public import Hstar.Oracle.MealyLimit
public import Hstar.Oracle.MealyFusion
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder

/-! # Two-variable program laws for composition of causal vector operations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "S" => Term.s

open StreamOrder (bit bit_separated)
open Reflection.Formal (push)
open Reflection.Merge (pair_at)
open Cut.OpenModel (pair_eq)

def guard : Equation domain where
  left := push operatorType.left (inspect ◆ onlineProgram)
  right := push operatorType.right inspect
  guard := by
    ext t
    change t ∈ domain ↔ value (push _ _) •ₐ t = value (push _ _) •ₐ t
    rw [domain_iff,operatorType.atPoint,pair_at,pair_at,pair_eq,value_comp,comp_apply]

def pipe := S ◆ (B ▹ B)

variable {F G : Arrow Bool Bool} {f g : Completion}

theorem pipe_at (r : Runs bit bit f F) (t : Runs bit bit g G) :
    Runs bit bit (value pipe •ₐ f •ₐ g) (compose F G) := by
  intro n x
  rw [pipe,value_comp,comp_apply,value_app,vs,vb,vb,t,r]
  rfl

theorem project_into (i : f ∈ operators) : value onlineProgram •ₐ f ∈ domain := by
  obtain ⟨F,r⟩ := (typed _).mp i
  exact ⟨_,runs_online r,(restrict_iff _).mp (restrict_twice F)⟩

theorem commute (i : f ∈ operators) (j : g ∈ domain) :
    value inspect •ₐ (value onlineProgram •ₐ (value pipe •ₐ f •ₐ g)) =
    value inspect •ₐ (value pipe •ₐ (value onlineProgram •ₐ f) •ₐ g) := by
  obtain ⟨F,r⟩ := (typed _).mp i
  obtain ⟨G,t,h⟩ := j
  exact (reflect boolean bit_separated.injective (runs_online (pipe_at r t))
    (pipe_at (runs_online r) t)).mpr (fusion _ _ h)

theorem closed (i : f ∈ domain) (j : g ∈ domain) : value pipe •ₐ f •ₐ g ∈ domain := by
  obtain ⟨F,r,k⟩ := i
  obtain ⟨G,t,h⟩ := j
  refine ⟨_,pipe_at r t,(restrict_iff _).mp ?_⟩
  rw [fusion _ _ h, (restrict_iff _).mpr k]

def unitArrow : Arrow Bool Bool := fun _ => id

theorem unit_runs : Runs bit bit (value (Term.k ▹ Term.identity)) unitArrow := by
  intro n x
  rw [value_app,vk,vi]
  rfl

theorem unit_fixed : restrict unitArrow = unitArrow := by
  apply (restrict_iff unitArrow).mpr
  have h : flatten unitArrow = id := by funext l; simp [flatten,unitArrow]
  rw [h]
  exact ⟨fun _ => rfl,fun u v => by simp [residual]⟩

theorem commute_iff (j : g ∈ operators) :
    g ∈ domain ↔ ∀ f ∈ operators,
      value inspect •ₐ (value onlineProgram •ₐ (value pipe •ₐ f •ₐ g)) =
      value inspect •ₐ (value pipe •ₐ (value onlineProgram •ₐ f) •ₐ g) := by
  refine ⟨fun h _ i => commute i h,fun h => ?_⟩
  have k := h _ ((typed _).mpr ⟨_,unit_runs⟩)
  obtain ⟨G,t⟩ := (typed _).mp j
  have e := (reflect boolean bit_separated.injective (runs_online (pipe_at unit_runs t))
    (pipe_at (runs_online unit_runs) t)).mp k
  rw [unit_fixed] at e
  exact ⟨G,t,(restrict_iff G).mp e⟩

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
