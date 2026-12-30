module

public import Hstar.Oracle.KernelPower
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.DataTerms

/-! # One native order premise expresses arbitrary computable accessibility
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open Hstar.ClosedLambda
open Reach Kernel DataTerms
local notation "BOT" => Completion.embed (⊥ : Behavior)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def projection := termOf natGuard ◆ (Term.b ▹ Term.div)
def transfer (e : Behavior) := projection ◆ (Term.c ▹ termOf (transition e))

theorem projection_value : value projection = Kernel.project := by
  rw [projection,value_comp,value_app]
  simp only [value,denote_termOf,Kernel.project,Behavior.div]
  rfl

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem transition_at (h : Trees.ComputesChild e r) (n : ℕ) (x : Completion) :
    app (Completion.embed (Behavior.app (transition e) (num n))) x = BOT ↔
    ∀ i, r i n → i ∈ extent x := by
  let a := fun i => Completion.embed (Behavior.box (num i))
  have z : Completion.embed (Behavior.app (transition e) (num n)) = ⨆ i, ⨆ (_ : r i n), a i := by
    apply le_antisymm
    · exact (transition_le h n _).mpr fun i j => le_iSup_of_le i (le_iSup_of_le j le_rfl)
    exact iSup_le fun i => iSup_le fun j => (transition_le h n _).mp le_rfl i j
  have k (i) : app (a i) x = app x (Completion.embed (num i)) := by
    unfold a
    approximate_completion
    exact Behavior.box_apply _ _
  rw [z]
  simp only [iSup_app_left,k,extent,Set.mem_ofPred_eq,le_antisymm_iff,embed_bot_le,and_true,
    iSup_le_iff]

theorem closure_test (h : Trees.ComputesChild e r) (x : Completion) :
    app (value projection) x ≤ app (value (transfer e)) x ↔
      ∀ n, (∀ i, r i n → i ∈ extent x) → n ∈ extent x := by
  rw [transfer,value_comp,comp_apply,projection_value,project_order]
  refine forall_congr' fun n => imp_congr ?_ Iff.rfl
  change app (app (value _) x) (Completion.embed (num n)) = BOT ↔ _
  rw [value_app]
  change app (app (app (Completion.embed (Algebra.denote Term.c)) _) x) _ = _ ↔ _
  rw [tran_apply,value,denote_termOf,app_embed,transition_at h]

theorem accessibility (h : Trees.ComputesChild e r) (n : ℕ) :
    (∀ x, app (value projection) x ≤ app (value (transfer e)) x →
      app x (Completion.embed (num n)) = BOT) ↔ Acc r n := by
  constructor
  · intro t
    let a := {i | Acc r i}
    change n ∈ a
    have k := t (reprSet a) ((closure_test h _).mpr (by
      rw [extent_repr]
      exact fun i d => Acc.intro i d))
    rw [← extent_repr a]
    exact k
  intro a x t
  induction a with
  | intro m _ ih => exact (closure_test h x).mp t _ ih

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
