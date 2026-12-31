module

public import Hstar.Oracle.ArgumentAdjoint
public import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverLeast
import Hstar.Oracle.ObserverOrbit
import Hstar.Oracle.SparseSeeds

/-! # The least observer type above an arbitrary transformer -/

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

def need (f : Completion) := extract ◆ C ⋅ f
def fail (f : Completion) := (Y ◆ SEMI) ◆ C ⋅ (f ◆ K)
def hull (f : Completion) := guard (V ⋅ (need f)) (fail f)

theorem fail_at (x f : Completion) : fail f ⋅ x = BOT ↔ C ⋅ f ⋅ x ◆ K ≤ I := by
  have e : C ⋅ (f ◆ K) ⋅ x = C ⋅ f ⋅ x ◆ K := by
    apply ext_app
    intro y
    rw [tran_apply,comp_apply,comp_apply,tran_apply]
  rw [fail,comp_apply,e,Sparse.name_id.zero]

theorem hull_code (f : Completion) : Code (hull f) := by
  apply guarded (closure_closed _)
  apply binary_of
  intro y
  rw [fail,comp_apply]
  exact dichotomy (Sparse.names_iff.mp Sparse.name_id).2.2 _

theorem has_hull : Has (hull f) x ↔ C ⋅ f ⋅ x ≤ E ⋅ x := by
  rw [hull,has_guard,pre_iff,need,comp_apply,fail_at,evaluation,and_comm]

theorem hull_iff : Has (hull f) x ↔ ∀ g, f ⋅ g ⋅ x ≤ g ⋅ x := by
  rw [has_hull]
  constructor
  · intro k g
    have h := app_mono k (le_refl g)
    rwa [tran_apply,evaluate_at] at h
  intro k
  apply le_of_app_le
  intro g
  rw [tran_apply,evaluate_at]
  exact k g

theorem hull_ge (f : Completion) : f ≤ hull f := by
  apply le_of_app_le
  intro g
  exact ((hull_code f).upper ..).mpr fun _ i => hull_iff.mp i g

theorem hull_le (a : Code r) : hull f ≤ r ↔ f ≤ r := by
  refine ⟨fun h => (hull_ge f).trans h,fun h => ?_⟩
  rw [(hull_code f).subtype a]
  intro x i
  apply hull_iff.mpr
  intro g
  exact (app_mono (app_mono h le_rfl) le_rfl).trans_eq (i.eval a g)

theorem hull_fixed : hull f = f ↔ Code f := by
  refine ⟨fun i => i ▸ hull_code f,fun i => le_antisymm ((hull_le i).mpr le_rfl) (hull_ge f)⟩

theorem hull_mono : Monotone hull :=
  fun _ _ h => (hull_le (hull_code _)).mpr (h.trans (hull_ge _))

end Domain
end Dependent
end Hstar.Observation.Completion
