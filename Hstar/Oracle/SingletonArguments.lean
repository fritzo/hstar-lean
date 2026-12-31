module

public import Hstar.Oracle.ObserverQuantifier
public import Hstar.Oracle.ObserverSingleton
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.SparseSeeds

/-! # Dependent functions with a singleton as the input description -/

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
open Sparse

def read (s : Completion) := s ⋅ I ⋅ BOT

theorem read_single (x : Completion) : read (single x) = x := by
  rw [read,single_at,sup_app,k_apply,identity_apply,
    annihilator_apply_of_le (embed_bot_le _),sup_eq_right.mpr (embed_bot_le _)]

theorem dual_single (x : Completion) : single x ⋅ BOT = annihilator x := by
  apply ext_app
  intro y
  rw [single,at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]

theorem reconstruct : single x = y ↔ read y = x ∧ Names x (y ⋅ BOT) ∧
    restrict (J ⋅ x) (y ⋅ BOT) = y := by
  constructor
  · rintro rfl
    rw [read_single,dual_single]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨_,m,k⟩
  exact (singleton_law.mp m).symm.trans k

theorem supplied (x : Completion) : Names (x ⋅ BOT) (single x ⋅ BOT ◆ K) := by
  have h := constants.pull (show Names x (single x ⋅ BOT) from dual_single _)
  rwa [tran_apply,identity_apply] at h

def dependent (s t : Completion) := product (read s) (s ⋅ BOT ◆ K) t

theorem Family.dependent (a : Family r t) : Code (Domain.dependent (single r) t) := by
  rw [Domain.dependent,read_single]
  exact a.product (supplied _)

theorem Family.typed (a : Family r t) :
    Has (Domain.dependent (single r) t) f ↔ r ⋅ f = f ∧ Section r t f := by
  rw [Domain.dependent,read_single]
  exact a.contains (supplied _)

def endos (s : Completion) := dependent s (K ⋅ read s)

theorem Code.constant (a : Code r) (b : Code t) : Family r (K ⋅ t) :=
  ⟨a,fun {_} _ => by rw [k_apply]; exact b⟩

theorem Code.endos (a : Code r) :
    Code (Domain.endos (single r)) ∧
    (∀ f, Has (Domain.endos (single r)) f ↔ r ⋅ f = f ∧ ∀ x, Has r x → Has r (f ⋅ x)) := by
  rw [Domain.endos,read_single]
  refine ⟨(a.constant a).dependent,fun f => ?_⟩
  rw [(a.constant a).typed]
  simp only [Section,k_apply]

theorem adjoint (a : Adj f g) (x : Completion) :
    restrict (J ⋅ (g ⋅ read (single x))) (single x ⋅ BOT ◆ f) = single (g ⋅ x) := by
  rw [read_single,← singleton_law]
  exact a.pull (dual_single _)

end Domain
end Dependent
end Hstar.Observation.Completion
