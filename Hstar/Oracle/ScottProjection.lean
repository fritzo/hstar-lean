module

public import Hstar.Oracle.ProjectionClosure
public import Hstar.Oracle.ProjectionRules
public import Hstar.Oracle.ProjectionJoin
public import Hstar.Oracle.ModalClosure
public import Hstar.Oracle.RuleInduction

/-! # Scott numeral programs as one instance of the projection laws

The earlier normalized order, path construction and generation judgments
are recovered without changing the programs used in any of them.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

def scott : Projection := ⟨project,idem⟩

theorem scott_compatible : scott.JoinCompatible := by
  intro x y
  apply (project_eq _ _).mpr
  change extent (app project x ⊔ app project y) = _
  rw [extent_join, extent_project, extent_project, extent_join]

theorem scott_norm (f : Completion) : scott.norm scott f = step f := rfl

theorem scott_through (f g : Completion) : scott.through f g = product f g := rfl

theorem scott_paths (f : Completion) : scott.paths f = paths f := rfl

theorem scott_positive (f : Completion) : scott.positive f = positive f := rfl

theorem scott_total (f : Completion) : scott.Total f ↔ Total f := (total_iff f).symm

theorem scott_generates (f g p : Completion) : scott.Generates scott f g p ↔ Generates f g p :=
  scott.generates_iff scott f g p

end Hstar.Observation.Completion.Kernel
