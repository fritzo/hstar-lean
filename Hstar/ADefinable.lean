module

public import Hstar.ObservationCompletion
import Hstar.CheckedDescriptorTreeProgram

/-! # Definability of the simple type constructor A

A single finite SKJ term enumerates all finite tree inputs, validates their
normalization certificates, admits exactly the checked masked pairs, and
interprets their compact descriptors. Effective adaptive density identifies
its denotation with the specified supremum of all admissible pairs.
-/

namespace Hstar.Term

/-- The explicit finite SKJ witness for the simple type constructor. -/
public def aConstructorBody : Term :=
  .app .quotedTrees (.comp .quotedPairDescriptor (.treeProgram TreeExpr.checkedDescriptorProgram))

/-- Kernel-opaque wrapper for `aConstructorBody`. Without it, the kernel's
lazy delta reduction unfolds the compiled program (the highest definition in
the library) before cheaper definitions in every nearby defeq check, costing
seconds per downstream declaration both when building and when replaying. -/
opaque aConstructorWrapped : {t : Term // t = aConstructorBody} := ⟨_, rfl⟩

/-- The finite SKJ witness for the simple type constructor, equal to the
explicit term `aConstructorBody` by `aConstructor_def`. -/
public def aConstructor : Term := aConstructorWrapped.1

public theorem aConstructor_def : aConstructor = aConstructorBody := aConstructorWrapped.2

end Hstar.Term

@[expose] public section

namespace Hstar.Observation.Completion

/-- Equality with the specified completed supremum, not merely soundness
or a least-upper-bound property restricted to definable upper bounds. -/
theorem aConstructor_eq_A : embed (Algebra.denote .aConstructor) = A := by
  rw [Term.aConstructor_def]
  exact quotedCheckedDescriptor_eq_A _ TreeFunction.checkedDescriptor.realizes

/-- The simple type constructor A has a finite closed SKJ definition. -/
theorem a_definable : ADefinable := ⟨.aConstructor, aConstructor_eq_A⟩

end Hstar.Observation.Completion
