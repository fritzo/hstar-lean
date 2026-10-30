module

public import Hstar.CheckedDescriptorTreeProgram

/-! # Definability of the simple type constructor A

A single finite SKJ term enumerates all finite tree inputs, validates their
normalization certificates, admits exactly the checked masked pairs, and
interprets their compact descriptors. Effective adaptive density identifies
its denotation with the specified supremum of all admissible pairs.
-/

@[expose] public section

namespace Hstar.Term

/-- The finite SKJ witness for the simple type constructor. -/
def aConstructor : Term :=
  .app .quotedTrees (.comp .quotedPairDescriptor (.treeProgram TreeExpr.checkedDescriptorProgram))

end Hstar.Term

namespace Hstar.Observation.Completion

/-- Equality with the specified completed supremum, not merely soundness
or a least-upper-bound property restricted to definable upper bounds. -/
theorem aConstructor_eq_A : embed (Algebra.denote .aConstructor) = A :=
  quotedCheckedDescriptor_eq_A _ TreeFunction.checkedDescriptor.realizes

/-- The simple type constructor A has a finite closed SKJ definition. -/
theorem a_definable : ADefinable := ⟨.aConstructor, aConstructor_eq_A⟩

end Hstar.Observation.Completion
