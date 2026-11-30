module

public import Hstar.A.SimpleIdentity

/-! The canonical finite A term, with its exact completed denotation. -/

namespace Hstar.Term

/-- The explicit finite SKJ witness for the simple type constructor. -/
@[expose] public def aConstructorBody : Term := ASimpleIdentity.term

/-- Keep downstream proofs independent of the expanded SKJ syntax. -/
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
  exact ASimpleIdentity.term_eq_A

/-- The simple type constructor A has a finite closed SKJ definition. -/
theorem a_definable : ADefinable := ⟨.aConstructor, aConstructor_eq_A⟩

end Hstar.Observation.Completion
