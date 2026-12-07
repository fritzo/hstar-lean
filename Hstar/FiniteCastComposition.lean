module

public import Hstar.Hereditary.CodeClosure
import Hstar.A.ClosureCriteria
import Hstar.CastComposition

/-!
# Finite criteria for composition of closure casts

To test whether two concrete closures compose to a closure, it suffices to
check that the inner cast fixes each composite output on a finite Böhm tree.
With exact readback for the inner cast, it suffices to apply the outer cast
to each finite typed term and check fixedness under the inner cast.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction

/-- Finite Böhm trees suffice to test preservation of the inner cast's fixed points. -/
theorem TypeConstruction.IsClosure.comp_isClosure_iff_finite {outer inner : Behavior}
    (ho : IsClosure outer) (hi : IsClosure inner) :
    IsClosure (Algebra.comp outer inner) ↔ ∀ t : Bohm 0,
      let y := app outer (app inner (t.denote Fin.elim0))
      app inner y = y := by
  constructor
  · intro h t
    exact (ho.comp_isClosure_iff_preserves_fixed hi).mp h _ (hi.idempotent _)
  · intro h
    apply isClosure_of_finite_idempotent
    · intro x
      rw [Behavior.comp_apply]
      exact (hi.extensive x).trans (ho.extensive _)
    · intro t
      simp only [Behavior.comp_apply, h t, ho.idempotent, le_rfl]

/-- A composite with a readback cast is a closure exactly when the outer cast
sends each closed typed term to another fixed point of the inner cast. -/
theorem Hereditary.CodeReadback.comp_isClosure_iff_typed {n : Nat} {a : Hereditary.Code n}
    (ha : Hereditary.CodeReadback a) {outer : Behavior} (ho : IsClosure outer) :
    IsClosure (Algebra.comp outer (Hereditary.codeRaw a)) ↔
      ∀ t : LambdaKappa 0, Hereditary.CodeTyped Fin.elim0 t a →
        let y := app outer (t.denote Fin.elim0)
        app (Hereditary.codeRaw a) y = y := by
  have hi := (Hereditary.codeRaw_of_readback ha).1
  constructor
  · intro h t ht
    exact (ho.comp_isClosure_iff_preserves_fixed hi).mp h _ (Hereditary.codeRaw_fixes_typed ht)
  · intro h
    apply (ho.comp_isClosure_iff_finite hi).mpr
    intro b
    obtain ⟨t, ht, he⟩ := ha b
    simpa only [he] using h t ht

end Hstar
