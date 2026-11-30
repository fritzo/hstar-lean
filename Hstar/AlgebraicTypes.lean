module

public import Hstar.AlgebraicCasts
public import Hstar.Polynomial.Erasure
import Hstar.A.Applications

/-!
# Raw MAAYBE, SUUM, and PROOD are closures

The common finite rounding theorem supplies natural outputs for valid
sources. The existing SEMI rejection theorems handle every other source.
All three outer V wrappers are therefore redundant in concrete H*.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior

open Polynomial

def maaybeArity : Fin 2 → Nat := Fin.cases 1 (Fin.cases 0 Fin.elim0)
def suumArity : Fin 2 → Nat := fun _ => 1
def proodArity : Fin 1 → Nat := fun _ => 2

def maaybeCast : Polynomial.Cast maaybeArity where
  raw := rawMaaybe
  transport := maaybeTransport
  transport_apply := by
    intro r s f env
    change app (app (app (maaybeTransport r s) f) (env 1)) (env 0) =
      app r (app (app f (app s (env 1))) (Algebra.comp s (env 0)))
    exact maaybeTransport_apply _ _ _ _ _
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .maaybeTransport) (f :: xs) z

def suumCast : Polynomial.Cast suumArity where
  raw := rawSuum
  transport := suumTransport
  transport_apply := by
    intro r s f env
    change app (app (app (suumTransport r s) f) (env 1)) (env 0) =
      app r (app (app f (Algebra.comp s (env 1))) (Algebra.comp s (env 0)))
    exact suumTransport_apply _ _ _ _ _
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .suumTransport) (f :: xs) z

def proodCast : Polynomial.Cast proodArity where
  raw := rawProod
  transport := proodTransport
  transport_apply := by
    intro r s f env
    change app (app (proodTransport r s) f) (env 0) =
      app r (app f (app (app (Algebra.denote .b) (app (Algebra.denote .b) s)) (env 0)))
    exact proodTransport_apply _ _ _ _
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .proodTransport) (f :: xs) z

theorem maaybeErase_eq_polynomial (f : Behavior) :
    maaybeErase f = Polynomial.erase maaybeArity f := by
  apply ext
  intro z
  rw [maaybeErase_apply, Polynomial.erase_apply]
  rfl

theorem suumErase_eq_polynomial (f : Behavior) :
    suumErase f = Polynomial.erase suumArity f := by
  apply ext
  intro z
  rw [suumErase_apply, Polynomial.erase_apply]
  rfl

theorem proodErase_eq_polynomial (f : Behavior) :
    proodErase f = Polynomial.erase proodArity f := by
  apply ext
  intro z
  rw [proodErase_apply, Polynomial.erase_apply]
  rfl

theorem maaybeErase_rawMaaybe (f : Behavior) :
    maaybeErase (app rawMaaybe f) = app semiCandidate (maaybeErase f) := by
  simpa only [maaybeErase_eq_polynomial, maaybeCast] using maaybeCast.erase_raw f

theorem suumErase_rawSuum (f : Behavior) :
    suumErase (app rawSuum f) = app semiCandidate (suumErase f) := by
  simpa only [suumErase_eq_polynomial, suumCast] using suumCast.erase_raw f

theorem proodErase_rawProod (f : Behavior) :
    proodErase (app rawProod f) = app semiCandidate (proodErase f) := by
  simpa only [proodErase_eq_polynomial, proodCast] using proodCast.erase_raw f

theorem maaybe_valid_iff (f : Behavior) :
    Polynomial.Valid maaybeArity f ↔ maaybeErase f ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (maaybeErase f) z ≤ app (Algebra.denote .identity) z
    rw [maaybeErase_apply, identity_apply]
    exact h z
  · intro h z
    have he := app_mono h (le_refl z)
    rw [maaybeErase_apply, identity_apply] at he
    exact he

theorem suum_valid_iff (f : Behavior) :
    Polynomial.Valid suumArity f ↔ suumErase f ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (suumErase f) z ≤ app (Algebra.denote .identity) z
    rw [suumErase_apply, identity_apply]
    exact h z
  · intro h z
    have he := app_mono h (le_refl z)
    rw [suumErase_apply, identity_apply] at he
    exact he

theorem prood_valid_iff (f : Behavior) :
    Polynomial.Valid proodArity f ↔ proodErase f ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (proodErase f) z ≤ app (Algebra.denote .identity) z
    rw [proodErase_apply, identity_apply]
    exact h z
  · intro h z
    have he := app_mono h (le_refl z)
    rw [proodErase_apply, identity_apply] at he
    exact he

private theorem maaybeCast_raise (f : Behavior) (h : ¬ Polynomial.Valid maaybeArity f) :
    app maaybeCast.raw f = ⊤ := rawMaaybe_raise (fun he => h ((maaybe_valid_iff f).mpr he))

private theorem suumCast_raise (f : Behavior) (h : ¬ Polynomial.Valid suumArity f) :
    app suumCast.raw f = ⊤ := rawSuum_raise (fun he => h ((suum_valid_iff f).mpr he))

private theorem proodCast_raise (f : Behavior) (h : ¬ Polynomial.Valid proodArity f) :
    app proodCast.raw f = ⊤ := rawProod_raise (fun he => h ((prood_valid_iff f).mpr he))

theorem rawMaaybe_natural {f : Behavior} (hf : f ≤ maaybeEnvelope) : MaaybeNatural (app rawMaaybe f) := by
  have hn := Polynomial.raw_natural maaybeCast f
    ((maaybe_valid_iff f).mpr ((maaybeErase_le_identity_iff f).mpr hf))
  intro s x y
  exact hn s (Fin.cases y (Fin.cases x Fin.elim0))

theorem rawSuum_natural {f : Behavior} (hf : f ≤ suumEnvelope) : SuumNatural (app rawSuum f) := by
  have hn := Polynomial.raw_natural suumCast f
    ((suum_valid_iff f).mpr ((suumErase_le_identity_iff f).mpr hf))
  intro s x y
  exact hn s (Fin.cases y (Fin.cases x Fin.elim0))

theorem rawProod_natural {f : Behavior} (hf : f ≤ proodEnvelope) : ProodNatural (app rawProod f) := by
  have hn := Polynomial.raw_natural proodCast f
    ((prood_valid_iff f).mpr ((proodErase_le_identity_iff f).mpr hf))
  intro s h
  exact hn s (Fin.cases h Fin.elim0)

theorem rawMaaybe_idempotent (f : Behavior) : app rawMaaybe (app rawMaaybe f) = app rawMaaybe f :=
  maaybeCast.idempotent maaybeCast_raise f

theorem rawSuum_idempotent (f : Behavior) : app rawSuum (app rawSuum f) = app rawSuum f :=
  suumCast.idempotent suumCast_raise f

theorem rawProod_idempotent (f : Behavior) : app rawProod (app rawProod f) = app rawProod f :=
  proodCast.idempotent proodCast_raise f

/-- The outer V in pomagma's MAAYBE definition is redundant. -/
theorem closure_rawMaaybe : closure rawMaaybe = rawMaaybe := maaybeCast.closure_eq maaybeCast_raise

/-- The outer V in pomagma's SUUM definition is redundant. -/
theorem closure_rawSuum : closure rawSuum = rawSuum := suumCast.closure_eq suumCast_raise

/-- The outer V in pomagma's PROOD definition is redundant. -/
theorem closure_rawProod : closure rawProod = rawProod := proodCast.closure_eq proodCast_raise

theorem rawMaaybe_preservesJoin : PreservesJoin rawMaaybe := maaybeCast.preservesJoin maaybeCast_raise

theorem rawSuum_preservesJoin : PreservesJoin rawSuum := suumCast.preservesJoin suumCast_raise

theorem rawProod_preservesJoin : PreservesJoin rawProod := proodCast.preservesJoin proodCast_raise

theorem rawMaaybe_is_closure : (Algebra.denote .identity : Behavior) ≤ rawMaaybe ∧
    Algebra.comp rawMaaybe rawMaaybe = rawMaaybe := maaybeCast.is_closure maaybeCast_raise

theorem rawSuum_is_closure : (Algebra.denote .identity : Behavior) ≤ rawSuum ∧
    Algebra.comp rawSuum rawSuum = rawSuum := suumCast.is_closure suumCast_raise

theorem rawProod_is_closure : (Algebra.denote .identity : Behavior) ≤ rawProod ∧
    Algebra.comp rawProod rawProod = rawProod := proodCast.is_closure proodCast_raise

end Hstar.Observation.Behavior
