module

public import Hstar.Polynomial.Types
public import Hstar.DataConstructors
public import Hstar.Polynomial.Erasure

/-!
# BOOX: the raw one-field tuple closure

BOOX is the one-constructor polynomial signature with one payload field.
Its finite A generator transports a source e by λf. r (e (s ∘ f)),
where r ∘ s ≤ I. Here I is identity and ∘ is composition. The raw cast
already equals its V closure and preserves binary joins, including joins
of distinct boxes; it does not disambiguate them into a single box.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior

def booxArity : Fin 1 → Nat := fun _ => 1

end Hstar.Observation.Behavior

namespace Hstar.Term

def booxTransport : Term := Polynomial.generator Observation.Behavior.booxArity

def rawBoox : Term := .app .aConstructor .booxTransport

end Hstar.Term

namespace Hstar.Observation.Behavior

def rawBoox : Behavior := Algebra.denote .rawBoox

theorem rawBoox_eq_polynomial : rawBoox = Polynomial.raw booxArity := rfl

theorem booxTransport_apply (r s e f : Behavior) :
    app (app (app (app (Algebra.denote .booxTransport) r) s) e) f =
      app r (app e (Algebra.comp s f)) := by
  have h := Polynomial.generator_apply booxArity r s e (fun _ => f)
  simp only [booxArity, Polynomial.handlers, Polynomial.post,
    applyList, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append] at h
  change app (app (Polynomial.transport booxArity r s) e) f =
    app r (app e (app (app (Algebra.denote .b) s) f))
  exact h

theorem closure_rawBoox : closure rawBoox = rawBoox := Polynomial.raw_closure booxArity

theorem rawBoox_extensive (e : Behavior) : e ≤ app rawBoox e :=
  Polynomial.raw_extensive booxArity e

theorem rawBoox_idempotent (e : Behavior) : app rawBoox (app rawBoox e) = app rawBoox e :=
  Polynomial.raw_idempotent booxArity e

theorem rawBoox_preservesJoin : PreservesJoin rawBoox := Polynomial.raw_preservesJoin booxArity

theorem rawBoox_bot : app rawBoox ⊥ = ⊥ :=
  (Polynomial.cast booxArity).fixed_of_natural (Polynomial.Natural.bot booxArity)

theorem rawBoox_top : app rawBoox ⊤ = ⊤ := (Polynomial.cast booxArity).top

theorem rawBoox_box (x : Behavior) : app rawBoox (box x) = box x := by
  apply (Polynomial.cast booxArity).fixed_of_natural
  intro s env
  simp only [List.ofFn_succ, Polynomial.handlers, Polynomial.post, booxArity, Nat.rec_one, Fin.isValue,
      List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, applyList, box_apply]
  exact (Algebra.b_apply s (env 0) x).le

theorem booxErase_eq_polynomial (e : Behavior) :
    Algebra.comp e (Algebra.denote .k) = Polynomial.erase booxArity e := by
  apply ext
  intro z
  rw [comp_apply, Polynomial.erase_apply]
  rfl

/-- The constant-handler erasure of BOOX is exactly SEMI of its source erasure. -/
theorem booxErase_rawBoox (e : Behavior) :
    Algebra.comp (app rawBoox e) (Algebra.denote .k) =
      app semiCandidate (Algebra.comp e (Algebra.denote .k)) := by
  simpa only [booxErase_eq_polynomial, Polynomial.cast, rawBoox_eq_polynomial] using
    (Polynomial.cast booxArity).erase_raw e

/-- Erasure supplies the constant handler K z; validity means e (K z) ≤ z. -/
theorem boox_valid_iff (e : Behavior) :
    Polynomial.Valid booxArity e ↔ Algebra.comp e (Algebra.denote .k) ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (Algebra.comp e (Algebra.denote .k)) z ≤ app (Algebra.denote .identity) z
    rw [comp_apply, identity_apply]
    simpa [Polynomial.Valid, booxArity, Polynomial.constant, raise, applyList,
      List.ofFn_succ] using h z
  · intro h z
    have hz := app_mono h (le_refl z)
    rw [comp_apply, identity_apply] at hz
    simpa [booxArity, Polynomial.constant, raise, applyList, List.ofFn_succ] using hz

theorem rawBoox_reject (e : Behavior)
    (invalid : ¬ Algebra.comp e (Algebra.denote .k) ≤ Algebra.denote .identity) :
    app rawBoox e = ⊤ :=
  (Polynomial.cast booxArity).rejects_invalid e (fun h => invalid ((boox_valid_iff e).mp h))

/-- The source theory states rejection as an unconditional disjunction. -/
theorem rawBoox_valid_or_top (e : Behavior) :
    Algebra.comp e (Algebra.denote .k) ≤ Algebra.denote .identity ∨ app rawBoox e = ⊤ := by
  by_cases h : Algebra.comp e (Algebra.denote .k) ≤ Algebra.denote .identity
  · exact Or.inl h
  · exact Or.inr (rawBoox_reject e h)

end Hstar.Observation.Behavior
