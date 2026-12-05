module

public import Hstar.Polynomial.HeadRepair
public import Hstar.Polynomial.Compatibility
public import Hstar.Hereditary.CodeCombinators

/-! A finite source term describing a Church polynomial signature. The two
fields are the generator of its raw A cast and its eraser. The unary
certificate ties both fields to the same signature. -/

@[expose] public section

namespace Hstar.Pomagma.Polynomial

open Hstar.Polynomial
open Observation (Behavior)
open Observation.Behavior
open Hereditary.CodeCombinator (fstSel sndSel pair_fst pair_snd)

def signatureTerm {m : Nat} (arity : Fin m → Nat) : Term :=
  .app (.app .pair (generator arity)) (eraseTerm arity)

def signatureCode {m : Nat} (arity : Fin m → Nat) : Behavior :=
  Algebra.denote (signatureTerm arity)

def IsSignature (c : Behavior) : Prop :=
  ∃ (m : Nat) (arity : Fin m → Nat), signatureCode arity = c

abbrev signatureCast (c : Behavior) : Behavior := app aConstructor (app c fstSel)

abbrev signatureErase (c x : Behavior) : Behavior := app (app c sndSel) x

theorem isSignature_code {m : Nat} (arity : Fin m → Nat) :
    IsSignature (signatureCode arity) :=
  ⟨m, arity, rfl⟩

theorem signatureCast_code {m : Nat} (arity : Fin m → Nat) :
    signatureCast (signatureCode arity) = raw arity := by
  change app aConstructor (app (Algebra.pair _ _) fstSel) = raw arity
  rw [pair_fst]
  rfl

theorem signatureErase_code {m : Nat} (arity : Fin m → Nat) (x : Behavior) :
    signatureErase (signatureCode arity) x = erase arity x := by
  change app (app (Algebra.pair _ _) sndSel) x = erase arity x
  rw [pair_snd]
  rfl

theorem IsSignature.erase_cast {c : Behavior} (hc : IsSignature c) (x : Behavior) :
    signatureErase c (app (signatureCast c) x) = app rawSemi (signatureErase c x) := by
  obtain ⟨m, arity, rfl⟩ := hc
  rw [signatureCast_code, signatureErase_code, signatureErase_code, rawSemi_eq_semiCandidate]
  exact (cast arity).erase_raw x

theorem IsSignature.reject {c x : Behavior} (hc : IsSignature c)
    (hx : ¬ signatureErase c x ≤ Algebra.denote .identity) :
    app (signatureCast c) x = (Top.top : Behavior) := by
  obtain ⟨m, arity, rfl⟩ := hc
  rw [signatureCast_code]
  apply (cast arity).rejects_invalid
  rw [signatureErase_code] at hx
  exact fun h => hx ((valid_iff_erase_le_identity arity x).mp h)

/-- Exact executable head repair from the same source signature. -/
theorem signatureCast_head {m n : Nat} (arity : Fin m → Nat) (p : HeadProgram n) :
    app (signatureCast (signatureCode arity)) (Algebra.denote p.term) =
      Algebra.denote (repairProgramHead arity (p.forSignature m)) ⊔
        app (app rawSemi (signatureErase (signatureCode arity) (Algebra.denote p.term))) Bot.bot := by
  rw [signatureCast_code, signatureErase_code]
  exact (cast arity).repairHead_spec p

/-- Certificate on an existing composition of two polynomial casts.
No table of pairs of signature codes is required. -/
def IsDivComposition (t : Behavior) : Prop :=
  ∃ (m n : Nat) (a : Fin m → Nat) (b : Fin n → Nat),
    t = Algebra.comp (signatureCast (signatureCode a)) (signatureCast (signatureCode b)) ∧
      ∀ i, ¬ CompatibleSlot a b i

theorem IsDivComposition.eq_div {t : Behavior} (ht : IsDivComposition t) : t = div := by
  obtain ⟨m, n, a, b, rfl, h⟩ := ht
  rw [signatureCast_code, signatureCast_code]
  exact (raw_comp_eq_div_iff a b).mpr h

end Hstar.Pomagma.Polynomial
