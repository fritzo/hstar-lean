module

public import Hstar.PlotkinNat
public import Mathlib.Computability.RE
import Hstar.PartrecCompiler
import Hstar.SemiWall
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# Convergence of closed SKJ terms is undecidable

The compiled universal function reduces the halting problem to convergence. It
follows that `t <= I` is not recursively enumerable, and neither are the
admissible pairs.
-/

@[expose] public noncomputable section

namespace Hstar.PartrecCompiler

open Observation Observation.Behavior
open Hstar.Plotkin (num)
open Hstar.PlotkinNat (natCode natCode_val_some)

/-- A concrete numbering of closed SKJ terms. -/
def encodeTerm : Term → ℕ
  | .s => 0
  | .k => 1
  | .j => 2
  | .app f x => Nat.pair (encodeTerm f) (encodeTerm x) + 3

theorem encodeTerm_injective : Function.Injective encodeTerm := by
  intro t
  induction t with
  | s => intro u h; cases u <;> simp_all [encodeTerm]
  | k => intro u h; cases u <;> simp_all [encodeTerm]
  | j => intro u h; cases u <;> simp_all [encodeTerm]
  | app f x ihf ihx =>
      intro u h
      cases u with
      | s => simp [encodeTerm] at h
      | k => simp [encodeTerm] at h
      | j => simp [encodeTerm] at h
      | app g y =>
          have hp : Nat.pair (encodeTerm f) (encodeTerm x) =
              Nat.pair (encodeTerm g) (encodeTerm y) := by
            simpa [encodeTerm] using h
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
          rw [ihf h1, ihx h2]

/-- The closed term for a Scott numeral. -/
def numTerm : ℕ → Term
  | 0 => .k
  | n + 1 => .app .inr (numTerm n)

theorem denote_numTerm (n : ℕ) : (Algebra.denote (numTerm n) : Behavior) = num n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change app (Algebra.denote .inr) (Algebra.denote (numTerm n)) = _
      rw [ih]
      rfl

theorem primrec_encodeNum : Primrec fun n => encodeTerm (numTerm n) := by
  have hrec : Primrec fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1
        (fun _ ih => Nat.pair (encodeTerm .inr) ih + 3) n :=
    Primrec.nat_rec₁ 1 (Primrec.nat_add.comp
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.snd) (Primrec.const 3)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
      change Nat.pair (encodeTerm .inr) (Nat.rec _ _ n) + 3 = _
      rw [ih]
      rfl

/-- A compiled universal program: `universal c` runs code `c` on input 0. -/
theorem exists_universal : ∃ U : Term, ∀ c : Nat.Partrec.Code,
    app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0) := by
  have hp : Nat.Partrec fun n => (Denumerable.ofNat Nat.Partrec.Code n).eval 0 :=
    Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0))
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.mp hp
  obtain ⟨U, hU⟩ := exists_program u
  refine ⟨U, fun c => ?_⟩
  rw [hU, hu]
  simp

/-- The numbered terms that converge. -/
def ConvergesCode (n : ℕ) : Prop := ∃ t, encodeTerm t = n ∧ Converges (.ofTerm t)

/-- The numbered terms below the identity. -/
def LeIdentityCode (n : ℕ) : Prop :=
  ∃ t : Term, encodeTerm t = n ∧ (Algebra.denote t : Behavior) ≤ Algebra.denote .identity

/-- The numbered admissible pairs. -/
def AdmissibleCode (n : ℕ) : Prop :=
  ∃ r t : Term, Nat.pair (encodeTerm r) (encodeTerm t) = n ∧
    Algebra.Admissible (Algebra.denote r : Behavior) (Algebra.denote t)

theorem num_val_ne_bot {p : Part ℕ} (h : p.Dom) : natCode.val p ≠ ⊥ := by
  intro hb
  have hm := Part.get_mem h
  rw [natCode.val_of_mem hm] at hb
  have ht := natCode.test_code (p.get h) (p.get h) rfl
  rw [hb, natCode.test_bot] at ht
  exact Hstar.Plotkin.idB_ne_bot ht.symm

section Reductions

variable (U : Term)
  (hU : ∀ c : Nat.Partrec.Code, app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0))

/-- The term running code `c`. -/
def haltTerm (c : Nat.Partrec.Code) : Term := .app U (numTerm (Encodable.encode c))

theorem computable_haltTerm : Computable fun c => encodeTerm (haltTerm U c) := by
  have h : Computable fun c : Nat.Partrec.Code =>
      Nat.pair (encodeTerm U) (encodeTerm (numTerm (Encodable.encode c))) + 3 :=
    (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const _)
      (primrec_encodeNum.comp Primrec.encode)) (Primrec.const 3)).to_comp
  exact h

include hU

theorem haltTerm_converges (c : Nat.Partrec.Code) :
    Converges (.ofTerm (haltTerm U c)) ↔ (c.eval 0).Dom := by
  have he : (Algebra.denote (haltTerm U c) : Behavior) = natCode.val (c.eval 0) := by
    change app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU]
  rw [converges_iff_ne_bot, ← denote_eq, he]
  constructor
  · intro h
    by_contra hd
    exact h (natCode.val_of_not_dom hd)
  · exact num_val_ne_bot

end Reductions

/-- ST2: convergence of closed SKJ terms is undecidable. -/
theorem convergence_undecidable : ¬ ComputablePred ConvergesCode := by
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    ⟨_, computable_haltTerm U, fun c => ?_⟩ h)
  constructor
  · intro hc
    exact ⟨_, rfl, (haltTerm_converges U hU c).mpr hc⟩
  · rintro ⟨t, ht, hconv⟩
    rw [encodeTerm_injective ht] at hconv
    exact (haltTerm_converges U hU c).mp hconv

/-- `t <= I` is not recursively enumerable. -/
theorem le_identity_not_re : ¬ REPred LeIdentityCode := by
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  have hG : Computable fun c => encodeTerm (.app .div (haltTerm U c)) := by
    have : Computable fun c : Nat.Partrec.Code =>
        Nat.pair (encodeTerm .div) (encodeTerm (haltTerm U c)) + 3 :=
      Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
        ((Primrec₂.natPair.to_comp).comp (Computable.const _) (computable_haltTerm U))))
    exact this
  have hre : REPred fun c => LeIdentityCode (encodeTerm (.app .div (haltTerm U c))) :=
    Partrec.comp h hG
  refine ComputablePred.halting_problem_not_re 0 (hre.of_eq fun c => ?_)
  rw [← haltTerm_converges U hU c, converges_iff_not_div_le_identity, not_not]
  constructor
  · rintro ⟨t, ht, hle⟩
    rwa [encodeTerm_injective ht] at hle
  · exact fun hle => ⟨_, rfl, hle⟩

/-- `t <= I` is undecidable. -/
theorem le_identity_undecidable : ¬ ComputablePred LeIdentityCode :=
  fun h => le_identity_not_re h.to_re

/-- The admissible pairs of closed terms are not recursively enumerable. -/
theorem admissible_not_re : ¬ REPred AdmissibleCode := by
  intro h
  have hG : Computable fun n : ℕ => Nat.pair n (encodeTerm .identity) :=
    (Primrec₂.natPair.comp Primrec.id (Primrec.const _)).to_comp
  have hre : REPred fun n => AdmissibleCode (Nat.pair n (encodeTerm .identity)) :=
    Partrec.comp h hG
  refine le_identity_not_re (hre.of_eq fun n => ?_)
  constructor
  · rintro ⟨r, u, he, hadm⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
    rw [encodeTerm_injective h2] at hadm
    exact ⟨r, h1, (admissible_identity_iff _).mp hadm⟩
  · rintro ⟨t, rfl, hle⟩
    exact ⟨t, .identity, rfl, (admissible_identity_iff _).mpr hle⟩

end Hstar.PartrecCompiler
