module

import Mathlib.Data.List.OfFn
public import Hstar.AffineData.Basis
public import Hstar.Trellis
public import Hstar.FiniteShape
import Hstar.AffineData
import Hstar.Trellis.Scott

/-!
# Affine finite tables suffice for the Scott traversal

Each finite alphabet admits a fixed-width Boolean code. Both curried
lookup and emission have affine representatives. The traversal of
the rows is shared by every table.
-/

@[expose] public section

namespace Hstar.Trellis

open AffineData TypeConstruction
open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable
local notation "bits" => encodeList bool
local infixl:70 " ⬝ " => Behavior.app

variable {A : Type}

private theorem codes (A : Type) [Finite A] :
    ∃ (n : Nat) (code : A → Word), Function.Injective code ∧ ∀ a, (code a).length = n := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨n, fun a => List.ofFn (fun i => decide (e a = i)), ?_, fun _ => List.length_ofFn⟩
  intro a b h
  have he := congrFun (List.ofFn_injective h) (e b)
  exact e.injective (by simpa using he)

private theorem lookup [Nonempty A] {code : A → Word} {n : Nat}
    (inj : Function.Injective code) (len : ∀ a, (code a).length = n)
    (answer : A → Behavior) (ha : ∀ a, Affine (answer a)) :
    ∃ f, Affine f ∧ ∀ a, f ⬝ bits (code a) = answer a := by
  obtain ⟨f, hf, h⟩ := finite_table n (answer ∘ Function.invFun code) (fun _ _ => ha _)
  refine ⟨f, hf, fun a => ?_⟩
  rw [h _ (len a), Function.comp_apply, Function.leftInverse_invFun inj a]

/-- The optional pair of a Boolean and a shorter word gives a finite
polynomial closure. The Boolean base fixes the empty word K. -/
def wordShape : Nat → FiniteShape
  | 0 => .bool
  | n + 1 => .maybe (.prod .bool (wordShape n))

theorem wordShape_fixes (n : Nat) (xs : Word) (h : xs.length ≤ n) :
    (wordShape n).cast ⬝ bits xs = bits xs := by
  induction n generalizing xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
    exact boolCast_k
  | succ n ih =>
    apply (maybeType_fixed_iff (FiniteShape.prod .bool (wordShape n)).sound.closed).mpr
    cases xs with
    | nil => exact Or.inr (Or.inr (Or.inl rfl))
    | cons b xs =>
      refine Or.inr (Or.inr (Or.inr ⟨Algebra.pair (bool.encode b) (bits xs), rfl, ?_⟩))
      exact (prodType_fixed_iff bool.isClosure (wordShape n).sound.closed).mpr
        (Or.inr ⟨_, _, rfl, (bool.total_encode b).1, ih xs (Nat.le_of_succ_le_succ h)⟩)

theorem Table.affine [Finite A] (t : Table A) :
    ∃ (n : Nat) (e : A → Behavior) (m o : Behavior),
      (∀ a, (wordShape n).cast ⬝ e a = e a) ∧
      (∀ a, Affine (e a)) ∧ Affine m ∧ Affine o ∧
      (∀ a b, m ⬝ e a ⬝ e b = e (t.mul a b)) ∧ (∀ a, o ⬝ e a = bits (t.emit a)) := by
  let : Nonempty A := ⟨t.stop⟩
  obtain ⟨n, code, hi, hl⟩ := codes A
  let e := fun a => bits (code a)
  have he (a) : Affine (e a) := affine_bool.list _
  have row (a : A) : ∃ f, Affine f ∧ ∀ b, f ⬝ e b = e (t.mul a b) :=
    lookup hi hl (fun b => e (t.mul a b)) (fun _ => he _)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice row
  obtain ⟨m, hm, hm'⟩ := lookup hi hl r (fun a => (hr a).1)
  obtain ⟨o, ho, ho'⟩ := lookup hi hl (fun a => bits (t.emit a)) (fun _ => affine_bool.list _)
  refine ⟨n, e, m, o, fun a => wordShape_fixes n _ (hl a).le, he, hm, ho, ?_, ho'⟩
  intro a b
  exact (congrArg (fun u => u ⬝ e b) (hm' a)).trans ((hr a).2 b)

/-- Every tree has a finite SKJ witness, with exact Scott output on all words. -/
theorem Built.realizes {s : ApplicationDegree.Stage} (h : Built s) :
    ∃ t : Term, s.Realizes (Algebra.denote t) := by
  obtain ⟨_, h⟩ := h
  induction h with
  | table t =>
    obtain ⟨_, e, m, o, _, _, _, _, hm, ho⟩ := t.affine
    obtain ⟨f, hf⟩ := Scott.realizes t e m o hm ho
    obtain ⟨u, rfl⟩ := exists_term f
    exact ⟨u, hf⟩
  | comp _ _ hf hg =>
    obtain ⟨f, ef⟩ := hf
    obtain ⟨g, eg⟩ := hg
    exact ⟨.app (.app .b f) g, ef.comp eg⟩

end Hstar.Trellis
