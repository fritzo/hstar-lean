module

public import Hstar.SystemF.Certificate
public import Hstar.Oracle.WellFounded

/-! # Two closed equations for numerical totality

Guarding both sides by the input test makes malformed and partial inputs
irrelevant. The first equation checks canonical output and the second
checks that the output passes the test. Together they express exactly
preservation of Scott numerals by an arbitrary pure behavior.
-/

@[expose] public noncomputable section

namespace Hstar.SystemF.Certificate

open Observation Observation.Behavior
open Hstar.PartrecCompiler (num recC rec_zero rec_succ)
open TestingLogic.Testable (natTest natType nat_total_iff)
open Completion.Reach (cases_code code_num valid_num numeral_eq)

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)

def test : Behavior := Algebra.comp natTest natType

def guard (f : Behavior) : Behavior := app (app S test) (Algebra.comp f natType)

theorem guard_apply (f x : Behavior) :
    app (guard f) x = app (Completion.Reach.valid x) (app f (Completion.Reach.code x)) := by
  have hs (a b c : Behavior) : app (app (app S a) b) c =
      app (app a c) (app b c) := Algebra.s_apply _ _ _
  rw [guard, hs, test, Behavior.comp_apply, Behavior.comp_apply]
  rfl

theorem guard_num (f : Behavior) (n : Nat) : app (guard f) (num n) = app f (num n) := by
  rw [guard_apply, valid_num, code_num]
  exact Behavior.identity_apply _

theorem guard_eq_iff (f g : Behavior) :
    guard f = guard g ↔ ∀ n, app f (num n) = app g (num n) := by
  constructor
  · intro h n
    rw [← guard_num f, h, guard_num]
  intro h
  apply Behavior.ext
  intro x
  rw [guard_apply, guard_apply]
  rcases cases_code x with hb | ⟨n, _, hn⟩ | ht
  · rw [hb, Behavior.bot_apply, Behavior.bot_apply]
  · rw [hn, h]
  rw [ht, Behavior.top_apply, Behavior.top_apply]

theorem guard_const : guard (app K I) = test := by
  apply Behavior.ext
  intro x
  rw [guard_apply, Behavior.k_apply]
  have he : app test x = Completion.Reach.valid x := Behavior.comp_apply _ _ _
  rw [he]
  rcases cases_code x with hb | ⟨_, hi, _⟩ | ht
  · rw [hb, Behavior.bot_apply]
  · rw [hi]; exact Behavior.identity_apply _
  rw [ht, Behavior.top_apply]

def Numeric (f : Behavior) : Prop := ∀ n, ∃ m, app f (num n) = num m

theorem numeric_iff (f : Behavior) :
    Numeric f ↔ guard (Algebra.comp natType f) = guard f ∧
      guard (Algebra.comp natTest f) = test := by
  rw [guard_eq_iff, ← guard_const, guard_eq_iff]
  simp only [Behavior.comp_apply, Behavior.k_apply]
  constructor
  · intro h
    constructor
    · intro n
      obtain ⟨m, hm⟩ := h n
      rw [hm]
      exact code_num m
    intro n
    obtain ⟨m, hm⟩ := h n
    rw [hm, ← numeral_eq]
    exact TestingLogic.Testable.natTest_numeral _
  rintro ⟨h, k⟩ n
  obtain ⟨m, hm⟩ := (nat_total_iff _).mp ⟨h n, k n⟩
  exact ⟨m, hm.trans (numeral_eq _)⟩

def toChurch : Behavior :=
  app (app recC (church 0)) (app K (val ChurchNumeral.successor))

theorem toChurch_num (n : Nat) : app toChurch (num n) = church n := by
  unfold toChurch
  induction n with
  | zero => rw [rec_zero]
  | succ n ih => rw [rec_succ, Behavior.k_apply, ih]; rfl

def fromChurch : Behavior :=
  Algebra.comp (app (val .box) K) (app (val .box) (val .inr))

theorem fromChurch_num (n : Nat) : app fromChurch (church n) = num n := by
  rw [fromChurch, Behavior.comp_apply]
  change app (box K) (app (box (val .inr)) (church n)) = _
  rw [box_apply, box_apply]
  exact decode n

def adapt (f : Behavior) : Behavior := Algebra.comp fromChurch (Algebra.comp f toChurch)

theorem adapt_num {f : Behavior} {n m : Nat} (h : app f (church n) = church m) :
    app (adapt f) (num n) = num m := by
  rw [adapt, Behavior.comp_apply, Behavior.comp_apply, toChurch_num, h, fromChurch_num]

theorem Derives.numeric {p : Behavior} (hp : Derives Fin.elim0 p (.arr natTy natTy)) :
    Numeric (adapt (close p)) := by
  intro n
  obtain ⟨m, hm⟩ := hp.total n
  exact ⟨m, adapt_num hm⟩

/-- No quantifiers over inputs or proofs remain in the two conclusions. -/
theorem compiled_equations {t : Tm 0 0} (ht : HasType Fin.elim0 t (.arr natTy natTy)) :
    let f := adapt (close (val (erase t)))
    guard (Algebra.comp natType f) = guard f ∧ guard (Algebra.comp natTest f) = test :=
  (numeric_iff _).mp (translate ht).numeric

/-- Feed any function satisfying the two equations to a polymorphic derivation. -/
def liftMap (f : Behavior) := Algebra.comp toChurch (Algebra.comp f fromChurch)

local notation "Endo" => Ty.arr natTy natTy

theorem lift_related {f : Behavior} (h : Numeric f) :
    interp Fin.elim0 Endo (liftMap f) (liftMap f) := by
  intro x y hxy
  obtain ⟨n, rfl, rfl⟩ := (natural_iff x y).mp hxy
  obtain ⟨m, hm⟩ := h n
  rw [liftMap, Behavior.comp_apply, Behavior.comp_apply, fromChurch_num, hm, toChurch_num]
  exact church_related m

theorem lift_roundtrip {f : Behavior} (h : Numeric f) (n : Nat) :
    app (adapt (liftMap f)) (num n) = app f (num n) := by
  obtain ⟨m, hm⟩ := h n
  rw [hm]
  apply adapt_num
  rw [liftMap, Behavior.comp_apply, Behavior.comp_apply, fromChurch_num, hm, toChurch_num]

/-- The input can have any implementation, with no source typing derivation. -/
theorem Derives.transfer {p f : Behavior} (hp : Derives Fin.elim0 p (.arr Endo Endo))
    (canonical : guard (Algebra.comp natType f) = guard f)
    (passes : guard (Algebra.comp natTest f) = test) :
    let g := adapt (app (close p) (liftMap f))
    guard (Algebra.comp natType g) = guard g ∧ guard (Algebra.comp natTest g) = test := by
  have hf := lift_related ((numeric_iff f).mpr ⟨canonical, passes⟩)
  have h := hp.sound Fin.elim0 I I (fun i => Fin.elim0 i)
  apply (numeric_iff _).mp
  intro n
  obtain ⟨m, hm, _⟩ := (natural_iff _ _).mp (h _ _ hf _ _ (church_related n))
  exact ⟨m, adapt_num hm⟩

end Hstar.SystemF.Certificate
