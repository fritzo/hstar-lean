module

public import Hstar.Solvability
import Mathlib.Order.WellFounded

/-!
# The restricted indexed cancellation system terminates and is confluent

Matching Rᵢ Sᵢ cancels, mismatching Rᵢ Sⱼ raises TOP, and Rᵢ TOP and
Sᵢ TOP raise TOP. These are syntactic upper-bound rules, not pointwise
equations for fixed admissible pairs. In particular no rule raises an
arbitrary section to TOP. That additional rule destroys confluence.
-/

@[expose] public section

namespace Hstar.AIndexedRewriting

inductive Word where
  | input | top
  | retract : Nat → Word → Word
  | sect : Nat → Word → Word
  deriving DecidableEq

inductive Step : Word → Word → Prop where
  | cancel (i w) : Step (.retract i (.sect i w)) w
  | mismatch (i j w) : i ≠ j → Step (.retract i (.sect j w)) .top
  | retract_top (i) : Step (.retract i .top) .top
  | sect_top (i) : Step (.sect i .top) .top
  | under_retract (i) {a b} : Step a b → Step (.retract i a) (.retract i b)
  | under_sect (i) {a b} : Step a b → Step (.sect i a) (.sect i b)

abbrev Steps := Relation.ReflTransGen Step

open Observation (Behavior)
open Observation.Behavior

def Word.denote (r s : Nat → Behavior) (x : Behavior) : Word → Behavior
  | .input => x
  | .top => ⊤
  | .retract i w => app (r i) (w.denote r s x)
  | .sect i w => app (s i) (w.denote r s x)

theorem Step.sound {a b : Word} (h : Step a b) (r s : Nat → Behavior)
    (ha : ∀ i, Algebra.Admissible (r i) (s i)) (x : Behavior) :
    a.denote r s x ≤ b.denote r s x := by
  induction h with
  | cancel i w => exact (Algebra.admissible_iff _ _).mp (ha i) _
  | mismatch => exact _root_.le_top
  | retract_top => exact _root_.le_top
  | sect_top => exact _root_.le_top
  | under_retract i h ih => exact app_mono le_rfl ih
  | under_sect i h ih => exact app_mono le_rfl ih

def Word.length : Word → Nat
  | .input | .top => 0
  | .retract _ w | .sect _ w => w.length + 1

theorem Step.length_lt {a b : Word} (h : Step a b) : b.length < a.length := by
  induction h <;> simp only [Word.length] at * <;> omega

/-- There are no infinite reduction chains. -/
theorem terminating : WellFounded (fun b a => Step a b) :=
  (measure Word.length).wf.mono (fun _ _ h => h.length_lt)

def prependRetraction (i : Nat) : Word → Word
  | .top => .top
  | .sect j w => if i = j then w else .top
  | w => .retract i w

def prependSection (i : Nat) : Word → Word
  | .top => .top
  | w => .sect i w

def normalize : Word → Word
  | .input => .input
  | .top => .top
  | .retract i w => prependRetraction i (normalize w)
  | .sect i w => prependSection i (normalize w)

theorem normalize_cancel (i : Nat) (w : Word) :
    normalize (.retract i (.sect i w)) = normalize w := by
  cases h : normalize w <;> simp [normalize, h, prependSection, prependRetraction]

theorem normalize_mismatch (i j : Nat) (w : Word) (h : i ≠ j) :
    normalize (.retract i (.sect j w)) = .top := by
  cases hw : normalize w <;> simp [normalize, hw, prependSection, prependRetraction, h]

theorem Step.normalize_eq {a b : Word} (h : Step a b) : normalize a = normalize b := by
  induction h with
  | cancel i w => exact normalize_cancel i w
  | mismatch i j w h => exact normalize_mismatch i j w h
  | retract_top i => rfl
  | sect_top i => rfl
  | under_retract i h ih => exact congrArg (prependRetraction i) ih
  | under_sect i h ih => exact congrArg (prependSection i) ih

theorem Steps.normalize_eq {a b : Word} (h : Steps a b) : normalize a = normalize b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.normalize_eq

theorem Steps.under_retract (i : Nat) {a b : Word} (h : Steps a b) :
    Steps (.retract i a) (.retract i b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (.under_retract i h)

theorem Steps.under_sect (i : Nat) {a b : Word} (h : Steps a b) :
    Steps (.sect i a) (.sect i b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (.under_sect i h)

theorem normalize_reachable (w : Word) : Steps w (normalize w) := by
  induction w with
  | input => exact .refl
  | top => exact .refl
  | retract i w ih =>
    have h := ih.under_retract i
    change Steps (.retract i w) (prependRetraction i (normalize w))
    cases hw : normalize w with
    | input => simpa only [hw, prependRetraction] using h
    | top => exact (hw ▸ h).tail (.retract_top i)
    | retract j v => simpa only [hw, prependRetraction] using h
    | sect j v =>
      by_cases hij : i = j
      · subst j
        simpa only [hw, prependRetraction, ite_true] using (hw ▸ h).tail (.cancel i v)
      · simpa [hw, prependRetraction, hij] using (hw ▸ h).tail (.mismatch i j v hij)
  | sect i w ih =>
    have h := ih.under_sect i
    change Steps (.sect i w) (prependSection i (normalize w))
    cases hw : normalize w with
    | input => simpa only [hw, prependSection] using h
    | top => exact (hw ▸ h).tail (.sect_top i)
    | retract j v => simpa only [hw, prependSection] using h
    | sect j v => simpa only [hw, prependSection] using h

theorem confluent {a b c : Word} (hb : Steps a b) (hc : Steps a c) :
    ∃ d, Steps b d ∧ Steps c d := by
  refine ⟨normalize a, ?_, ?_⟩
  · rw [hb.normalize_eq]
    exact normalize_reachable b
  · rw [hc.normalize_eq]
    exact normalize_reachable c

/-- Normal forms are TOP or sections followed by retractions of the input. -/
inductive Retractions : Word → Prop
  | input : Retractions .input
  | retract (i) {w} : Retractions w → Retractions (.retract i w)

inductive Normal : Word → Prop
  | top : Normal .top
  | retractions {w} : Retractions w → Normal w
  | sect (i) {w} : Normal w → w ≠ .top → Normal (.sect i w)

theorem prependRetraction_normal (i : Nat) {w : Word} (h : Normal w) :
    Normal (prependRetraction i w) := by
  cases h with
  | top => exact .top
  | retractions h =>
    cases h with
    | input => exact .retractions (.retract i .input)
    | retract j h => exact .retractions (.retract i (.retract j h))
  | sect j h hn =>
    simp only [prependRetraction]
    split
    · exact h
    · exact .top

theorem prependSection_normal (i : Nat) {w : Word} (h : Normal w) :
    Normal (prependSection i w) := by
  cases w with
  | top => exact .top
  | input => exact .sect i h (by intro h; cases h)
  | retract j v => exact .sect i h (by intro h; cases h)
  | sect j v => exact .sect i h (by intro h; cases h)

theorem normalize_normal (w : Word) : Normal (normalize w) := by
  induction w with
  | input => exact .retractions .input
  | top => exact .top
  | retract i w ih => exact prependRetraction_normal i ih
  | sect i w ih => exact prependSection_normal i ih

theorem Retractions.irreducible {w : Word} (h : Retractions w) : ∀ v, ¬ Step w v := by
  induction h with
  | input => intro v hs; cases hs
  | retract i h ih =>
    intro v hs
    cases hs with
    | cancel => cases h
    | mismatch => cases h
    | retract_top => cases h
    | under_retract _ hs => exact ih _ hs

theorem Normal.irreducible {w : Word} (h : Normal w) : ∀ v, ¬ Step w v := by
  induction h with
  | top => intro v hs; cases hs
  | retractions h => exact h.irreducible
  | sect i h hn ih =>
    intro v hs
    cases hs with
    | sect_top => exact hn rfl
    | under_sect _ hs => exact ih _ hs

theorem normal_iff_irreducible (w : Word) : Normal w ↔ ∀ v, ¬ Step w v := by
  refine ⟨Normal.irreducible, ?_⟩
  intro h
  have he : normalize w = w := (Relation.reflTransGen_iff_eq h).mp (normalize_reachable w)
  rw [← he]
  exact normalize_normal w

end Hstar.AIndexedRewriting
