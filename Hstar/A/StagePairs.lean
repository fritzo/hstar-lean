module

public import Hstar.A.ObservationCut
public import Hstar.Polynomial.FiniteWitness

/-! # Exact pairs in a finite unfolding and arbitrarily delayed observations -/

@[expose] public section

namespace Hstar.AStopping

open Observation (Behavior Completion)
open Observation.Behavior ASimpleIdentity

local notation "TOP" => (Top.top : Behavior)

/-- Each outer widening consumes one unit of remaining depth. -/
def decoder (depth : Nat) : Nat → Behavior
  | 0 => ASimple.ii
  | w + 1 => app (app (Algebra.denote ASimple.retractStepTerm) (stage (depth - 1)))
      (decoder (depth - 1) w)

theorem decoder_admissible (d w : Nat) : Algebra.Admissible (decoder d w) (idSec w) := by
  induction w generalizing d with
  | zero => exact base_admissible
  | succ w ih =>
    exact ASimple.widen_admissible
      (((Completion.embed_le_iff _ _).mpr (stage_le (d - 1))).trans_eq Completion.aConstructor_eq_A)
      (ih (d - 1))

theorem decoder_exact (d w : Nat) (x : Behavior) :
    app (decoder d w) (app (idSec w) x) = x := by
  induction w generalizing d x with
  | zero => simp only [decoder, idSec, ASimple.ii, Behavior.identity_apply]
  | succ w ih =>
    refine le_antisymm ((Algebra.admissible_iff _ _).mp (decoder_admissible d (w + 1)) x) ?_
    rw [decoder, ASimple.retractStep_apply]
    apply le_sup_of_le_left
    rw [idSec, ASimple.sectionStep_apply, ih, ASimple.pair_kk]

theorem decoder_top (d w : Nat) : app (decoder d w) TOP = TOP := by
  apply _root_.le_top.antisymm
  exact (decoder_exact d w TOP).ge.trans (app_mono le_rfl _root_.le_top)

/-- Stage d has precisely the observations of the d indicated pairs. -/
theorem stage_head (d : Nat) (xs : List Behavior) (z : Behavior) :
    applyList (stage d) xs ≤ z ↔ ∀ w < d,
      applyList (Algebra.pair (decoder d w) (idSec w)) xs ≤ z := by
  induction d generalizing xs with
  | zero =>
    change applyList ⊥ xs ≤ z ↔ _
    rw [applyList_bot]
    simp
  | succ d ih =>
    change applyList (app operator (stage d)) xs ≤ z ↔ _
    rw [operator_apply, applyList_sup, sup_le_iff]
    let u := app (Algebra.denote ASimple.widenTerm) (stage d)
    have h := ih (u :: xs)
    simp only [applyList, Behavior.pair_apply, u, ASimple.widen_apply] at h
    rw [h]
    constructor
    · rintro ⟨h0, hs⟩ (_ | w) hw
      · exact h0
      · exact hs w (by omega)
    · intro he
      exact ⟨he 0 (by omega), fun w hw => he (w + 1) (by omega)⟩

theorem stage_callback (d : Nat) (f z : Behavior) :
    app (stage d) f ≤ z ↔ ∀ w < d, app (app f (decoder d w)) (idSec w) ≤ z := by
  simpa only [applyList, Behavior.pair_apply] using stage_head d [f] z

/-- A head use of both fields. The arguments are arbitrary and the stack
is nonempty. At matching width the decoder sees a pair applied to TOP. -/
theorem stack_hit (d : Nat) (x y : Behavior) (xs : List Behavior) :
    app (decoder d (xs.length + 1)) (applyList (app (idSec (xs.length + 1)) x) (xs ++ [y])) =
      TOP := by
  rw [idSec_stack _ _ _ (by simp), ASimple.nest_concat, decoder, ASimple.retractStep_apply,
    Behavior.pair_apply, top_apply, top_apply, decoder_top, top_apply, top_sup_eq]

/-- Every sufficiently wide decoder works, even if its data depend on
both fields. Consume the first field and append TOP to the pending stack. -/
theorem stack_wide (d w : Nat) (x y : Behavior) (xs : List Behavior)
    (hw : xs.length < w) :
    app (decoder d w) (applyList (app (idSec w) x) (y :: xs)) = TOP := by
  induction w generalizing d x y xs with
  | zero => omega
  | succ w ih =>
    by_cases h : xs.length = w
    · have split : ∀ l : List Behavior, l.length = w + 1 →
          ∃ zs z, l = zs ++ [z] ∧ zs.length = w := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => simp at hl
        | append_singleton zs z _ => exact ⟨zs, z, rfl, by simpa using hl⟩
      obtain ⟨zs, z, he, hz⟩ := split (y :: xs) (by simp [h])
      rw [he, ← hz]
      exact stack_hit _ _ _ _
    rw [applyList, idSec, ASimple.sectionStep_apply, decoder, ASimple.retractStep_apply,
      ← applyList_snoc]
    have hh : app (decoder (d - 1) w)
        (applyList (app (idSec w) (Algebra.pair x y)) (xs ++ [TOP])) = TOP := by
      cases xs with
      | nil => exact ih _ _ _ [] (by simp at h; simp; omega)
      | cons a as => exact ih _ _ _ (as ++ [TOP]) (by simp at hw h ⊢; omega)
    rw [hh, top_apply, top_sup_eq]

theorem missed (w n : Nat) (hw : w < n) :
    applyList (app (idSec w) ⊥) (List.replicate n ⊥) = ⊥ := by
  cases w with
  | zero => rw [idSec, ASimple.ii, Behavior.identity_apply, applyList_bot]
  | succ w =>
    rw [idSec_apply_split (n := w) ⊥ (xs := List.replicate n ⊥) (by simpa using hw)]
    simp only [List.getElem_replicate, bot_apply, applyList_bot]

/-- The output changes for the first time at depth n+1. -/
theorem delay (n d : Nat) (hn : 0 < n) :
    app (stage d) (widthProbe n) = if d ≤ n then ⊥ else TOP := by
  split
  · rename_i h
    apply le_bot_iff.mp
    rw [stage_callback]
    intro w hw
    rw [widthProbe_apply, missed w n (by omega), admissible_strict (decoder_admissible d w)]
  · rename_i h
    apply _root_.le_top.antisymm
    have he := (stage_callback d (widthProbe n) _).mp le_rfl n (by omega)
    rw [widthProbe_apply] at he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hh := stack_hit d ⊥ ⊥ (List.replicate k ⊥)
    rw [List.length_replicate, ← List.replicate_succ'] at hh
    exact hh.ge.trans he

theorem widthProbe_top (n : Nat) (hn : 0 < n) : app aConstructor (widthProbe n) = TOP := by
  have hit : app (stage (n + 1)) (widthProbe n) = TOP := by
    rw [delay _ _ hn, ite_eq_right (by omega)]
  exact _root_.le_top.antisymm (hit.ge.trans (app_mono (stage_le _) le_rfl))

/-- A single observation distinguishes the two reachable results. -/
def delayTable (n : Nat) (hn : 0 < n) : Table (evalAt (widthProbe n)) Unit where
  tests := {()}
  holds _ a := app a (widthProbe n) = ⊥
  order i j := by
    simp only [evalAt_apply, delay _ _ hn, Finset.mem_singleton]
    split <;> split <;> simp

def delayEvidence (n : Nat) (hn : 0 < n) (a : Unit) :
    Evidence ((delayTable n hn).holds a) :=
  .drop (n + 1) (by
    change app (stage (n + 1)) (widthProbe n) ≠ ⊥
    rw [delay _ _ hn, ite_eq_right (by omega)]
    exact _root_.top_ne_bot)

theorem delay_minimal (n : Nat) (hn : 0 < n) (d : Nat) :
    Exact (evalAt (widthProbe n)) d ↔ n < d := by
  have first : ∀ a ∈ (delayTable n hn).tests, ∀ j < (delayEvidence n hn a).depth,
      (delayTable n hn).holds a (stage j) := by
    intro a _ j hj
    change j < n + 1 at hj
    change app (stage j) (widthProbe n) = ⊥
    rw [delay _ _ hn, ite_eq_left (by omega)]
  rw [← (delayTable n hn).cutoff_le_iff (delayEvidence n hn) first]
  simp only [Table.cutoff, delayTable, Finset.sup_singleton]
  exact Iff.rfl

end Hstar.AStopping
