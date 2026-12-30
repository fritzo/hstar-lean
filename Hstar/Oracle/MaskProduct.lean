module

public import Hstar.Oracle.MaskStream
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback

/-! # An order embedding of countably many deflations into one
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace MaskStream
open DataTerms

def place (n : ℕ) (p : Completion) := (app (value putR))^[n] (app (value putL) p)
def view (n : ℕ) (p : Completion) := app (value readL) ((app (value readR))^[n] p)
def pack (x : ℕ → Completion) := ⨆ n, place n (x n)

variable {p q : Completion} {s t : ℕ → Completion}

theorem place_succ (n : ℕ) (p : Completion) :
    place (n + 1) p = app (value putR) (place n p) :=
  Function.iterate_succ_apply' ..

theorem view_succ (n : ℕ) (p : Completion) :
    view (n + 1) p = view n (app (value readR) p) := rfl

theorem view_le (d : p ≤ I) (n : ℕ) : view n p ≤ I := by
  induction n generalizing p with
  | zero => exact head_le d
  | succ n ih => exact ih (tail_le d)

theorem place_le (d : p ≤ I) (n : ℕ) : place n p ≤ I := by
  induction n with
  | zero => exact left_le d
  | succ n ih => rw [place_succ]; exact right_le ih

theorem pack_le (d : ∀ n, s n ≤ I) : pack s ≤ I := iSup_le fun n => place_le (d n) n

theorem view_mono (u : p ≤ q) (n : ℕ) : view n p ≤ view n q := by
  induction n generalizing p q with
  | zero => exact app_mono le_rfl u
  | succ n ih => exact ih (app_mono le_rfl u)

theorem place_mono (u : p ≤ q) (n : ℕ) : place n p ≤ place n q := by
  induction n with
  | zero => exact app_mono le_rfl u
  | succ n ih => rw [place_succ,place_succ]; exact app_mono le_rfl ih

theorem pack_mono (u : ∀ n, s n ≤ t n) : pack s ≤ pack t :=
  iSup_mono fun n => place_mono (u n) n

theorem view_sup {ι : Type} (f : ι → Completion) (n : ℕ) :
    view n (⨆ i, f i) = ⨆ i, view n (f i) := by
  induction n generalizing f with
  | zero =>
    apply ext_app
    intro x
    simp only [view,Function.iterate_zero_apply,readL_at,iSup_app_left]
  | succ n ih =>
    have e : app (value readR) (⨆ i, f i) = ⨆ i, app (value readR) (f i) := by
      apply ext_app
      intro x
      simp only [readR_at,iSup_app_left]
    simp only [view_succ,e,ih]

theorem view_bot (n : ℕ) : view n BOT = BOT := by
  induction n with
  | zero =>
    apply ext_app
    intro x
    simp only [view,Function.iterate_zero_apply,readL_at,bot_apply]
  | succ n ih =>
    have e : app (value readR) BOT = BOT := by
      apply ext_app
      intro x
      simp only [readR_at,bot_apply]
    rw [view_succ,e,ih]

theorem view_place (d : p ≤ I) (n m : ℕ) :
    view n (place m p) = if n = m then p else BOT := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact left _
    | succ m =>
      rw [place_succ,ite_eq_right (Nat.zero_ne_add_one m)]
      exact left_other (place_le d m)
  | succ n ih =>
    cases m with
    | zero =>
      rw [view_succ,ite_eq_right (Nat.succ_ne_zero n)]
      change view n (app (value readR) (app (value putL) p)) = _
      rw [right_other d,view_bot]
    | succ m => simp only [view_succ,place_succ,right,ih,Nat.succ.injEq]

theorem view_pack (d : ∀ n, s n ≤ I) (n : ℕ) : view n (pack s) = s n := by
  rw [pack,view_sup]
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [view_place (d i)]
    split
    · next e => rw [e]
    exact embed_bot_le _
  refine le_iSup_of_le n ?_
  rw [view_place (d n),ite_eq_left rfl]

theorem pack_order (d : ∀ n, s n ≤ I) (e : ∀ n, t n ≤ I) :
    pack s ≤ pack t ↔ ∀ n, s n ≤ t n := by
  refine ⟨fun h n => ?_,pack_mono⟩
  have u := view_mono h n
  rwa [view_pack d,view_pack e] at u

end MaskStream

end Hstar.Observation.Completion
