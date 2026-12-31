module

public import Hstar.Oracle.ExtensionalCodes
import Hstar.ExactStrictness
import Hstar.Oracle.Transfer

/-! # No nonzero finite-height approximation to identity

A finite-height value only returns the extremes after a bounded number
of arbitrary arguments. Long constant functions tending to the greatest
element refute any nonzero such value below identity.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Behavior
namespace Height
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local infixl:80 " ⋅ " => app
variable {x y : Behavior} {n : ℕ}
open Hstar.Quoting (konst konst_succ_apply)
open Hstar.PlotkinFlat (kB kB_apply)

def Ends : ℕ → Behavior → Prop
  | 0, x => x = BOT ∨ x = TOP
  | n+1, x => ∀ y, Ends n (x ⋅ y)

theorem zero (n : ℕ) : Ends n BOT := by
  induction n with
  | zero => exact .inl rfl
  | succ n h => intro x; rw [bot_apply]; exact h

theorem full (n : ℕ) : Ends n TOP := by
  induction n with
  | zero => exact .inr rfl
  | succ n h => intro x; rw [top_apply]; exact h

theorem Ends.more (h : Ends n x) : Ends (n+1) x := by
  induction n generalizing x with
  | zero =>
    rcases h with rfl|rfl
    · exact zero _
    exact full _
  | succ n ih => exact fun y => ih (h y)

theorem Ends.up {m : ℕ} (h : Ends n x) (i : n ≤ m) : Ends m x := by
  induction i with
  | refl => exact h
  | step _ ih => exact ih.more

theorem Ends.join (h : Ends n x) (k : Ends n y) : Ends n (x ⊔ y) := by
  induction n generalizing x y with
  | zero =>
    rcases h with rfl|rfl
    · rw [sup_eq_right.mpr _root_.bot_le]; exact k
    rw [sup_eq_left.mpr _root_.le_top]; exact full _
  | succ n ih =>
    intro z
    rw [sup_app]
    exact ih (h z) (k z)

theorem Ends.arg (h : Ends n x) (y : Behavior) : Ends n (x ⋅ y) := h.more y

theorem Ends.args (h : Ends n x) (l : List Behavior) : Ends n (applyList x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons y ys ih => exact ih (h.arg y)

theorem Ends.bound (h : Ends n x) (p : y ≠ TOP) (k : x ≤ konst n y) : x = BOT := by
  induction n generalizing x with
  | zero =>
    rcases h with rfl|rfl
    · rfl
    exact (p (le_antisymm _root_.le_top k)).elim
  | succ n ih =>
    apply ext
    intro z
    rw [bot_apply]
    exact ih (h z) ((app_mono k le_rfl).trans_eq (konst_succ_apply ..))

theorem below_top (h : ∀ y, y ≠ TOP → x ⋅ y = BOT) : x = BOT := by
  obtain ⟨f,m,k,t⟩ := not_compact_top
  have i := Completion.embed_app_le_iSup m.directed_le x t.ge
  have l : x ⋅ TOP ≤ BOT := (Completion.embed_le_iff ..).mp
    (i.trans (iSup_le fun j => (congrArg Completion.embed (h _ (k j))).le))
  exact by_contra fun b => app_top_ne_bot b (le_bot_iff.mp l)

theorem deep (h : ∀ y, y ≠ TOP → x ⋅ konst n y = BOT) : x = BOT := by
  induction n generalizing x with
  | zero => exact below_top h
  | succ n ih =>
    have v : Algebra.comp x kB = BOT := by
      apply ih
      intro y p
      rw [comp_apply]
      exact h y p
    have b := congrArg (fun z => z ⋅ TOP) v
    rw [comp_apply,bot_apply,show kB ⋅ TOP = TOP by
      apply ext; intro z; rw [kB_apply,top_apply]] at b
    exact by_contra fun j => app_top_ne_bot j b

theorem Ends.trivial (h : Ends n x) (e : x ≤ I) : x = BOT := by
  apply deep (n := n)
  intro y p
  exact (h.arg _).bound p ((app_mono e le_rfl).trans_eq (identity_apply _))

end Height
end Hstar.Observation.Behavior
