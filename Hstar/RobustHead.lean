module

public import Hstar.HeadExposure
import Hstar.BohmStrictness
import Mathlib.Data.Fin.Basic

/-!
# One head position suffices for convergence

Every nonbottom concrete behavior has a position such that any argument
list either stopping before that position or supplying TOP there converges.
The position is shared across every subsequent use of the behavior.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- Argument positions are numbered from zero. -/
def HeadPosition (f : Behavior) (position : Nat) : Prop :=
  ∀ xs : List Behavior, xs.length ≤ position ∨ xs[position]? = some ⊤ →
    applyList f xs ≠ ⊥

private theorem ne_bot_of_applyList_top {f : Behavior} (xs : List Behavior)
    (h : (⊤ : Behavior) ≤ applyList f xs) : f ≠ ⊥ := by
  intro hf
  rw [hf, applyList_bot] at h
  exact top_ne_bot (h.antisymm _root_.bot_le)

theorem all_head_envs_top (n : Nat) (f : Behavior)
    (h : ∀ env : Fin n → Behavior, (⊤ : Behavior) ≤ applyList f (List.ofFn env))
    (xs : List Behavior) : applyList f xs ≠ ⊥ := by
  induction n generalizing f xs with
  | zero =>
    have hf : f = ⊤ := (h Fin.elim0).antisymm' _root_.le_top
    rw [hf, applyList_top]
    exact top_ne_bot
  | succ n ih =>
    cases xs with
    | nil => exact ne_bot_of_applyList_top _ (h (fun _ => ⊤))
    | cons x xs =>
      apply ih (app f x) _ xs
      intro env
      simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, applyList] using
        h (Fin.cases x env)

theorem head_bound_position (n : Nat) (f : Behavior) (i : Fin n) (width : Nat)
    (h : ∀ env : Fin n → Behavior,
      applyList (env i) (List.replicate width ⊥) ≤ applyList f (List.ofFn env)) :
    HeadPosition f i.val := by
  intro xs hs
  induction n generalizing f xs with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases xs with
    | nil =>
      have hh := h (fun _ => ⊤)
      rw [applyList_top] at hh
      exact ne_bot_of_applyList_top _ hh
    | cons x xs =>
      revert h hs
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h hs
        have hx : x = ⊤ := by
          rcases hs with hs | hs
          · simp only [List.length_cons, Fin.val_zero] at hs
            omega
          · simpa using hs
        apply all_head_envs_top n (app f x) _ xs
        intro env
        have hh := h (Fin.cases x env)
        simpa only [Fin.cases_zero, hx, applyList_top, List.ofFn_succ,
          Fin.cases_succ, applyList] using hh
      · intro h hs
        refine ih (app f x) j ?_ xs ?_
        · intro env
          simpa only [Fin.cases_succ, List.ofFn_succ, Fin.cases_zero, applyList] using
            h (Fin.cases x env)
        · rcases hs with hs | hs
          · left
            simpa only [List.length_cons, Fin.val_succ, Nat.add_le_add_iff_right] using hs
          · exact Or.inr (by simpa using hs)

theorem exists_headPosition {f : Behavior} (hf : f ≠ ⊥) :
    ∃ position, HeadPosition f position := by
  induction f using Quotient.inductionOn with | h t
  change ofCode t ≠ ⊥ at hf
  have ht : Converges t := by
    by_contra hn
    exact hf (sound ((equiv_bot_iff t).mpr hn))
  obtain ⟨n, htop | ⟨i, width, hi⟩⟩ := converges_head_bound ht
  · exact ⟨0, fun xs _ => all_head_envs_top (n + 1) (ofCode t) htop xs⟩
  · exact ⟨i.val, head_bound_position (n + 1) (ofCode t) i width hi⟩

end Hstar.Observation.Behavior
