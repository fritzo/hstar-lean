module

public import Hstar.ConjunctionSplitting
public import Hstar.Head.Readback
public import Mathlib.Order.Bounds.Defs
import Hstar.Div
import Hstar.GenericHeadTests
import Hstar.JointStrictness
import Hstar.Pair.JoinObstruction
import Hstar.StrictPairCompleteness
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Insert

/-! # Finite greatest killable bounds and the limit of identity extraction

A class is uniformly killable exactly when it has one common concrete upper
bound other than TOP. The largest class at each fixed bound is a principal
ideal. Killability does not imply extraction of identity by a fixed list of
application arguments.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- A finite expression joining the divergence tests of its arguments. -/
def killableUpperBody {n : Nat} (xs : List (Fin n)) : Expr (Fin n) :=
  xs.foldr (fun i acc => .app (.app (.const .j) (.app (.const .div) (.var i))) acc)
    (.const .bottom)

/-- The largest behavior killed by n divergence arguments. The variables are
abstracted in reverse list order; the tests are symmetric. -/
def killableUpper (n : Nat) : Term := (killableUpperBody (List.finRange n)).abstractAll

end Term

namespace Observation.Behavior

def killableUpper (n : Nat) : Behavior := Algebra.denote (.killableUpper n)

private theorem eval_killableUpperBody {n : Nat} (xs : List (Fin n)) (env : Fin n → Behavior) :
    Algebra.eval env (Term.killableUpperBody xs) =
      xs.foldr (fun i acc => app div (env i) ⊔ acc) ⊥ := by
  induction xs with
  | nil => exact denote_bottom
  | cons i xs ih =>
    change app (app (Algebra.denote .j) (app div (env i)))
      (Algebra.eval env (Term.killableUpperBody xs)) = _
    rw [j_apply, ih]
    rfl

theorem killableUpper_apply (n : Nat) (env : Fin n → Behavior) :
    applyList (killableUpper n) (List.ofFn env).reverse =
      (List.finRange n).foldr (fun i acc => app div (env i) ⊔ acc) ⊥ := by
  unfold killableUpper Term.killableUpper
  rw [Expr.abstractAll_apply, eval_killableUpperBody]

private theorem fold_tests_bot {n : Nat} (xs : List (Fin n)) :
    xs.foldr (fun _ acc => app div (⊥ : Behavior) ⊔ acc) ⊥ = ⊥ := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa only [List.foldr_cons, div_bot, bot_sup_eq] using ih

theorem killableUpper_killed (n : Nat) :
    applyList (killableUpper n) (List.replicate n ⊥) = ⊥ := by
  have h := killableUpper_apply n (fun _ => ⊥)
  simpa only [List.ofFn_const, List.reverse_replicate, fold_tests_bot] using h

private theorem test_le_fold {n : Nat} (xs : List (Fin n)) (env : Fin n → Behavior)
    (i : Fin n) (hi : i ∈ xs) :
    app div (env i) ≤ xs.foldr (fun j acc => app div (env j) ⊔ acc) ⊥ := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_sup_left
    · exact (ih hi).trans le_sup_right

theorem killed_iff_le_killableUpper (n : Nat) (s : Behavior) :
    applyList s (List.replicate n ⊥) = ⊥ ↔ s ≤ killableUpper n := by
  constructor
  · intro hs
    apply le_of_applyList_fin n
    intro env
    rw [killableUpper_apply]
    by_cases he : ∀ i, env i = ⊥
    · have heq : env = fun _ => ⊥ := funext he
      simp only [heq, List.ofFn_const, List.reverse_replicate, hs]
      exact _root_.bot_le
    · push Not at he
      obtain ⟨i, hi⟩ := he
      have hl := test_le_fold (List.finRange n) env i (List.mem_finRange i)
      rw [div_eq_top_of_ne_bot hi] at hl
      exact _root_.le_top.trans hl
  · intro hs
    exact ((applyList_mono hs _).trans_eq (killableUpper_killed n)).antisymm _root_.bot_le

theorem killableUpper_ne_top (n : Nat) : killableUpper n ≠ ⊤ := by
  intro he
  have hk := killableUpper_killed n
  rw [he, applyList_top] at hk
  exact top_ne_bot hk

/-- The nontop hypothesis is equivalent to one finite killing bound. -/
theorem ne_top_iff_killed (f : Behavior) :
    f ≠ ⊤ ↔ ∃ n, applyList f (List.replicate n ⊥) = ⊥ := by
  constructor
  · intro hf
    by_contra hn
    push Not at hn
    apply hf
    induction f using Quotient.inductionOn with | h f
    apply Behavior.sound
    apply (equiv_top_iff_probes f).mpr
    intro args
    apply (converges_applyArgs f args).mp
    apply (converges_iff_ne_bot _).mpr
    rw [ofCode_applyArgs]
    intro hb
    have hl := applyList_bot_le (ofCode f) (args.map ofCode)
    rw [List.length_map, hb] at hl
    exact hn args.length (hl.antisymm _root_.bot_le)
  · rintro ⟨n, hn⟩ hf
    rw [hf, applyList_top] at hn
    exact top_ne_bot hn

local notation "BOT" => (Bot.bot : Behavior)
local notation "TOP" => (Top.top : Behavior)

private def strictTopProbe (f : Code) : Nat → HeadExpr (Fin 2)
  | 0 => .app (.const f) (.var 0)
  | n + 1 => .app (strictTopProbe f n) (.var 1)

private theorem strictTopProbe_eval (f : Code) (n : Nat) (env : Fin 2 → Behavior) :
    (strictTopProbe f n).eval env =
      applyList (app (ofCode f) (env 0)) (List.replicate n (env 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [strictTopProbe, HeadExpr.eval, ih, ← applyList_snoc, List.replicate_succ']
    rfl

/-- A strict non-BOT behavior sends TOP to TOP. -/
theorem app_top_eq_top_of_strict_of_ne_bot (f : Behavior)
    (hs : app f BOT = BOT) (hf : f ≠ BOT) : app f TOP = TOP := by
  by_contra ht
  obtain ⟨n, hn⟩ := (ne_top_iff_killed _).mp ht
  induction f using Quotient.inductionOn with
  | h f =>
    change app (ofCode f) BOT = BOT at hs
    have hzero : (strictTopProbe f n).eval (HeadExpr.killedEnv 0) = BOT := by
      rw [strictTopProbe_eval]
      change applyList (app (ofCode f) BOT) (List.replicate n TOP) = BOT
      rw [hs, applyList_bot]
    have hone : (strictTopProbe f n).eval (HeadExpr.killedEnv 1) = BOT := by
      rw [strictTopProbe_eval]
      change applyList (app (ofCode f) TOP) (List.replicate n BOT) = BOT
      exact hn
    have hk (i : Fin 2) : (strictTopProbe f n).eval (HeadExpr.killedEnv i) = BOT := by
      refine Fin.cases hzero ?_ i
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hone
    have hb := (strictTopProbe f n).bot_of_all_killed (by decide) hk (fun _ => TOP)
    rw [strictTopProbe_eval] at hb
    exact hf ((applyList_top_eq_bot_iff 1 _).mp ((applyList_top_eq_bot_iff n _).mp hb))

/-- Uniform killability means one common upper bound strictly below TOP. -/
theorem uniformlyKillable_iff_exists_upper (X : Set Behavior) :
    UniformlyKillable X ↔ ∃ u : Behavior, u ≠ ⊤ ∧ ∀ s ∈ X, s ≤ u := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨killableUpper n, killableUpper_ne_top n,
      fun s hs => (killed_iff_le_killableUpper n s).mp (hn s hs)⟩
  · rintro ⟨u, hu, hbound⟩
    obtain ⟨n, hn⟩ := (ne_top_iff_killed u).mp hu
    exact ⟨n, fun s hs => ((applyList_mono (hbound s hs) _).trans_eq hn).antisymm _root_.bot_le⟩

/-- The fixed-bound class is downward closed. -/
theorem killed_of_le {n : Nat} {s t : Behavior} (hst : s ≤ t)
    (ht : applyList t (List.replicate n ⊥) = ⊥) :
    applyList s (List.replicate n ⊥) = ⊥ :=
  ((applyList_mono hst _).trans_eq ht).antisymm _root_.bot_le

/-- The fixed-bound class is closed under binary joins. -/
theorem killed_sup_iff (n : Nat) (s t : Behavior) :
    applyList (s ⊔ t) (List.replicate n ⊥) = ⊥ ↔
      applyList s (List.replicate n ⊥) = ⊥ ∧
      applyList t (List.replicate n ⊥) = ⊥ := by
  simp only [killed_iff_le_killableUpper, sup_le_iff]

/-- The same bound holds for every supremum that exists in the concrete order. -/
theorem killed_of_isLUB (n : Nat) (X : Set Behavior) (u : Behavior) (hu : IsLUB X u)
    (hkill : ∀ s ∈ X, applyList s (List.replicate n ⊥) = ⊥) :
    applyList u (List.replicate n ⊥) = ⊥ := by
  apply (killed_iff_le_killableUpper n u).mpr
  exact hu.2 (fun s hs => (killed_iff_le_killableUpper n s).mp (hkill s hs))

private theorem identity_ne_top : (Algebra.denote (.identity : Term) : Behavior) ≠ ⊤ := by
  intro h
  have hh := congrArg (fun f : Behavior => app f ⊥) h
  rw [Behavior.identity_apply, top_apply] at hh
  exact _root_.bot_ne_top hh

private theorem div_ne_identity : div ≠ (Algebra.denote (.identity : Term) : Behavior) := by
  intro h
  have hh := div_eq_top_of_ne_bot identity_ne_bot
  rw [h, Behavior.identity_apply] at hh
  exact identity_ne_top hh

-- No fixed sequence of arguments extracts identity even from DIV alone.
theorem div_spine_ne_identity (xs : List Behavior) :
    applyList div xs ≠ (Algebra.denote (.identity : Term) : Behavior) := by
  cases xs with
  | nil => exact div_ne_identity
  | cons x xs =>
    change applyList (app div x) xs ≠ _
    rcases div_range x with h | h
    · rw [h, applyList_bot]
      exact Ne.symm identity_ne_bot
    · rw [h, applyList_top]
      exact Ne.symm identity_ne_top

/-- The two-element class containing divergence and DIV is uniformly killable. -/
theorem uniformlyKillable_bot_div : UniformlyKillable ({⊥, div} : Set Behavior) := by
  refine ⟨1, ?_⟩
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · rw [applyList_bot]
  · rw [List.replicate_succ, applyList, div_bot]
    rfl

/-- Uniform killability does not imply a fixed argument list extracting identity. -/
theorem killable_not_identity_extractable :
    ∃ X : Set Behavior, UniformlyKillable X ∧
      ¬ ∃ xs : List Behavior, ∀ s ∈ X, s ≠ ⊥ →
        applyList s xs = Algebra.denote (.identity : Term) := by
  refine ⟨{⊥, div}, uniformlyKillable_bot_div, ?_⟩
  rintro ⟨xs, hx⟩
  have hd : div ≠ ⊥ := by
    intro he
    have hh := div_eq_top_of_ne_bot identity_ne_bot
    rw [he, bot_apply] at hh
    exact _root_.bot_ne_top hh
  exact div_spine_ne_identity xs (hx div (by simp) hd)

end Observation.Behavior
end Hstar
