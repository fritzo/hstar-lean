module

public import Hstar.HeadReadback
import Hstar.BohmStrictness
import Hstar.NormalReadback
import Mathlib.Data.List.Forall2
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

/-!
# Church tuple probes and argument-spine comparison

A wide tuple collects its inputs and then hands them to a selector.
Comparing two partial applications therefore compares both their
supplied arities and their fields.
-/

@[expose] public section

namespace Hstar.Observation

open Behavior

def tupleProbe (n : Nat) : Behavior :=
  Algebra.denote (((List.ofFn (fun j : Fin n => Expr.var j.succ)).reverse.foldl
    Expr.app (.var 0)).abstractAll)

theorem tupleProbe_apply {n : Nat} (fields : List Behavior) (hn : fields.length = n)
    (select : Behavior) :
    applyList (tupleProbe n) (fields ++ [select]) = applyList select fields := by
  obtain ⟨args, ha⟩ := ReadbackScope.exists_reverse_ofFn fields hn
  have he := Expr.abstractAll_apply
    ((List.ofFn (fun j : Fin n => Expr.var j.succ)).reverse.foldl Expr.app (.var 0))
    (Fin.cases select args)
  rw [List.ofFn_succ, List.reverse_cons] at he
  simp only [Fin.cases_zero, Fin.cases_succ, ha] at he
  rw [Expr.eval_foldl_app] at he
  simpa only [tupleProbe, Algebra.eval, Fin.cases_zero, Fin.cases_succ, List.map_reverse,
    List.map_ofFn, Function.comp_def, ha] using he

def selector {n : Nat} (i : Fin n) : Behavior :=
  Algebra.denote ((Expr.var i.rev : Expr (Fin n)).abstractAll)

theorem selector_apply {n : Nat} (i : Fin n) (fields : List Behavior)
    (hn : fields.length = n) :
    applyList (selector i) fields = fields[i.val]'(by omega) := by
  obtain ⟨args, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields hn
  rw [selector, Expr.abstractAll_apply, Algebra.eval, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]
  omega

local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

/-- Stopping before the selector leaves a nonbottom partial tuple. -/
theorem tupleProbe_ne_bot (width : Nat) (xs : List Behavior) (hx : xs.length ≤ width) :
    applyList (tupleProbe width) xs ≠ BOT := by
  let pad : List Behavior := List.replicate (width - xs.length) BOT
  have hn : (xs ++ pad).length = width := by simp [pad]; omega
  intro hb
  have h := tupleProbe_apply (xs ++ pad) hn TOP
  rw [List.append_assoc, applyList_append, hb, applyList_bot, applyList_top] at h
  exact _root_.bot_ne_top h

/-- Before the selector is supplied, a bottom selector still rejects. -/
theorem tupleProbe_ne_top (width : Nat) (xs : List Behavior) (hx : xs.length ≤ width) :
    applyList (tupleProbe width) xs ≠ TOP := by
  let pad : List Behavior := List.replicate (width - xs.length) BOT
  have hn : (xs ++ pad).length = width := by simp [pad]; omega
  intro ht
  have h := tupleProbe_apply (xs ++ pad) hn BOT
  rw [List.append_assoc, applyList_append, ht, applyList_top, applyList_bot] at h
  exact _root_.top_ne_bot h

private theorem tupleProbe_handler (width : Nat) (xs stack : List Behavior)
    (hx : xs.length ≤ width) (hk : width - xs.length < stack.length) :
    applyList (applyList (tupleProbe width) xs) stack =
      applyList (applyList stack[width - xs.length] (xs ++ stack.take (width - xs.length)))
        (stack.drop (width - xs.length + 1)) := by
  let k := width - xs.length
  have hn : (xs ++ stack.take k).length = width := by
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hk)]
    omega
  have hstack : stack = (stack.take k ++ [stack[k]]) ++ stack.drop (k + 1) := by
    rw [List.take_append_getElem hk, List.take_append_drop]
  conv_lhs => rw [hstack, ← applyList_append, ← List.append_assoc, applyList_append,
    ← List.append_assoc, tupleProbe_apply _ hn]

/-- The selector positions distinguish lengths. At equal lengths one
selector per field recovers the whole pointwise spine comparison. -/
theorem tupleProbe_spine_le {width : Nat} {xs ys : List Behavior}
    (hx : xs.length ≤ width) (hy : ys.length ≤ width)
    (h : applyList (tupleProbe width) xs ≤ applyList (tupleProbe width) ys) :
    List.Forall₂ (· ≤ ·) xs ys := by
  have hlen : xs.length = ys.length := by
    by_contra hne
    let stack : List Behavior := List.ofFn (fun i : Fin (width + 1) =>
      if i.val = width - xs.length then TOP else BOT)
    have hxl : width - xs.length < stack.length := by simp [stack]; omega
    have hyl : width - ys.length < stack.length := by simp [stack]; omega
    have hb := applyList_mono h stack
    rw [tupleProbe_handler width xs stack hx hxl, tupleProbe_handler width ys stack hy hyl] at hb
    have hsub : width - ys.length ≠ width - xs.length := by omega
    simp only [stack, List.getElem_ofFn, eq_self, hsub, ↓reduceIte, applyList_top, applyList_bot] at hb
    exact not_le_of_gt bot_lt_top hb
  refine List.forall₂_of_length_eq_of_get hlen (fun i hxi hyi => ?_)
  let pad : List Behavior := List.replicate (width - xs.length) BOT
  have hxl : (xs ++ pad).length = width := by simp [pad]; omega
  have hyl : (ys ++ pad).length = width := by simp [pad, ← hlen]; omega
  let choose := selector (⟨i, hxi.trans_le hx⟩ : Fin width)
  have hb := applyList_mono h (pad ++ [choose])
  rw [← applyList_append, ← List.append_assoc, tupleProbe_apply _ hxl,
    ← applyList_append, ← List.append_assoc, tupleProbe_apply _ hyl] at hb
  rw [selector_apply _ _ hxl, selector_apply _ _ hyl,
    List.getElem_append_left hxi, List.getElem_append_left hyi] at hb
  exact hb

/-- For a test with one variable, any successful TOP observation is
retained at a sufficiently wide tuple. The symbolic head exposure
determines how many arguments the tuple must accept. -/
theorem HeadExpr.eval_top_le_of_tupleProbe (t : HeadExpr Unit) (z : Behavior) (cutoff : Nat)
    (h : ∀ width, cutoff ≤ width → t.eval (fun _ => tupleProbe width) ≤ z) :
    t.eval (fun _ => TOP) ≤ z := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep z
  have he : t.eval (fun _ => TOP) = ofCode t.eraseTop := by
    clear h
    induction t with
    | var => rfl
    | const => rfl
    | app f x hf hx => exact congrArg₂ Behavior.app hf hx
  rw [he]
  apply (less_iff_probes _ _).mpr
  intro args
  rintro ⟨n, hn⟩
  let stack := args ++ List.replicate n Code.top
  let symbolic := stack.map (HeadExpr.const (α := Unit))
  have hs : Succeeds t.eraseTop (symbolic.map HeadExpr.eraseTop) := by
    simpa [symbolic, stack, List.map_map, Function.comp_def, HeadExpr.eraseTop] using hn
  obtain ⟨result, hr⟩ := HeadExposure.of_succeeds hs
  obtain ⟨width, hw, hresult⟩ :
      ∃ width, cutoff ≤ width ∧ result.eval (fun _ => tupleProbe width) ≠ BOT := by
    cases result with
    | top => exact ⟨cutoff, le_rfl, _root_.top_ne_bot⟩
    | var _ xs =>
      refine ⟨cutoff + xs.length, Nat.le_add_right .., ?_⟩
      apply tupleProbe_ne_bot
      rw [List.length_map]
      omega
  have hle : result.eval (fun _ => tupleProbe width) ≤ applyList (ofCode u) (stack.map ofCode) := by
    refine (hr.sound _).trans ?_
    rw [HeadExpr.evalStack, show symbolic.map (HeadExpr.eval (fun _ => tupleProbe width)) =
      stack.map ofCode by simp only [symbolic, List.map_map, Function.comp_def, HeadExpr.eval]]
    exact applyList_mono (h width hw) _
  have hc : Converges (u.applyArgs stack) := by
    apply (converges_iff_ne_bot _).mpr
    rw [ofCode_applyArgs]
    exact fun hb => hresult (le_bot_iff.mp (hle.trans_eq hb))
  obtain ⟨m, hm⟩ := (converges_applyArgs _ _).mp hc
  exact ⟨n + m, by simpa only [stack, List.append_assoc, List.replicate_append_replicate] using hm⟩

end Hstar.Observation
