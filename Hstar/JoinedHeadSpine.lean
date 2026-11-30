module

public import Hstar.Bohm.NaryEta
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.Head.SpineInversion

/-!
# Inversion below two joined variable heads

Identify both heads, apply ordinary spine inversion, then inflate their
common value to the join of the original values. Monotonicity recovers
argument bounds before identification, without a general lattice meet.
-/

@[expose] public section

namespace Hstar.Observation

theorem HeadExpr.eval_mono_env {α : Type} (t : HeadExpr α) {env target : α → Behavior}
    (h : ∀ i, env i ≤ target i) : t.eval env ≤ t.eval target := by
  induction t with
  | var v => exact h v
  | const => exact le_rfl
  | app f x hf hx => exact Behavior.app_mono hf hx

namespace Behavior

def joinedPending (n : Nat) : List (Fin (n + 2)) := (etaPending n).map Fin.castSucc

def collapseHeads (n : Nat) : Fin (n + 2) → Fin (n + 1) :=
  Fin.snoc id (Fin.last n)

def mergedHeadEnv (n : Nat) (env : Fin (n + 2) → Behavior) : Fin (n + 1) → Behavior :=
  Fin.snoc (fun i : Fin n => env i.castSucc.castSucc)
    (env (Fin.last n).castSucc ⊔ env (Fin.last (n + 1)))

theorem joinedPending_collapse (n : Nat) :
    (joinedPending n).map (collapseHeads n) = etaPending n := by
  simp only [joinedPending, List.map_map, Function.comp_def, collapseHeads, Fin.snoc_castSucc,
    id_eq, List.map_id']

theorem mergedHeadEnv_pending (n : Nat) (env : Fin (n + 2) → Behavior) :
    (etaPending n).map (mergedHeadEnv n env) = (joinedPending n).map env := by
  simp only [joinedPending, etaPending, List.map_reverse, List.map_ofFn,
    Function.comp_def, mergedHeadEnv, Fin.snoc_castSucc]

theorem le_mergedHeadEnv (n : Nat) (env : Fin (n + 2) → Behavior) (i : Fin (n + 2)) :
    env i ≤ mergedHeadEnv n env (collapseHeads n i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [collapseHeads, Fin.snoc_last, mergedHeadEnv]
    exact le_sup_right
  · simp only [collapseHeads, Fin.snoc_castSucc, id_eq]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [mergedHeadEnv, Fin.snoc_last]
      exact le_sup_left
    · simp only [mergedHeadEnv, Fin.snoc_castSucc]
      exact le_rfl

private theorem rel_le_trans {α : Type} [Preorder α] {xs ys zs : List α}
    (hxy : List.Forall₂ (· ≤ ·) xs ys) (hyz : List.Forall₂ (· ≤ ·) ys zs) :
    List.Forall₂ (· ≤ ·) xs zs := by
  induction hxy generalizing zs with
  | nil => cases hyz; exact .nil
  | cons h ht ih =>
    cases hyz with
    | cons h' ht' => exact .cons (h.trans h') (ih ht')

private theorem args_renamed_bound (n : Nat) (args : List (HeadExpr (Fin (n + 2))))
    (env : Fin (n + 2) → Behavior) :
    List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env))
      ((args.map (HeadExpr.rename (collapseHeads n))).map (HeadExpr.eval (mergedHeadEnv n env))) := by
  induction args with
  | nil => exact .nil
  | cons a args ih =>
    apply List.Forall₂.cons ?_ ih
    rw [HeadExpr.eval_rename]
    exact a.eval_mono_env (le_mergedHeadEnv n env)

/-- A variable head below this join has one of the two heads and the same
uniform argument bounds as that chosen head. -/
theorem joined_head_spine_inversion (n : Nat) (v : Fin (n + 2))
    (args : List (HeadExpr (Fin (n + 2))))
    (h : ∀ env : Fin (n + 2) → Behavior,
      applyList (env v) (args.map (HeadExpr.eval env)) ≤
        applyList (env (Fin.last n).castSucc) ((joinedPending n).map env) ⊔
        applyList (env (Fin.last (n + 1))) ((joinedPending n).map env)) :
    (v = (Fin.last n).castSucc ∨ v = Fin.last (n + 1)) ∧
      ∀ env : Fin (n + 2) → Behavior,
        List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) ((joinedPending n).map env) := by
  have hc := head_spine_inversion n (collapseHeads n v) (args.map (HeadExpr.rename (collapseHeads n)))
    (fun env => by
      have hh := h (fun i => env (collapseHeads n i))
      have hp : (joinedPending n).map (fun i => env (collapseHeads n i)) = (etaPending n).map env := by
        change (joinedPending n).map (env ∘ collapseHeads n) = _
        rw [← List.map_map, joinedPending_collapse]
      have hl : collapseHeads n (Fin.last n).castSucc = Fin.last n := by
        simp only [collapseHeads, Fin.snoc_castSucc, id_eq]
      have hr : collapseHeads n (Fin.last (n + 1)) = Fin.last n := by
        simp only [collapseHeads, Fin.snoc_last]
      simpa only [List.map_map, Function.comp_def, HeadExpr.eval_rename, hl, hr, hp, sup_idem] using hh)
  have hchoice : ∀ i : Fin (n + 2), collapseHeads n i = Fin.last n →
      i = (Fin.last n).castSucc ∨ i = Fin.last (n + 1) := by
    intro i
    refine Fin.lastCases (fun _ => Or.inr rfl) (fun j hj => ?_) i
    have he : j = Fin.last n := by simpa only [collapseHeads, Fin.snoc_castSucc, id_eq] using hj
    exact Or.inl (congrArg Fin.castSucc he)
  refine ⟨hchoice v hc.1, ?_⟩
  intro env
  have hh := hc.2 (mergedHeadEnv n env)
  rw [mergedHeadEnv_pending] at hh
  exact rel_le_trans (args_renamed_bound n args env) hh

end Behavior
end Hstar.Observation
