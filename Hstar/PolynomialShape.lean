module

public import Hstar.BohmNaryEta
public import Hstar.HeadCheck
public import Hstar.RigidNormalForms
public import Mathlib.Logic.Function.Iterate
import Hstar.ArityJoin
import Hstar.ExactArityClashes
import Hstar.HeadReadback
import Hstar.HeadSpineInversion
import Mathlib.Data.List.OfFn

/-! Finite answer-spine inversion for Church-encoded polynomial data. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

namespace Polynomial

def constant (n : Nat) (x : Behavior) : Behavior := (app raise)^[n] x

def constantRigid {n : Nat} (k : Nat) (v : Fin n) : Rigid n :=
  Nat.rec (.head v []) (fun _ r => .kon r) k

theorem constantRigid_denote {n : Nat} (k : Nat) (v : Fin n) (env : Fin n → Behavior) :
    (constantRigid k v).denote env = constant k (env v) := by
  induction k with
  | zero => exact Rigid.denote_head v [] env
  | succ k ih =>
    apply ext
    intro x
    change app ((Bohm.kon (constantRigid k v).toBohm).denote env) x =
      app (constant (k + 1) (env v)) x
    rw [Bohm.denote_kon_apply]
    change (constantRigid k v).denote env = _
    rw [ih]
    simp only [constant, Function.iterate_succ_apply']
    exact (k_apply _ _).symm

theorem constant_top (n : Nat) : constant n ⊤ = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext
    intro x
    simp only [constant, Function.iterate_succ_apply'] at *
    change app (app (Algebra.denote .k) _) x = app ⊤ x
    rw [k_apply, ih, top_apply]

def eraseEnv {m : Nat} (arity : Fin m → Nat) (k : Nat) (z : Behavior)
    (args : Fin k → Behavior) : Fin (m + k) → Behavior :=
  ReadbackScope.extend (fun i => constant (arity i) z) args

def eraseRigids {m : Nat} (arity : Fin m → Nat) (k : Nat) : Fin (m + k) → Rigid (k + 1) :=
  ReadbackScope.extend (fun i => constantRigid (arity i) (Fin.last k))
    (fun j => .head j.castSucc [])

theorem eraseRigids_denote {m : Nat} (arity : Fin m → Nat) (k : Nat)
    (target : Fin (k + 1) → Behavior) :
    (fun i => (eraseRigids arity k i).denote target) =
      eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc) := by
  unfold eraseRigids eraseEnv
  rw [ReadbackScope.extend_map]
  congr 1
  · funext i
    exact constantRigid_denote _ _ _

theorem reverse_ofFn_extend {α : Type} {m k : Nat} (env : Fin m → α) (args : Fin k → α) :
    (List.ofFn (ReadbackScope.extend env args)).reverse =
      (List.ofFn env).reverse ++ (List.ofFn args).reverse := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.reverse_nil, List.append_nil]; rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.reverse_cons]
    change (List.ofFn (ReadbackScope.extend env (fun i => args i.succ))).reverse ++ [args 0] = _
    rw [ih, List.ofFn_succ, List.reverse_cons, List.append_assoc]

theorem denote_bindAll_split {m k : Nat} (b : Bohm (m + k))
    (env : Fin m → Behavior) (args : Fin k → Behavior) :
    applyList (applyList (b.bindAll.denote Fin.elim0) (List.ofFn env).reverse)
      (List.ofFn args).reverse = b.denote (ReadbackScope.extend env args) := by
  rw [← applyList_append, ← reverse_ofFn_extend, Bohm.denote_bindAll]

/-- Every finite tree whose erased answer is below I has this uniform bound. -/
def AnswerBound {m k : Nat} (arity : Fin m → Nat) (b : Bohm (m + k)) : Prop :=
  ∀ (z : Behavior) (args : Fin k → Behavior),
    b.denote (eraseEnv arity k z args) ≤ applyList z (List.ofFn args).reverse

theorem apply_constant_prefix (n : Nat) (x : Behavior) (before after : List Behavior)
    (h : before.length = n) :
    applyList (constant n x) (before ++ after) = applyList x after := by
  rw [applyList_append]
  exact congrArg (fun f => applyList f after) (raise_iterate_applyList n x before h)

/-- The number of head arguments equals payload arity plus answer arity,
even when every payload depends on all handlers and answer variables. -/
theorem head_argument_count {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : BohmArgs (m + k)) (h : AnswerBound arity (.head (ReadbackScope.old k i) bs)) :
    bs.elems.length = arity i + k := by
  let n := bs.elems.length
  have hc : ∀ x : Behavior, constant (arity i + k) x ≤ constant n x := by
    intro x
    have hb := h (constant (k + n) x) (fun _ => ⊤)
    rw [Bohm.denote_head_values, eraseEnv, ReadbackScope.extend_old] at hb
    change applyList (constant (arity i) (constant (k + n) x)) _ ≤ _ at hb
    have he : constant (arity i) (constant (k + n) x) = constant (arity i + k + n) x := by
      unfold constant
      rw [← Function.iterate_add_apply]
      rw [Nat.add_assoc]
    rw [he] at hb
    unfold constant at hb ⊢
    rw [raise_iterate_applyList_partial _ _ _ (by
      rw [BohmArgs.values_elems, List.length_map]
      dsimp [n]
      omega), BohmArgs.values_elems, List.length_map] at hb
    rw [List.ofFn_const, List.reverse_replicate,
      raise_iterate_applyList_partial _ _ _ (by simp only [List.length_replicate]; omega),
      List.length_replicate] at hb
    convert hb using 1 <;> congr 2 <;> dsimp [n] <;> omega
  exact (constant_spine_arity_eq (arity i + k) n hc).symm

private theorem rel_trans {xs ys zs : List Behavior}
    (hxy : List.Forall₂ (· ≤ ·) xs ys) (hyz : List.Forall₂ (· ≤ ·) ys zs) :
    List.Forall₂ (· ≤ ·) xs zs := by
  induction hxy generalizing zs with
  | nil => cases hyz; exact .nil
  | cons h ht ih =>
    cases hyz with
    | cons h' ht' => exact .cons (h.trans h') (ih ht')

theorem args_values_ofList {n : Nat} (bs : List (Bohm n)) (env : Fin n → Behavior) :
    (BohmArgs.ofList bs).values env = bs.map (Bohm.denote env) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons (b.denote env)) ih

private theorem pending_values (k : Nat) (env : Fin (k + 1) → Behavior) :
    (etaPending k).map env = (List.ofFn (fun j : Fin k => env j.castSucc)).reverse := by
  simp only [etaPending, List.map_reverse, List.map_ofFn, Function.comp_def]

private theorem normalized_values {m k : Nat} (arity : Fin m → Nat)
    (bs : List (Bohm (m + k))) (target : Fin (k + 1) → Behavior) :
    (bs.map (fun b => b.runRigid (eraseRigids arity k) [])).map (Bohm.denote target) =
      bs.map (Bohm.denote (eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc))) := by
  simp only [List.map_map, Function.comp_def, Bohm.denote_runRigid, List.map_nil, applyList,
    eraseRigids_denote]

/-- A surviving root head must name an original constructor handler. -/
theorem head_is_handler {m k : Nat} (arity : Fin m → Nat) (v : Fin (m + k))
    (bs : BohmArgs (m + k)) (h : AnswerBound arity (.head v bs)) :
    ∃ i : Fin m, v = ReadbackScope.old k i := by
  have hsplit : (∃ i : Fin m, v = ReadbackScope.old k i) ∨
      (∃ j : Fin k, v = ReadbackScope.bound m k j) := by
    clear h bs arity
    induction k with
    | zero => exact Or.inl ⟨v, rfl⟩
    | succ k ih =>
      cases v using Fin.cases with
      | zero => exact Or.inr ⟨0, rfl⟩
      | succ v =>
        rcases ih v with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨i, congrArg Fin.succ hi⟩
        · exact Or.inr ⟨j.succ, congrArg Fin.succ hj⟩
  rcases hsplit with hi | ⟨j, rfl⟩
  · exact hi
  · let norm := bs.elems.map (fun b => b.runRigid (eraseRigids arity k) [])
    have hn : ∀ target : Fin (k + 1) → Behavior,
        (Bohm.head j.castSucc (BohmArgs.ofList norm)).denote target ≤
          applyList (target (Fin.last k)) ((etaPending k).map target) := by
      intro target
      rw [Bohm.denote_head_values, args_values_ofList, normalized_values, pending_values]
      have hb := h (target (Fin.last k)) (fun j => target j.castSucc)
      rw [Bohm.denote_head_values, eraseEnv, ReadbackScope.extend_bound,
        BohmArgs.values_elems] at hb
      exact hb
    have he := (normal_head_spine_inversion k j.castSucc (BohmArgs.ofList norm) hn).1
    exact False.elim (Fin.castSucc_ne_last j he)

/-- After the payload slots, all remaining arguments are bounded by the
corresponding answer variables, uniformly before erasing the handlers. -/
theorem head_tail_bound {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : BohmArgs (m + k)) (h : AnswerBound arity (.head (ReadbackScope.old k i) bs))
    (env : Fin m → Behavior) (args : Fin k → Behavior) :
    List.Forall₂ (· ≤ ·)
      ((bs.elems.drop (arity i)).map (Bohm.denote (ReadbackScope.extend env args)))
      (List.ofFn args).reverse := by
  have hlen := head_argument_count arity i bs h
  let tail := bs.elems.drop (arity i)
  let norm := tail.map (fun b => b.runRigid (eraseRigids arity k) [])
  have hn : ∀ target : Fin (k + 1) → Behavior,
      (Bohm.head (Fin.last k) (BohmArgs.ofList norm)).denote target ≤
        applyList (target (Fin.last k)) ((etaPending k).map target) := by
    intro target
    rw [Bohm.denote_head_values, args_values_ofList, normalized_values, pending_values]
    have hb := h (target (Fin.last k)) (fun j => target j.castSucc)
    rw [Bohm.denote_head_values] at hb
    have he : eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc)
        (ReadbackScope.old k i) = constant (arity i) (target (Fin.last k)) :=
      ReadbackScope.extend_old _ _ i
    rw [he, BohmArgs.values_elems] at hb
    have hc : applyList (constant (arity i) (target (Fin.last k)))
        (bs.elems.map (Bohm.denote (eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc)))) =
        applyList (target (Fin.last k))
          (tail.map (Bohm.denote (eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc)))) := by
      conv_lhs => rw [← List.take_append_drop (arity i) bs.elems]
      rw [List.map_append]
      apply apply_constant_prefix
      rw [List.length_map, List.length_take]
      omega
    rwa [hc] at hb
  have hr := (normal_head_spine_inversion k (Fin.last k) (BohmArgs.ofList norm) hn).2
    (Fin.snoc args ⊤)
  rw [args_values_ofList, normalized_values, pending_values] at hr
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hr
  have henv : ∀ v, ReadbackScope.extend env args v ≤ eraseEnv arity k ⊤ args v := by
    apply ReadbackScope.extend_rel
    · intro j
      rw [constant_top]
      exact _root_.le_top
    · intro j
      exact le_rfl
  have hm : List.Forall₂ (· ≤ ·)
      (tail.map (Bohm.denote (ReadbackScope.extend env args)))
      (tail.map (Bohm.denote (eraseEnv arity k ⊤ args))) := by
    induction tail with
    | nil => exact .nil
    | cons b bs ih =>
      exact .cons (LambdaKappa.denote_mono_env b.toLambda henv) ih
  exact rel_trans hm hr

end Polynomial
end Hstar
