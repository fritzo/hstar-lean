module

public import Hstar.Bohm.NaryEta
public import Hstar.NormalReadback
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.ArgumentMasks
import Hstar.Semi

/-!
# Inverting uniform head-spine bounds

A symbolic head uniformly below the canonical eta spine has the same head
and arity; each argument is uniformly below its corresponding variable.
Arguments may be arbitrary head expressions, not normal trees. Finite
readback and its demand completeness supply that extension.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem etaPending_values {α : Type} (n : Nat) (env : Fin n → α) (f : α) :
    (etaPending n).map (Fin.snoc env f) = (List.ofFn env).reverse := by
  simp only [etaPending, List.map_reverse, List.map_ofFn, Function.comp_def, Fin.snoc_castSucc]

private theorem args_test_rel {m : Nat} (fuel : Nat) (bs : BohmArgs m) (xs : List (Fin m))
    (h : bs.test (fun b i => etaCompare fuel b i []) xs = true) (env : Fin m → Behavior) :
    List.Forall₂ (· ≤ ·) (bs.values env) (xs.map env) := by
  cases bs with
  | nil => cases xs with | nil => exact .nil | cons i xs => cases h
  | cons b bs =>
    cases xs with
    | nil => cases h
    | cons i xs =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (etaCompare_sound fuel b i [] hb env) (args_test_rel fuel bs xs ht env)

/-- No linearity or variable independence is assumed for the source arguments. -/
theorem normal_head_spine_inversion (n : Nat) (v : Fin (n + 1)) (bs : BohmArgs (n + 1))
    (h : ∀ env : Fin (n + 1) → Behavior,
      (Bohm.head v bs).denote env ≤ applyList (env (Fin.last n)) ((etaPending n).map env)) :
    v = Fin.last n ∧ ∀ env : Fin (n + 1) → Behavior,
      List.Forall₂ (· ≤ ·) (bs.values env) ((etaPending n).map env) := by
  let body := (Bohm.head v bs : Bohm (n + 1))
  have hi : body.bindAll.denote Fin.elim0 ≤ Algebra.denote .identity := by
    apply Algebra.le_of_app_le
    intro f
    apply le_of_applyList_fin n
    intro env
    have hh := Bohm.denote_bindAll body (Fin.snoc env f)
    rw [reverse_ofFn_snoc, applyList] at hh
    change applyList (app (body.bindAll.denote Fin.elim0) f) (List.ofFn env).reverse ≤
      applyList (app (Algebra.denote .identity) f) (List.ofFn env).reverse
    rw [hh, identity_apply]
    have hb := h (Fin.snoc env f)
    rwa [Fin.snoc_last, etaPending_values] at hb
  have hc := (identityCompare_iff (body.weight + n + 1) body.bindAll
    (by rw [Bohm.bindAll_weight]; omega)).mpr hi
  rw [identityCompare_bindAll] at hc
  change (v == Fin.last n) && bs.test (fun b i => etaCompare bs.weight b i []) (etaPending n) = true at hc
  obtain ⟨hv, hbs⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨beq_iff_eq.mp hv, fun env => args_test_rel _ _ _ hbs env⟩

theorem headExpr_le_of_readbacks {m : Nat} (t : HeadExpr (Fin m))
    (env : Fin m → Behavior) (z : Behavior)
    (h : ∀ fuel, (normalReadback fuel t).denote env ≤ z) : t.eval env ≤ z := by
  classical
  let codes : Fin m → Code := fun i => .ofTerm (Classical.choose (exists_term (env i)))
  have hc (i : Fin m) : ofCode (codes i) = env i :=
    (denote_eq _).symm.trans (Classical.choose_spec (exists_term (env i)))
  have he : t.eval env = ofCode (t.instantiate codes) := by
    rw [← HeadExpr.eval_instantiate]
    congr 1
    funext i
    exact (hc i).symm
  rw [he]
  apply Demand.complete
  intro fuel
  apply (normalReadback_demand fuel t codes env ?_).mono (h fuel)
  intro i
  rw [← hc i]
  exact Demand.refl fuel (codes i)

private theorem bohmArgs_values_ofList {m : Nat} (bs : List (Bohm m)) (env : Fin m → Behavior) :
    (BohmArgs.ofList bs).values env = bs.map (Bohm.denote env) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons (b.denote env)) ih

private theorem readback_arg_rel {m : Nat} (fuel : Nat) (args : List (HeadExpr (Fin m)))
    (env : Fin m → Behavior) :
    List.Forall₂ (· ≤ ·) (args.map (fun t => (normalReadback fuel t).denote env))
      (args.map (HeadExpr.eval env)) := by
  induction args with
  | nil => exact .nil
  | cons a args ih => exact .cons (normalReadback_le fuel a env) ih

private theorem readback_rel_complete {m : Nat} (args : List (HeadExpr (Fin m))) (xs : List (Fin m))
    (h : ∀ fuel (env : Fin m → Behavior),
      List.Forall₂ (· ≤ ·) (args.map (fun t => (normalReadback fuel t).denote env)) (xs.map env)) :
    ∀ env : Fin m → Behavior, List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) (xs.map env) := by
  induction args generalizing xs with
  | nil =>
    cases xs with
    | nil => exact fun _ => .nil
    | cons i xs => have hh := h 0 (fun _ => ⊤); cases hh
  | cons a args ih =>
    cases xs with
    | nil => have hh := h 0 (fun _ => ⊤); cases hh
    | cons i xs =>
      intro env
      apply List.Forall₂.cons
      · apply headExpr_le_of_readbacks a env (env i)
        intro fuel
        cases h fuel env with | cons ha _ => exact ha
      · apply ih xs ?_ env
        intro fuel env
        cases h fuel env with | cons _ ht => exact ht

/-- A semantic inversion theorem for arbitrary, possibly computational arguments. -/
theorem head_spine_inversion (n : Nat) (v : Fin (n + 1)) (args : List (HeadExpr (Fin (n + 1))))
    (h : ∀ env : Fin (n + 1) → Behavior,
      applyList (env v) (args.map (HeadExpr.eval env)) ≤
        applyList (env (Fin.last n)) ((etaPending n).map env)) :
    v = Fin.last n ∧ ∀ env : Fin (n + 1) → Behavior,
      List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) ((etaPending n).map env) := by
  have hc (fuel : Nat) : v = Fin.last n ∧ ∀ env : Fin (n + 1) → Behavior,
      List.Forall₂ (· ≤ ·) (args.map (fun t => (normalReadback fuel t).denote env))
        ((etaPending n).map env) := by
    let bs := BohmArgs.ofList (args.map (normalReadback fuel))
    have hh := normal_head_spine_inversion n v bs (fun env => by
      rw [Bohm.denote_head_values, bohmArgs_values_ofList, List.map_map]
      exact (applyList_mono₂ le_rfl (readback_arg_rel fuel args env)).trans (h env))
    refine ⟨hh.1, ?_⟩
    intro env
    have he := hh.2 env
    simpa only [bs, bohmArgs_values_ofList, List.map_map, Function.comp_def] using he
  exact ⟨(hc 0).1, readback_rel_complete args (etaPending n) (fun fuel => (hc fuel).2)⟩

end Hstar.Observation.Behavior
