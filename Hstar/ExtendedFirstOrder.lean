module

public import Hstar.ExtendedPairs
public import Hstar.FirstOrderReconstruction
import Hstar.AdjointPairs
import Hstar.ArityAdjoints
import Hstar.PermutationReconstruction
import Hstar.StructuralReconstruction
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Complete first-order reconstruction, including unused binders

The K/push constructor drops unused input slots. The old permutation,
duplication, and constant insertion constructions handle the remaining
slots. Thus every first-order single-head retraction has a generated
adjunction in the extended family, covering all its admissible partners.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem sublist_extended {α : Type} {xs ys : List α} (h : ys.Sublist xs) :
    ∃ p : PairData, ExtendedPair p ∧ GaloisConnection (app p.1) (app p.2) ∧
      ∀ (env : α → Behavior) (f : Behavior),
        applyList (app p.1 f) (xs.map env) = applyList f (ys.map env) := by
  induction h with
  | slnil =>
    refine ⟨(Algebra.denote .identity, Algebra.denote .identity),
      identity_pair_generated.extended, identity_galois, ?_⟩
    intro env f
    exact identity_apply f
  | cons a h ih =>
    obtain ⟨p, hp, hgal, hact⟩ := ih
    refine ⟨composePair (raise, push) p, raise_push_extended.comp hp,
      galois_comp raise_push_galois hgal, ?_⟩
    intro env f
    simp only [List.map_cons, applyList]
    rw [composePair, comp_apply]
    change applyList (app (app (Algebra.denote .k) (app p.1 f)) (env a)) _ = _
    rw [k_apply]
    exact hact env f
  | cons_cons a h ih =>
    obtain ⟨p, hp, hgal, hact⟩ := ih
    refine ⟨postPair p, hp.post, galois_post hgal, ?_⟩
    intro env f
    simp only [List.map_cons, applyList]
    change applyList (app (Algebra.comp p.1 f) (env a)) _ = _
    rw [comp_apply]
    exact hact env (app f (env a))

theorem firstOrder_adjunction_extended (n : Nat) (ys : List (HeadArgument (Fin n)))
    (r : Behavior)
    (hact : ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app r f) (List.ofFn env) =
        applyList f (ys.map (HeadArgument.value env))) :
    ∃ p : PairData, ExtendedPair p ∧ GaloisConnection (app p.1) (app p.2) ∧ p.1 = r := by
  let all : List (Fin n) := List.ofFn (fun i => i)
  let used := all.filter (fun i => decide (HeadArgument.var i ∈ ys))
  have hnd : used.Nodup := List.Nodup.filter _
    (List.nodup_ofFn_ofInjective Function.injective_id)
  have hs : ∀ i : Fin n, i ∈ used ↔ i ∈ HeadArgument.vars ys := by
    intro i
    change i ∈ all.filter (fun j => decide (HeadArgument.var j ∈ ys)) ↔ _
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hi
      exact (HeadArgument.mem_variables i ys).mpr hi.2
    · intro hi
      exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, (HeadArgument.mem_variables i ys).mp hi⟩
  obtain ⟨p, hp, hgalp, hpa⟩ := sublist_extended
    (List.filter_sublist (p := fun i => decide (HeadArgument.var i ∈ ys)) (l := all))
  obtain ⟨q, hq, hgalq, hqa⟩ := argumentMap_of_support used (HeadArgument.vars ys) hnd hs
  obtain ⟨t, ht, hgalt, hta⟩ := constant_arguments_generated ys
  let total := composePair p (composePair q t)
  have htotal : ExtendedPair total := hp.comp (hq.extended.comp ht.extended)
  have htotalgal : GaloisConnection (app total.1) (app total.2) :=
    galois_comp hgalp (galois_comp hgalq hgalt)
  have hr : r = total.1 := by
    apply ext
    intro f
    apply eq_of_applyList_ofFn n
    intro env
    rw [hact]
    change _ = applyList (app (Algebra.comp p.1 (Algebra.comp q.1 t.1)) f) (List.ofFn env)
    rw [comp_apply]
    have hh := hpa env (app (Algebra.comp q.1 t.1) f)
    simp only [all, List.map_ofFn, Function.comp_def] at hh
    rw [hh, comp_apply, hqa env, hta env]
  exact ⟨total, htotal, htotalgal, hr.symm⟩

theorem firstOrder_retraction_le_extended (n : Nat) (ys : List (HeadArgument (Fin n)))
    (r s : Behavior)
    (hact : ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app r f) (List.ofFn env) =
        applyList f (ys.map (HeadArgument.value env)))
    (hadm : Algebra.Admissible r s) : Algebra.pair r s ≤ extendedPairs := by
  obtain ⟨total, htotal, htotalgal, hr⟩ := firstOrder_adjunction_extended n ys r hact
  have hs' : Algebra.Admissible total.1 s := by rw [hr]; exact hadm
  have hb := (pair_mono le_rfl ((admissible_galois_right_iff htotalgal s).mp hs')).trans
    htotal.le_extendedPairs
  rwa [hr] at hb

end Hstar.Observation.Behavior
