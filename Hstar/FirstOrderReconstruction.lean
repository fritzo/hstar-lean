module

public import Hstar.GeneratedPairs
public import Hstar.Head.Exposure
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.AdjointPairs
import Hstar.PermutationReconstruction
import Hstar.Semi.Candidate
import Hstar.StructuralReconstruction
import Mathlib.Data.List.FinRange

/-!
# Complete reconstruction of heads with vars and observation constants

The remaining arguments of a first-order head may be vars, BOT, or
TOP. If every bound variable is used, permutations, duplication, and the
arity seeds produce a generated adjunction for the entire head map.
-/

@[expose] public section

namespace Hstar

inductive HeadArgument (α : Type) where
  | var : α → HeadArgument α
  | bottom : HeadArgument α
  | top : HeadArgument α
  deriving DecidableEq, Repr

namespace HeadArgument

def value {α : Type} (env : α → Observation.Behavior) : HeadArgument α → Observation.Behavior
  | .var a => env a
  | .bottom => ⊥
  | .top => ⊤

def vars {α : Type} : List (HeadArgument α) → List α
  | [] => []
  | .var a :: xs => a :: vars xs
  | .bottom :: xs => vars xs
  | .top :: xs => vars xs

theorem mem_variables {α : Type} (a : α) (xs : List (HeadArgument α)) :
    a ∈ vars xs ↔ .var a ∈ xs := by
  induction xs with
  | nil => simp only [vars, List.not_mem_nil]
  | cons x xs ih =>
    cases x with
    | var b => simp only [vars, List.mem_cons, HeadArgument.var.injEq, ih]
    | bottom => simp only [vars, List.mem_cons, reduceCtorEq, false_or, ih]
    | top => simp only [vars, List.mem_cons, reduceCtorEq, false_or, ih]

end HeadArgument

namespace Observation.Behavior

theorem constant_arguments_generated {α : Type} (xs : List (HeadArgument α)) :
    ∃ p : PairData, GeneratedPair p ∧ GaloisConnection (app p.1) (app p.2) ∧
      ∀ (env : α → Behavior) (f : Behavior),
        applyList (app p.1 f) ((HeadArgument.vars xs).map env) =
          applyList f (xs.map (HeadArgument.value env)) := by
  induction xs with
  | nil =>
    refine ⟨(Algebra.denote .identity, Algebra.denote .identity),
      identity_pair_generated, identity_galois, ?_⟩
    intro env f
    exact identity_apply f
  | cons x xs ih =>
    obtain ⟨p, hp, hgal, hact⟩ := ih
    cases x with
    | var a =>
      refine ⟨postPair p, hp.post, galois_post hgal, ?_⟩
      intro env f
      simp only [HeadArgument.vars, List.map_cons, HeadArgument.value, applyList]
      change applyList (app (Algebra.comp p.1 f) (env a)) _ = _
      rw [comp_apply]
      exact hact env (app f (env a))
    | bottom =>
      refine ⟨composePair p (push, pull), hp.comp push_pull_generated,
        galois_comp hgal push_pull_galois, ?_⟩
      intro env f
      change applyList (app (Algebra.comp p.1 push) f) _ = _
      rw [comp_apply, HeadArgument.vars, hact env]
      simp only [List.map_cons, HeadArgument.value, applyList, push_apply]
    | top =>
      refine ⟨composePair p (lower, raise), hp.comp lower_raise_generated,
        galois_comp hgal lower_raise_galois, ?_⟩
      intro env f
      change applyList (app (Algebra.comp p.1 lower) f) _ = _
      rw [comp_apply, HeadArgument.vars, hact env]
      simp only [List.map_cons, HeadArgument.value, applyList, lower_apply]

/-- Complete A coverage of the first-order, single-head case, with arbitrary
admissible section. Every binder is used; its occurrences may be repeated
and interleaved with BOT and TOP in any finite order. -/
theorem firstOrder_retraction_le_generated (n : Nat) (ys : List (HeadArgument (Fin n)))
    (hcover : ∀ i : Fin n, HeadArgument.var i ∈ ys) (r s : Behavior)
    (hact : ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app r f) (List.ofFn env) =
        applyList f (ys.map (HeadArgument.value env)))
    (hadm : Algebra.Admissible r s) : Algebra.pair r s ≤ generatedPairs := by
  have hs : ∀ i : Fin n, i ∈ List.ofFn (fun j : Fin n => j) ↔
      i ∈ HeadArgument.vars ys := by
    intro i
    exact iff_of_true (List.mem_ofFn.mpr ⟨i, rfl⟩)
      ((HeadArgument.mem_variables i ys).mpr (hcover i))
  obtain ⟨p, hp, hgalp, hpa⟩ := argumentMap_of_support
    (List.ofFn (fun i : Fin n => i)) (HeadArgument.vars ys)
    (List.nodup_ofFn_ofInjective Function.injective_id) hs
  obtain ⟨q, hq, hgalq, hqa⟩ := constant_arguments_generated ys
  let pq := composePair p q
  have hr : r = pq.1 := by
    apply ext
    intro f
    apply eq_of_applyList_ofFn n
    intro env
    rw [hact]
    change _ = applyList (app (Algebra.comp p.1 q.1) f) (List.ofFn env)
    rw [comp_apply]
    have hh := hpa env (app q.1 f)
    simp only [List.map_ofFn, Function.comp_def] at hh
    rw [hh, hqa env]
  rw [hr] at hadm ⊢
  exact admissible_pair_le_generated_of_retraction (hp.comp hq) (galois_comp hgalp hgalq) hadm

end Observation.Behavior
end Hstar
