module

public import Hstar.PairReconstruction

/-!
# Complete reconstruction of permutation head forms

A finite permutation of the arguments passed to the distinguished first
input is realized by generated C moves and their post lifts. The resulting
pair is an adjunction. Hence every admissible section for that retraction
is covered as a whole Church pair, not just on bounded observations.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem identity_pair_generated :
    GeneratedPair ((Algebra.denote .identity : Behavior), Algebra.denote .identity) := by
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil]
  exact List.mem_cons_self

theorem exchange_pair_generated :
    GeneratedPair ((Algebra.denote .c : Behavior), Algebra.denote .c) := by
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- The witness depends on the finite permutation, before any actual values
are supplied for its variables. -/
theorem permutation_generated {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ∃ p : PairData, GeneratedPair p ∧ GaloisConnection (app p.1) (app p.2) ∧
      ∀ (env : α → Behavior) (f : Behavior),
        applyList (app p.1 f) (xs.map env) = applyList f (ys.map env) := by
  induction h with
  | nil =>
    refine ⟨(Algebra.denote .identity, Algebra.denote .identity),
      identity_pair_generated, identity_galois, ?_⟩
    intro env f
    exact identity_apply f
  | cons a h ih =>
    obtain ⟨p, hp, hgal, hact⟩ := ih
    refine ⟨postPair p, hp.post, galois_post hgal, ?_⟩
    intro env f
    simp only [List.map_cons, applyList]
    change applyList (app (Algebra.comp p.1 f) (env a)) _ = _
    rw [comp_apply]
    exact hact env (app f (env a))
  | swap a b xs =>
    refine ⟨(Algebra.denote .c, Algebra.denote .c),
      exchange_pair_generated, exchange_galois, ?_⟩
    intro env f
    simp only [List.map_cons, applyList]
    rw [show app (app (app (Algebra.denote .c) f) (env b)) (env a) =
      app (app f (env a)) (env b) from Algebra.c_apply _ _ _]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p, hp, hgalp, hactp⟩ := ih₁
    obtain ⟨q, hq, hgalq, hactq⟩ := ih₂
    refine ⟨composePair p q, hp.comp hq, galois_comp hgalp hgalq, ?_⟩
    intro env f
    change applyList (app (Algebra.comp p.1 q.1) f) _ = _
    rw [comp_apply, hactp, hactq]

theorem eq_of_applyList_ofFn (n : Nat) (f g : Behavior)
    (h : ∀ env : Fin n → Behavior,
      applyList f (List.ofFn env) = applyList g (List.ofFn env)) : f = g := by
  induction n generalizing f g with
  | zero => simpa only [List.ofFn_zero, applyList] using h Fin.elim0
  | succ n ih =>
    apply ext
    intro x
    apply ih
    intro env
    have hh := h (Fin.cases x env)
    simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, applyList] using hh

/-- A complete linear head case of A, with arbitrary admissible partner.
The input argument list contains each variable exactly once. -/
theorem permutation_retraction_le_generated (n : Nat) (ys : List (Fin n))
    (hperm : (List.ofFn (fun i : Fin n => i)).Perm ys)
    (r s : Behavior)
    (hact : ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app r f) (List.ofFn env) = applyList f (ys.map env))
    (hadm : Algebra.Admissible r s) : Algebra.pair r s ≤ generatedPairs := by
  obtain ⟨p, hp, hgal, hpa⟩ := permutation_generated hperm
  have hr : r = p.1 := by
    apply ext
    intro f
    apply eq_of_applyList_ofFn n
    intro env
    rw [hact]
    simpa only [List.map_ofFn, Function.comp_def] using (hpa env f).symm
  rw [hr] at hadm ⊢
  exact admissible_pair_le_generated_of_retraction hp hgal hadm

end Hstar.Observation.Behavior
