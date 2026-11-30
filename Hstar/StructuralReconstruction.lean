module

public import Hstar.GeneratedPairs
public import Hstar.Head.Exposure
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.AdjointPairs
import Hstar.PermutationReconstruction
import Mathlib.Data.List.FinRange

/-!
# Complete reconstruction of first-order head maps

If each bound argument occurs at least once, a finite list of arguments
can be obtained by permutations and duplication. C, W, and post lifts
compile these maps to generated adjunctions, covering every admissible
partner of the resulting retraction. Arguments may be repeated arbitrarily.
Unused binders and arguments containing the distinguished input remain
outside this theorem.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def ArgumentMap {α : Type} (xs ys : List α) : Prop :=
  ∃ p : PairData, GeneratedPair p ∧ GaloisConnection (app p.1) (app p.2) ∧
    ∀ (env : α → Behavior) (f : Behavior),
      applyList (app p.1 f) (xs.map env) = applyList f (ys.map env)

theorem ArgumentMap.refl {α : Type} (xs : List α) : ArgumentMap xs xs :=
  permutation_generated (List.Perm.refl xs)

theorem ArgumentMap.of_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ArgumentMap xs ys := permutation_generated h

theorem ArgumentMap.cons {α : Type} {xs ys : List α} (h : ArgumentMap xs ys) (a : α) :
    ArgumentMap (a :: xs) (a :: ys) := by
  obtain ⟨p, hp, hgal, hact⟩ := h
  refine ⟨postPair p, hp.post, galois_post hgal, ?_⟩
  intro env f
  simp only [List.map_cons, applyList]
  change applyList (app (Algebra.comp p.1 f) (env a)) _ = _
  rw [comp_apply]
  exact hact env (app f (env a))

theorem ArgumentMap.trans {α : Type} {xs ys zs : List α}
    (hp : ArgumentMap xs ys) (hq : ArgumentMap ys zs) : ArgumentMap xs zs := by
  obtain ⟨p, hp, hgalp, hactp⟩ := hp
  obtain ⟨q, hq, hgalq, hactq⟩ := hq
  refine ⟨composePair p q, hp.comp hq, galois_comp hgalp hgalq, ?_⟩
  intro env f
  change applyList (app (Algebra.comp p.1 q.1) f) _ = _
  rw [comp_apply, hactp, hactq]

theorem ArgumentMap.duplicate {α : Type} (a : α) (xs : List α) :
    ArgumentMap (a :: xs) (a :: a :: xs) := by
  have hp : GeneratedPair ((Algebra.denote .w : Behavior), Algebra.denote .joinArgs) := by
    apply GeneratedPair.seed
    simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨(Algebra.denote .w, Algebra.denote .joinArgs), hp, copy_join_galois, ?_⟩
  intro env f
  simp only [List.map_cons, applyList]
  rw [show app (app (Algebra.denote .w) f) (env a) =
    app (app f (env a)) (env a) from Algebra.w_apply _ _]

private theorem duplicate_filter {α : Type} [DecidableEq α] (a : α) (ys : List α)
    (ha : a ∈ ys) : ArgumentMap (a :: ys.filter (fun b => decide (b ≠ a))) ys := by
  induction ys with
  | nil => cases ha
  | cons b ys ih =>
    by_cases hb : b = a
    · subst b
      by_cases ha' : a ∈ ys
      · have hh := (ArgumentMap.duplicate a (ys.filter (fun b => decide (b ≠ a)))).trans
          ((ih ha').cons a)
        simpa only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false] using hh
      · have hf : ys.filter (fun b => decide (b ≠ a)) = ys := by
          apply List.filter_eq_self.mpr
          intro b hb
          simp only [decide_eq_true_eq]
          intro he
          subst b
          exact ha' hb
        simpa only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, hf] using ArgumentMap.refl (a :: ys)
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with he | hm
        · exact False.elim (hb he.symm)
        · exact hm
      have hh := (ArgumentMap.of_perm (List.Perm.swap b a
        (ys.filter (fun c => decide (c ≠ a))))).trans ((ih ha').cons b)
      simpa [List.filter_cons, hb] using hh

/-- Compilation of every finite variable map with no unused inputs. -/
theorem argumentMap_of_support {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hs : ∀ a, a ∈ xs ↔ a ∈ ys) : ArgumentMap xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ArgumentMap.refl []
    | cons a ys =>
      have hh := (hs a).mpr List.mem_cons_self
      cases hh
  | cons a xs ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ ys := (hs a).mp List.mem_cons_self
    have hr : ∀ b, b ∈ xs ↔ b ∈ ys.filter (fun c => decide (c ≠ a)) := by
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hb
        refine ⟨(hs b).mp (List.mem_cons_of_mem _ hb), ?_⟩
        intro he
        subst b
        exact hna hb
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.mp ((hs b).mpr hb) with he | hm
        · exact False.elim (hne he)
        · exact hm
    exact ((ih _ hnd hr).cons a).trans (duplicate_filter a ys ha)

/-- Complete A coverage of every head map which passes variables, uses every
bound variable, and may permute or repeat them. -/
theorem structural_retraction_le_generated (n : Nat) (ys : List (Fin n))
    (hcover : ∀ i : Fin n, i ∈ ys) (r s : Behavior)
    (hact : ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app r f) (List.ofFn env) = applyList f (ys.map env))
    (hadm : Algebra.Admissible r s) : Algebra.pair r s ≤ generatedPairs := by
  have hs : ∀ i : Fin n, i ∈ List.ofFn (fun j : Fin n => j) ↔ i ∈ ys := by
    intro i
    exact iff_of_true (List.mem_ofFn.mpr ⟨i, rfl⟩) (hcover i)
  obtain ⟨p, hp, hgal, hpa⟩ := argumentMap_of_support
    (List.ofFn (fun i : Fin n => i)) ys (List.nodup_ofFn_ofInjective Function.injective_id) hs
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
