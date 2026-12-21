module

import Hstar.Prod
public import Hstar.JoinDegree
public import Hstar.Polynomial.Inhabitants
import Hstar.Polynomial.JoinDegree

/-!
# Sharp degree bounds for polynomial observations

A consumer can require every one of n independent tags. A single payload
slot can carry such tags for arbitrary n.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

variable {n m k : Nat}

def gate (i : Fin n) : Behavior :=
  stackMap (List.ofFn (fun j => if j = i then I else ⊥)).reverse

private theorem gate_apply (i : Fin n) (s : Finset (Fin n)) :
    app (gate i) (nullaryJoin s) = if i ∈ s then I else ⊥ := by
  rw [gate, stackMap_apply, nullaryJoin_apply]
  split
  · rename_i hi
    apply le_antisymm
    · exact Finset.sup_le fun j _ => by split <;> simp
    · simpa using Finset.le_sup (f := fun j => if j = i then I else ⊥) hi
  · rename_i hi
    exact le_antisymm (Finset.sup_le fun j hj => by
      simp [show j ≠ i from fun h => hi (h ▸ hj)]) _root_.bot_le

/-- Thread success through every tag test. -/
def requireTags : List (Fin n) → Behavior
  | [] => app (Algebra.denote .k) TOP
  | i :: is => app (app (Algebra.denote .s) (gate i)) (requireTags is)

theorem requireTags_apply (is : List (Fin n)) (s : Finset (Fin n)) :
    app (requireTags is) (nullaryJoin s) = if is.toFinset ⊆ s then TOP else ⊥ := by
  induction is with
  | nil => simp [requireTags, k_apply]
  | cons i is ih =>
    have he : app (requireTags (i :: is)) (nullaryJoin s) =
        app (app (gate i) (nullaryJoin s)) (app (requireTags is) (nullaryJoin s)) :=
      Algebra.s_apply (gate i) (requireTags is) (nullaryJoin s)
    by_cases hi : i ∈ s
    · simp [Finset.insert_subset_iff, he, gate_apply, hi, Behavior.identity_apply, ih]
    · simp [Finset.insert_subset_iff, he, gate_apply, hi, bot_apply]

private theorem lower (n : Nat) (f : Behavior) (v : Fin n → Behavior)
    (eval : ∀ s : Finset (Fin n), app f (s.sup v) = if Finset.univ ⊆ s then TOP else ⊥) :
    ∀ k < n, ¬ JoinDegree k f := by
  intro k hk hf
  have hn : ¬ app f (Finset.univ.sup v) ≤ ⊥ := by simp [eval]
  obtain ⟨t, _, ht, he⟩ := hf.indexed _ _ _ hn
  have hne : ¬ Finset.univ ⊆ t := fun h => by
    have := Finset.card_le_card h
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact (Nat.not_le_of_lt hk) (this.trans ht)
  simp [eval, hne] at he

/-- Every tag can be essential in a single comparison. -/
theorem nullary_lower (n : Nat) :
    ∃ g, ∀ k < n, ¬ JoinDegree k (Algebra.comp g (raw (fun _ : Fin n => 0))) := by
  refine ⟨requireTags (Finset.univ : Finset (Fin n)).toList, lower n _
    (fun i => constructorValue i []) ?_⟩
  intro s
  have he := (raw_nullary_fixed_iff (m := n) (nullaryJoin s)).mpr (.inr ⟨s, rfl⟩)
  rw [Behavior.comp_apply, ← nullaryJoin, he, requireTags_apply, Finset.toList_toFinset]

/-- Apply the first field of a Church pair to its second field.
Both projections preserve joins. -/
def runPair : Behavior :=
  app (app (Algebra.denote .s) (evalAt (Algebra.denote .k))) (evalAt falseSelector)

theorem runPair_apply (x : Behavior) :
    app runPair x = app (app x (Algebra.denote .k)) (app x falseSelector) := by
  have h := Algebra.s_apply (evalAt (Algebra.denote .k)) (evalAt falseSelector) x
  change app runPair x = app (app (evalAt _) x) (app (evalAt _) x) at h
  rwa [evalAt_apply, evalAt_apply] at h

/-- One fixed consumer needs arbitrarily many alternatives. The input
supplies the same test in every first field and a different tag in each second field. -/
theorem runPair_unbounded (k : Nat) : ¬ JoinDegree k runPair := by
  let n := k + 1
  let test := requireTags (Finset.univ : Finset (Fin n)).toList
  let v (i : Fin n) := Algebra.pair test (constructorValue i [])
  have fields (s : Finset (Fin n)) :
      app (s.sup v) (Algebra.denote .k) = s.sup (fun _ => test) ∧
      app (s.sup v) falseSelector = nullaryJoin s := by
    induction s using Finset.induction_on with
    | empty => simp [bot_apply, nullaryJoin]
    | insert i s hi ih =>
      simp only [Finset.sup_insert, sup_app, ih.1, ih.2]
      simp only [v, pair_k_apply, pair_false_apply, nullaryJoin, Finset.sup_insert, and_self]
  refine lower n runPair v ?_ k (Nat.lt_succ_self _)
  intro s
  rw [runPair_apply, (fields s).1, (fields s).2]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hn : ¬ (Finset.univ : Finset (Fin n)) ⊆ ∅ := fun h =>
      Finset.notMem_empty _ (h (Finset.mem_univ (0 : Fin (k + 1))))
    rw [Finset.sup_empty, bot_apply, ite_eq_right hn]
  · rw [Finset.sup_const hs]
    simpa only [Finset.toList_toFinset] using
      requireTags_apply (Finset.univ : Finset (Fin n)).toList s

def lastField : Nat → Behavior
  | 0 => I
  | d + 1 => app (Algebra.denote .k) (lastField d)

theorem lastField_apply (d : Nat) (x : Behavior) :
    applyList (lastField d) (List.replicate d ⊥ ++ [x]) = x := by
  induction d with
  | zero => exact Behavior.identity_apply _
  | succ d ih =>
    rw [lastField, List.replicate_succ, List.cons_append, applyList, k_apply, ih]

/-- One payload slot provides an additive surjection onto all behaviors. -/
theorem payload_degree_iff {a : Fin m → Nat} (j : Fin m) (hj : 0 < a j) :
    ∃ read : Behavior, ∀ (f : Behavior) (k : Nat),
      JoinDegree k (Algebra.comp (Algebra.comp f read) (raw a)) ↔ JoinDegree k f := by
  let d := a j - 1
  let env : Fin m → Behavior := fun _ => lastField d
  let read := stackMap (List.ofFn env).reverse
  have hb : app (raw a) ⊥ = ⊥ := (cast _).fixed_of_natural (Natural.bot _)
  have hs : Function.Surjective (app (Algebra.comp read (raw a))) := by
    intro x
    have hlen : (List.replicate d (⊥ : Behavior) ++ [x]).length = a j := by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, d]
      omega
    refine ⟨constructorValue j (List.replicate d ⊥ ++ [x]), ?_⟩
    rw [Behavior.comp_apply, constructorValue_fixed _ _ hlen]
    unfold read
    rw [stackMap_apply, constructorValue_apply]
    exact lastField_apply d _
  refine ⟨read, fun f k => ?_⟩
  have he : Algebra.comp (Algebra.comp f read) (raw a) =
      Algebra.comp f (Algebra.comp read (raw a)) := by
    apply ext
    intro x
    simp only [Behavior.comp_apply]
  rw [he]
  apply JoinDegree.comp_surjective_iff _ _ hs
  · exact comp_preservesJoin (stackMap_preservesJoin _) (raw_preservesJoin _)
  · unfold read
    rw [Behavior.comp_apply, hb, stackMap_apply, applyList_bot]

theorem payload_unbounded {a : Fin m → Nat} (j : Fin m) (hj : 0 < a j) :
    ∃ g, ∀ k, ¬ JoinDegree k (Algebra.comp g (raw a)) := by
  obtain ⟨read, h⟩ := payload_degree_iff j hj
  exact ⟨Algebra.comp runPair read, fun k hk => runPair_unbounded k ((h runPair k).mp hk)⟩

/-- Exact uniform bound over all downstream consumers. -/
theorem uniform_degree_iff (a : Fin m → Nat) (k : Nat) :
    (∀ g, JoinDegree k (Algebra.comp g (raw a))) ↔
      (∀ j, a j = 0) ∧ max 1 m ≤ k := by
  constructor
  · intro h
    have ha : ∀ j, a j = 0 := by
      intro j
      by_contra hn
      obtain ⟨g, hg⟩ := payload_unbounded j (Nat.pos_of_ne_zero hn)
      exact hg k (h g)
    refine ⟨ha, max_le ?_ ?_⟩
    · by_contra! hk
      have he := h I
      rw [show k = 0 by omega, JoinDegree.zero_iff] at he
      have ht := he TOP
      have hb : app (raw a) ⊥ = ⊥ := (cast _).fixed_of_natural (Natural.bot _)
      simp only [Behavior.comp_apply, Behavior.identity_apply, hb] at ht
      exact _root_.top_ne_bot ((_root_.le_top.antisymm (raw_extensive a TOP)).symm.trans ht)
    · rw [funext ha] at h
      obtain ⟨g, hg⟩ := nullary_lower m
      exact le_of_not_gt fun hk => hg k hk (h g)
  · rintro ⟨ha, hk⟩ g
    rw [funext ha]
    exact (nullary_degree m g).mono hk

end Hstar.Polynomial
