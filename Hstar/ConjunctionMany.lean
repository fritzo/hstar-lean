module

public import Hstar.ConjunctionSplitting
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.PairJoinObstruction
import Mathlib.Data.Set.Operations
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

/-! # Finite convergence conjunction needs all but one class to be killable

For classes each containing divergence and a convergent member, a finite
conjunction context exists exactly when at most one class is not uniformly
killable. Pair restrictions reuse the binary theorem; sufficiency compiles a
finite chain of the explicit binary splitters. Inputs remain concrete
behaviors, with one shared environment for every occurrence.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- A finite conjunction context. Index zero is the innermost binder, so
the argument list is reversed to match Expr.abstractAll. -/
def SplitsMany {count : Nat} (c : Behavior) (classes : Fin count → Set Behavior) : Prop :=
  ∀ env : Fin count → Behavior, (∀ i, env i ∈ classes i) →
    (applyList c (List.ofFn env).reverse ≠ ⊥ ↔ ∀ i, env i ≠ ⊥)

/-- `none` exempts no class; `some i` permits only class i to be nonkillable. -/
def AllButOneKillable {count : Nat} (classes : Fin count → Set Behavior) : Prop :=
  ∃ exempt : Option (Fin count), ∀ i, some i ≠ exempt → UniformlyKillable (classes i)

/-- Fix convergent inputs outside two chosen holes to obtain a binary splitter. -/
theorem SplitsMany.pair {count : Nat} {c : Behavior} {classes : Fin count → Set Behavior}
    (hc : SplitsMany c classes) (hw : ∀ i, ∃ w ∈ classes i, w ≠ ⊥)
    (p q : Fin count) (hpq : p ≠ q) : ∃ b, Splits b (classes p) (classes q) := by
  classical
  choose w hwm hwn using hw
  choose tw htw using fun i => exists_term (w i)
  obtain ⟨t, ht⟩ := exists_term c
  let args : List (Expr (Option (Option Empty))) := (List.ofFn (fun i =>
    if i = p then .var (some none) else if i = q then .var none else .const (tw i))).reverse
  let body := args.foldl Expr.app (.const t)
  refine ⟨Algebra.denote body.abstract.abstract.close, ?_⟩
  intro s hs u hu
  let env : Fin count → Behavior := fun i => if i = p then s else if i = q then u else w i
  have hmem : ∀ i, env i ∈ classes i := by
    intro i
    dsimp [env]
    split_ifs with hi hj
    · simpa only [hi] using hs
    · simpa only [hj] using hu
    · exact hwm i
  have henv : (∀ i, env i ≠ ⊥) ↔ s ≠ ⊥ ∧ u ≠ ⊥ := by
    constructor
    · intro h
      exact ⟨by simpa [env] using h p, by simpa [env, Ne.symm hpq] using h q⟩
    · rintro ⟨hsb, hub⟩ i
      dsimp [env]
      split_ifs
      · exact hsb
      · exact hub
      · exact hwn i
  have heval : args.map (Algebra.eval (Algebra.extend (Algebra.extend Empty.elim s) u)) =
      (List.ofFn env).reverse := by
    simp only [args, List.map_reverse, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    dsimp [env]
    split_ifs <;> simp only [Algebra.eval, Algebra.extend, htw]
  change Algebra.app (Algebra.app (Algebra.denote body.abstract.abstract.close) s) u ≠ ⊥ ↔ _
  rw [Algebra.closed_abstract_apply_two]
  change Algebra.eval _ (args.foldl Expr.app (.const t)) ≠ ⊥ ↔ _
  rw [Expr.eval_foldl_app, heval]
  change applyList (Algebra.denote t) _ ≠ ⊥ ↔ _
  rw [ht]
  exact (hc env hmem).trans henv

private theorem exists_conjunction_fold {α : Type} (classes : α → Set Behavior) (seed : Expr α)
    (xs : List α) (hk : ∀ i ∈ xs, UniformlyKillable (classes i)) :
    ∃ e : Expr α, ∀ env : α → Behavior, (∀ i, env i ∈ classes i) →
      (Algebra.eval env e ≠ ⊥ ↔ Algebra.eval env seed ≠ ⊥ ∧ ∀ i ∈ xs, env i ≠ ⊥) := by
  induction xs with
  | nil =>
    exact ⟨seed, fun env _ => by simp⟩
  | cons i xs ih =>
    obtain ⟨n, hn⟩ := hk i (by simp)
    obtain ⟨e, he⟩ := ih (fun j hj => hk j (by simp [hj]))
    refine ⟨.app (.app (.const (.conjunctionSplitter n)) e) (.var i), ?_⟩
    intro env hmem
    change app (app (conjunctionSplitter n) (Algebra.eval env e)) (env i) ≠ ⊥ ↔ _
    rw [conjunctionSplitter_splits n Set.univ (classes i) hn _ (Set.mem_univ _) _ (hmem i),
      he env hmem]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- Sufficiency needs neither divergence membership nor convergent members. -/
theorem exists_splitsMany_of_allButOneKillable {count : Nat}
    (classes : Fin count → Set Behavior) (hk : AllButOneKillable classes) :
    ∃ c, SplitsMany c classes := by
  classical
  obtain ⟨exempt, hk⟩ := hk
  cases exempt with
  | none =>
    obtain ⟨e, he⟩ := exists_conjunction_fold classes (.const .identity) (List.finRange count)
      (fun i _ => hk i (by simp))
    refine ⟨Algebra.denote e.abstractAll, ?_⟩
    intro env hmem
    rw [Expr.abstractAll_apply, he env hmem]
    simp only [Algebra.eval, ne_eq, identity_ne_bot, not_false_eq_true, true_and,
      List.mem_finRange, forall_const]
  | some r =>
    let xs := (List.finRange count).filter (fun i => i ≠ r)
    have hkill : ∀ i ∈ xs, UniformlyKillable (classes i) := by
      intro i hi
      apply hk i
      have hir : i ≠ r := of_decide_eq_true (List.mem_filter.mp hi).2
      simpa only [ne_eq, Option.some.injEq] using hir
    obtain ⟨e, he⟩ := exists_conjunction_fold classes (.var r) xs hkill
    refine ⟨Algebra.denote e.abstractAll, ?_⟩
    intro env hmem
    rw [Expr.abstractAll_apply, he env hmem]
    change env r ≠ ⊥ ∧ (∀ i ∈ xs, env i ≠ ⊥) ↔ ∀ i, env i ≠ ⊥
    constructor
    · rintro ⟨hr, hrest⟩ i
      by_cases hi : i = r
      · simpa only [hi] using hr
      · exact hrest i (by simp [xs, hi])
    · intro h
      exact ⟨h r, fun i _ => h i⟩

/-- Exact finite-family characterization. Every class contains divergence
and a convergent member; zero and one holes are included. -/
theorem exists_splitsMany_iff {count : Nat} (classes : Fin count → Set Behavior)
    (hbot : ∀ i, ⊥ ∈ classes i) (hw : ∀ i, ∃ w ∈ classes i, w ≠ ⊥) :
    (∃ c, SplitsMany c classes) ↔ AllButOneKillable classes := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    by_cases hex : ∃ i, ¬ UniformlyKillable (classes i)
    · obtain ⟨i, hi⟩ := hex
      refine ⟨some i, ?_⟩
      intro j hj
      have hij : i ≠ j := by intro he; exact hj (congrArg some he.symm)
      obtain ⟨b, hb⟩ := hc.pair hw i j hij
      exact (hb.uniformlyKillable_or (hbot i) (hbot j)).resolve_left hi
    · refine ⟨none, fun i _ => ?_⟩
      by_contra hi
      exact hex ⟨i, hi⟩
  · exact exists_splitsMany_of_allButOneKillable classes

/-- One class containing only divergence makes the conjunction always false. -/
theorem bot_splitsMany_of_eq_bot {count : Nat} (classes : Fin count → Set Behavior)
    (i : Fin count) (hi : ∀ s ∈ classes i, s = ⊥) : SplitsMany ⊥ classes := by
  intro env hmem
  rw [applyList_bot]
  constructor
  · intro h
    exact (h rfl).elim
  · intro h
    exact (h i (hi (env i) (hmem i))).elim

end Hstar.Observation.Behavior
