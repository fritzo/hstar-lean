module

public import Hstar.Oracle.QLessFusion
import Hstar.Oracle.FiniteRange

/-! # Open reduction of comparison programs

An open expression is instantiated before forming the free code of a
comparison operand. Its variables may stand for arbitrary oracle terms.
A guard on a variable requires a verdict only at the table in use.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior ClosedLambda PlotkinFlat TestingLogic
open Completion (embed)
open Plotkin (idB id_app)

/-- A successful or absent answer, excluding the error element. -/
def IsAnswer (x : Completion) : Prop := ∃ P : Prop, x = verdict P

theorem isAnswer_iff (x : Completion) :
    IsAnswer x ↔ Completion.app (embed rawSemi) x = x ∧ x ≤ embed idB := by
  classical
  rw [Completion.semi_fixed_iff]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨_, rfl, ?_⟩, verdict_le_embed_idB _⟩
    by_cases h : p <;> simp [h, IsSemi, Plotkin.idB]
  · rintro ⟨⟨b, rfl, hb⟩, h⟩
    rcases hb with rfl | rfl | rfl
    · exact ⟨False, by simp [verdict]⟩
    · exact ⟨True, by simp [verdict, Plotkin.idB]⟩
    · exact (Verdict.identity_ne_top (top_le_iff.mp ((Completion.embed_le_iff _ _).mp h))).elim

/-- Exactly the two possible answers are fixed by the identity test. -/
theorem test_eq_iff (R : Table) (m : OTerm) :
    test R idB m = meaning R m ↔ IsAnswer (meaning R m) :=
  ⟨fun h => ⟨_, h.symm⟩, fun ⟨_, h⟩ => test_verdict h⟩

/-- Generate the outer query only after instantiating its operand. -/
def check (a : Term) (m : OTerm) : OTerm := ask (quote a) (quote m.abs)

theorem check_spec (a : Term) (m : OTerm) :
    meaning qlessTable (check a m) = test qlessTable (Algebra.denote a) m :=
  test_true a m

theorem check_step_iff (R : Table) (m : OTerm) :
    meaning (step R) (check .identity m) = meaning R m ↔ IsAnswer (meaning R m) := by
  rw [check, test_step]
  exact test_eq_iff R m

/-- A same-stage contraction already fails for a literal answer
when the outer query has yet to arrive. -/
theorem check_empty :
    meaning ∅ (check .identity (.const idB)) ≠ meaning ∅ (.const idB) := by
  rw [check, meaning_ask_quote, show meaning ∅ (.const idB) = _ from OTerm.osem_const _]
  intro e
  have hb := (verdict_le_bot _).mpr (Set.notMem_empty (Term.identity, (OTerm.const idB).abs))
  rw [e, ← embed_bot, Completion.embed_le_iff, le_bot_iff] at hb
  exact Plotkin.idB_ne_bot hb

/-- Variables range over oracle terms. Only the right operand of a
comparison may mention the oracle. -/
inductive Expr (ι : Type) where
  | var (i : ι)
  | lit (m : OTerm)
  | app (m n : Expr ι)
  | join (m n : Expr ι)
  | query (a : Term) (m : Expr ι)

namespace Expr

variable {ι κ : Type}

def run (ρ : ι → OTerm) : Expr ι → OTerm
  | .var i => ρ i
  | .lit m => m
  | .app m n => .app (run ρ m) (run ρ n)
  | .join m n => (run ρ m).joinTerm (run ρ n)
  | .query a m => check a (run ρ m)

def subst (σ : ι → Expr κ) : Expr ι → Expr κ
  | .var i => σ i
  | .lit m => .lit m
  | .app m n => .app (subst σ m) (subst σ n)
  | .join m n => .join (subst σ m) (subst σ n)
  | .query a m => .query a (subst σ m)

theorem run_subst (σ : ι → Expr κ) (ρ : κ → OTerm) (e : Expr ι) :
    run ρ (subst σ e) = run (fun i => run ρ (σ i)) e := by
  induction e <;> simp_all only [subst, run]

abbrev value (ρ : ι → OTerm) (e : Expr ι) := meaning qlessTable (run ρ e)

/-- Open contexts may duplicate variables, including inside further
comparisons. One environment is shared by all occurrences. -/
theorem value_congr {ρ τ : ι → OTerm}
    (h : ∀ i, meaning qlessTable (ρ i) = meaning qlessTable (τ i)) (e : Expr ι) :
    value ρ e = value τ e := by
  induction e with
  | var i => exact h i
  | lit => rfl
  | app _ _ hm hn => exact OTerm.osem_app_congr (directed_approx _) hm hn
  | join m n hm hn =>
    change meaning _ (OTerm.joinTerm _ _) = meaning _ (OTerm.joinTerm _ _)
    simp only [value, meaning] at *
    rw [OTerm.osem_joinTerm, OTerm.osem_joinTerm, hm, hn]
  | query a m hm =>
    unfold value at *
    rw [run, run, check_spec, check_spec, test, test, hm]

variable {Γ : Set ι} {Δ : Set κ} {m n : Expr ι}

/-- Only marked variables need to be answers. -/
def Admits (Γ : Set ι) (ρ : ι → OTerm) : Prop :=
  ∀ i ∈ Γ, IsAnswer (meaning qlessTable (ρ i))

/-- A syntax-directed sufficient condition. Queries are safe regardless
of their operand. Literals can use the two tests in `isAnswer_iff`. -/
inductive Safe (Γ : Set ι) : Expr ι → Prop where
  | var {i : ι} : i ∈ Γ → Safe Γ (.var i)
  | lit {t : OTerm} : IsAnswer (meaning qlessTable t) → Safe Γ (.lit t)
  | query (a : Term) (m : Expr ι) : Safe Γ (.query a m)
  | app {m n : Expr ι} : Safe Γ m → Safe Γ n → Safe Γ (.app m n)
  | join {m n : Expr ι} : Safe Γ m → Safe Γ n → Safe Γ (.join m n)

theorem Safe.subst (h : Safe Γ m) {σ : ι → Expr κ} (hs : ∀ i ∈ Γ, Safe Δ (σ i)) :
    Safe Δ (m.subst σ) := by
  induction h with
  | var hi => exact hs _ hi
  | lit ht => exact .lit ht
  | query => exact .query _ _
  | app _ _ ih ik => exact .app ih ik
  | join _ _ ih ik => exact .join ih ik

theorem value_app (ρ : ι → OTerm) (m n : Expr ι) :
    value ρ (.app m n) = Completion.app (value ρ m) (value ρ n) :=
  (Completion.app_osem (directed_approx _) _ _).symm

theorem value_join (ρ : ι → OTerm) (m n : Expr ι) :
    value ρ (.join m n) = value ρ m ⊔ value ρ n :=
  OTerm.osem_joinTerm _ _

theorem value_query (ρ : ι → OTerm) (a : Term) (m : Expr ι) :
    value ρ (.query a m) = verdict (embed (Algebra.denote a) ≤ value ρ m) :=
  check_spec _ _

theorem Safe.sound (h : Safe Γ m) {ρ : ι → OTerm} (hρ : Admits Γ ρ) :
    IsAnswer (value ρ m) := by
  induction h with
  | var hi => exact hρ _ hi
  | lit ht => exact ht
  | query => exact ⟨_, value_query _ _ _⟩
  | app _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p ∧ q, by rw [value_app, hp, hq, verdict_and]⟩
  | join _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p ∨ q, by rw [value_join, hp, hq, verdict_or]⟩

/-- Sound open equations at the least table. -/
def EqUnder (Γ : Set ι) (m n : Expr ι) : Prop := ∀ ρ, Admits Γ ρ → value ρ m = value ρ n

theorem EqUnder.subst (h : EqUnder Γ m n) {σ : ι → Expr κ} (hs : ∀ i ∈ Γ, Safe Δ (σ i)) :
    EqUnder Δ (m.subst σ) (n.subst σ) := by
  intro ρ hρ
  unfold value
  rw [run_subst, run_subst]
  exact h _ fun i hi => (hs i hi).sound hρ

/-- Simultaneously replace any number of subexpressions in any open
context. The surrounding context needs no verdict annotation. -/
theorem EqUnder.context {σ τ : κ → Expr ι} (h : ∀ i, EqUnder Γ (σ i) (τ i)) (e : Expr κ) :
    EqUnder Γ (e.subst σ) (e.subst τ) := by
  intro ρ hρ
  unfold value
  rw [run_subst, run_subst]
  exact value_congr (fun i => h i ρ hρ) e

/-- The exact guard for erasing an identity comparison under all
admissible substitutions, including those producing errors. -/
theorem recheck_iff :
    EqUnder Γ (.query .identity m) m ↔ ∀ ρ, Admits Γ ρ → IsAnswer (value ρ m) := by
  unfold EqUnder
  refine forall_congr' fun ρ => forall_congr' fun _ => ?_
  unfold value
  rw [run, check_spec]
  exact test_eq_iff _ _

theorem Safe.recheck (h : Safe Γ m) : EqUnder Γ (.query .identity m) m :=
  recheck_iff.mpr fun _ hρ => h.sound hρ

/-- Eliminate a query duplicated by an idempotent conjunction. -/
theorem Safe.app_self (h : Safe Γ m) : EqUnder Γ (.app m m) m := by
  intro ρ hρ
  obtain ⟨p, hp⟩ := h.sound hρ
  rw [value_app, hp, verdict_and, and_self]

theorem Safe.absorb (h : Safe Γ m) (k : Safe Γ n) :
    EqUnder Γ (.join m (.app m n)) m := by
  intro ρ hρ
  obtain ⟨p, hp⟩ := h.sound hρ
  obtain ⟨q, hq⟩ := k.sound hρ
  rw [value_join, value_app, hp, hq, verdict_and, verdict_or,
    show (p ∨ p ∧ q) = p from propext ⟨fun h => h.elim id And.left, Or.inl⟩]

private theorem pass_apply (ρ : ι → OTerm) (e : Expr ι) :
    Completion.app (embed idB) (value ρ e) = value ρ e := by
  rw [← show value ρ (.lit (.const idB)) = embed idB from OTerm.osem_const _,
    ← value_app]
  exact OTerm.osem_eq_of_forall_interp fun _ => id_app _

private theorem fail_apply (ρ : ι → OTerm) (e : Expr ι) :
    Completion.app (embed ⊥) (value ρ e) = embed ⊥ := by
  rw [← show value ρ (.lit (.const ⊥)) = embed ⊥ from OTerm.osem_const _,
    ← value_app]
  exact OTerm.osem_eq_of_forall_interp fun _ => bot_apply _

/-- Pull a guard out of a query. The payload is unrestricted and used once. -/
theorem Safe.guard (h : Safe Γ m) {a : Term} (ha : (Algebra.denote a : Behavior) ≠ ⊥)
    (n : Expr ι) : EqUnder Γ (.query a (.app m n)) (.app m (.query a n)) := by
  classical
  intro ρ hρ
  obtain ⟨p, hp⟩ := h.sound hρ
  rw [value_query, value_app, value_app, hp]
  by_cases h : p
  · rw [show verdict p = embed idB by simp [verdict, h], pass_apply, pass_apply, value_query]
  · have hn : ¬ embed (Algebra.denote a) ≤ embed ⊥ :=
      fun he => ha (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp he))
    rw [show verdict p = embed ⊥ by simp [verdict, h], fail_apply, fail_apply]
    simp [verdict, hn]

/-- Nonbottom is necessary for unrestricted guard extraction even
when the guard is a constant and the payload is closed. -/
theorem guard_iff (Γ : Set ι) (a : Term) :
    (∀ m n, Safe Γ m → EqUnder Γ (.query a (.app m n)) (.app m (.query a n))) ↔
      (Algebra.denote a : Behavior) ≠ ⊥ := by
  classical
  refine ⟨fun h ha => ?_, fun ha m n hm => hm.guard ha n⟩
  let b : Expr ι := .lit (.const ⊥)
  have hb : Safe Γ b := .lit ⟨False, by simp [meaning, verdict]⟩
  let ρ : ι → OTerm := fun _ => .const ⊥
  have he := h b b hb ρ (fun _ _ => ⟨False, by simp [ρ, meaning, verdict]⟩)
  rw [value_query, ha, value_app ρ b (.query a b),
    show value ρ b = embed ⊥ from OTerm.osem_const _, fail_apply] at he
  simp only [verdict, ite_eq_left (Completion.embed_bot_le _)] at he
  exact Plotkin.idB_ne_bot (Completion.embedding.injective he)

/-- A right join of answers can split for any pure left operand,
since answers are comparable. -/
theorem Safe.split_right (h : Safe Γ m) (k : Safe Γ n) (a : Term) :
    EqUnder Γ (.query a (.join m n)) (.join (.query a m) (.query a n)) := by
  classical
  intro ρ hρ
  have hc : value ρ m ≤ value ρ n ∨ value ρ n ≤ value ρ m := by
    obtain ⟨p, hp⟩ := h.sound hρ
    obtain ⟨q, hq⟩ := k.sound hρ
    rw [hp, hq]
    by_cases b : p
    · exact Or.inr (by simpa [verdict, b] using verdict_le_embed_idB q)
    · exact Or.inl (by simpa [verdict, b] using Completion.embed_bot_le (verdict q))
  rw [value_query, value_join, value_join, value_query, value_query, verdict_or]
  congr 1
  exact propext (by
    rcases hc with he | he
    · rw [sup_eq_right.mpr he]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.trans he) id⟩
    · rw [sup_eq_left.mpr he]
      exact ⟨Or.inl, fun h => h.elim id (fun e => e.trans he)⟩)

/-- The pure left join splits without a guard on the open right operand. -/
theorem split_left (Γ : Set ι) (a b : Term) (m : Expr ι) :
    EqUnder Γ (.query (.app (.app .j a) b) m) (.app (.query a m) (.query b m)) := by
  intro ρ _
  rw [value_query, value_app, value_query, value_query, verdict_and]
  change verdict (embed ((Algebra.denote a : Behavior) ⊔ Algebra.denote b) ≤ _) = _
  rw [Completion.embed_sup_le_iff]

section Reduction

variable (marked : ι → Bool)

/-- Count explicit comparisons, treating oracle literals as opaque. -/
def queries : Expr ι → Nat
  | .var _ | .lit _ => 0
  | .app m n | .join m n => queries m + queries n
  | .query _ m => queries m + 1

/-- Traverse once, returning a sufficient answer annotation alongside
the residual term. The only test on pure syntax is literal identity. -/
def fuse : Expr ι → Expr ι × Bool
  | .var i => (.var i, marked i)
  | .lit t => (.lit t, false)
  | .app m n =>
    let x := fuse m
    let y := fuse n
    (.app x.1 y.1, x.2 && y.2)
  | .join m n =>
    let x := fuse m
    let y := fuse n
    (.join x.1 y.1, x.2 && y.2)
  | .query a m =>
    let x := fuse m
    (if a = .identity ∧ x.2 = true then x.1 else .query a x.1, true)

/-- The pass preserves meaning under every admissible substitution,
certifies each positive annotation and never adds a comparison. -/
theorem fuse_spec (e : Expr ι) :
    EqUnder {i | marked i = true} (fuse marked e).1 e ∧
    ((fuse marked e).2 = true → Safe {i | marked i = true} (fuse marked e).1) ∧
    queries (fuse marked e).1 ≤ queries e := by
  induction e with
  | var i => exact ⟨fun _ _ => rfl, fun h => .var h, le_rfl⟩
  | lit t => exact ⟨fun _ _ => rfl, by simp [fuse], le_rfl⟩
  | app m n hm hn =>
    simp only [fuse, queries, Bool.and_eq_true]
    refine ⟨fun ρ hρ => ?_, fun h => .app (hm.2.1 h.1) (hn.2.1 h.2),
      Nat.add_le_add hm.2.2 hn.2.2⟩
    rw [value_app, value_app ρ m n, hm.1 ρ hρ, hn.1 ρ hρ]
  | join m n hm hn =>
    simp only [fuse, queries, Bool.and_eq_true]
    refine ⟨fun ρ hρ => ?_, fun h => .join (hm.2.1 h.1) (hn.2.1 h.2),
      Nat.add_le_add hm.2.2 hn.2.2⟩
    rw [value_join, value_join ρ m n, hm.1 ρ hρ, hn.1 ρ hρ]
  | query a m hm =>
    simp only [fuse]
    have he : EqUnder {i | marked i = true} (.query a (fuse marked m).1) (.query a m) := by
      intro ρ hρ
      rw [value_query, value_query, hm.1 ρ hρ]
    split
    · next h =>
        obtain ⟨rfl, hs⟩ := h
        exact ⟨fun ρ hρ => ((hm.2.1 hs).recheck ρ hρ).symm.trans (he ρ hρ),
          fun _ => hm.2.1 hs, hm.2.2.trans (Nat.le_succ _)⟩
    · exact ⟨he, fun _ => .query _ _, Nat.succ_le_succ hm.2.2⟩

theorem fuse_nested (a : Term) (m : Expr ι) :
    (fuse marked (.query .identity (.query a m))).1 = (fuse marked (.query a m)).1 := by
  simp [fuse]

/-- All redundant checks recognized by these annotations disappear
in the first traversal, including nested chains. -/
theorem fuse_idempotent (e : Expr ι) :
    fuse marked (fuse marked e).1 = fuse marked e := by
  induction e with
  | var | lit => rfl
  | app m n hm hn | join m n hm hn => simp only [fuse, hm, hn]
  | query a m hm =>
    rw [fuse]
    dsimp only
    split
    · next h =>
        rw [hm]
        exact Prod.ext rfl h.2
    · next h =>
        rw [fuse]
        simp only [hm, ite_eq_right h]

end Reduction

end Expr
end Hstar.QLess
