module

public import Hstar.Oracle.ScottTree
import Mathlib.Tactic.Bound.Init

/-! # Structural Scott syntax for the free SKJ algebra -/

@[expose] public noncomputable section

namespace Hstar.ScottTree

open Observation (Behavior)
open Observation.Behavior ClosedLambda TestingLogic.Testable PlotkinFlat

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "ap" => Observation.Behavior.app

def alphabet := sum unit bool

def toTree : Term → Tree (Unit ⊕ Bool)
  | .s => .atom (.inl ())
  | .k => .atom (.inr true)
  | .j => .atom (.inr false)
  | .app f x => .node (toTree f) (toTree x)

theorem onto (x : Tree (Unit ⊕ Bool)) : ∃ t, toTree t = x := by
  induction x with
  | atom i =>
    rcases i with _ | (_ | _)
    · exact ⟨.s, rfl⟩
    · exact ⟨.j, rfl⟩
    · exact ⟨.k, rfl⟩
  | node _ _ hf hx =>
    obtain ⟨t, rfl⟩ := hf
    obtain ⟨u, rfl⟩ := hx
    exact ⟨.app t u, rfl⟩

def tree (t : Term) := code alphabet (toTree t)

def node := lam2 (cst (Algebra.denote .inr) ⋆ (cst (Algebra.denote .pair) ⋆ v1 ⋆ v0))

theorem node_apply (t u : Term) : ap (ap node (tree t)) (tree u) = tree (.app t u) := by
  unfold node
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

def build := lam3 (cst node ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))
def pack := fixed (lam2 (v0 ⋆ cst (tree .s) ⋆ cst (tree .k) ⋆ cst (tree .j) ⋆ (cst build ⋆ v1)))

theorem pack_quote (t : Term) : ap pack (quote t) = tree t := by
  have h (x : Behavior) : ap pack x =
      caseOf x (tree .s) (tree .k) (tree .j) (ap build pack) := by
    unfold pack
    conv_lhs => rw [fixed_unfold]
    unfold caseOf
    beta
  induction t with
  | s => rw [h, case_s]
  | k => rw [h, case_k]
  | j => rw [h, case_j]
  | app f x hf hx =>
    have hb (a b : Behavior) : ap (ap (ap build pack) a) b =
        ap (ap node (ap pack a)) (ap pack b) := by unfold build; beta
    rw [h, case_app, hb, hf, hx, node_apply]

def select (s k j : Behavior) := lam1 (v0 ⋆ (cst K ⋆ cst s) ⋆
  (cst (lam1 (v0 ⋆ cst k ⋆ cst j))))

def casesOnCode (s k j b : Behavior) := lam1 (v0 ⋆ cst (select s k j) ⋆ cst b)

variable (s k j b : Behavior)

theorem cases_apply (x : Behavior) : ap (casesOnCode s k j b) x =
    ap (ap x (select s k j)) b := by unfold casesOnCode; beta

theorem cases_s : ap (casesOnCode s k j b) (tree .s) = s := by
  rw [cases_apply]
  change ap (ap (inl (inl I)) _) _ = _
  rw [inl_apply]
  have hs (x : Behavior) : ap (select s k j) x =
      ap (ap x (ap K s)) (lam1 (v0 ⋆ cst k ⋆ cst j)) := by unfold select; beta
  rw [hs, inl_apply, k_apply]

theorem cases_k : ap (casesOnCode s k j b) (tree .k) = k := by
  rw [cases_apply]
  change ap (ap (inl (inr K)) _) _ = _
  rw [inl_apply]
  have hs (x : Behavior) : ap (select s k j) x =
      ap (ap x (ap K s)) (lam1 (v0 ⋆ cst k ⋆ cst j)) := by unfold select; beta
  rw [hs, inr_apply]
  simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  exact k_apply _ _

theorem cases_j : ap (casesOnCode s k j b) (tree .j) = j := by
  rw [cases_apply]
  change ap (ap (inl (inr falseSelector)) _) _ = _
  rw [inl_apply]
  have hs (x : Behavior) : ap (select s k j) x =
      ap (ap x (ap K s)) (lam1 (v0 ⋆ cst k ⋆ cst j)) := by unfold select; beta
  rw [hs, inr_apply]
  simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  exact falseSelector_apply _ _

theorem cases_app (t u : Term) : ap (casesOnCode s k j b) (tree (.app t u)) =
    ap b (Algebra.pair (tree t) (tree u)) := by
  rw [cases_apply]
  exact inr_apply _ _ _

def run := lam2 ((v1 ⋆ (v0 ⋆ cst K)) ⋆ (v1 ⋆ (v0 ⋆ cst falseSelector)))
def eval := fixed (lam2 (v0 ⋆ cst (select (Algebra.denote .s) K (Algebra.denote .j)) ⋆
  (cst run ⋆ v1)))

theorem execute (t : Term) : ap eval (tree t) = Algebra.denote t := by
  have h (x : Behavior) : ap eval x =
      ap (casesOnCode (Algebra.denote .s) K (Algebra.denote .j) (ap run eval)) x := by
    rw [cases_apply]
    unfold eval
    conv_lhs => rw [fixed_unfold]
    beta
  induction t with
  | s => rw [h, cases_s]
  | k => rw [h, cases_k]
  | j => rw [h, cases_j]
  | app f x hf hx =>
    have hr (p : Behavior) : ap (ap run eval) p =
        ap (ap eval (ap p K)) (ap eval (ap p falseSelector)) := by unfold run; beta
    rw [h, cases_app, hr, pair_k_apply, pair_false_apply, hf, hx]
    rfl

def comparePair := lam3 ((v2 ⋆ (v1 ⋆ cst K) ⋆ (v0 ⋆ cst K)) ⋆
  (v2 ⋆ (v1 ⋆ cst falseSelector) ⋆ (v0 ⋆ cst falseSelector)))
def compareNode := lam3 (v0 ⋆ cst (select ⊥ ⊥ ⊥) ⋆ (cst comparePair ⋆ v2 ⋆ v1))
def same := select (casesOnCode I ⊥ ⊥ ⊥) (casesOnCode ⊥ I ⊥ ⊥) (casesOnCode ⊥ ⊥ I ⊥)
def eqCode := fixed (lam2 (v0 ⋆ cst same ⋆ (cst compareNode ⋆ v1)))

theorem eq_code (t u : Term) : ap (ap eqCode (tree t)) (tree u) = if t = u then I else ⊥ := by
  have h (x : Behavior) : ap eqCode x = ap (casesOnCode (casesOnCode I ⊥ ⊥ ⊥)
      (casesOnCode ⊥ I ⊥ ⊥) (casesOnCode ⊥ ⊥ I ⊥) (ap compareNode eqCode)) x := by
    rw [cases_apply]
    unfold eqCode same
    conv_lhs => rw [fixed_unfold]
    beta
  have hn (p y : Behavior) : ap (ap (ap compareNode eqCode) p) y =
      ap (casesOnCode ⊥ ⊥ ⊥ (ap (ap comparePair eqCode) p)) y := by
    rw [cases_apply]
    unfold compareNode
    beta
  have hc (p q : Behavior) : ap (ap (ap comparePair eqCode) p) q =
      ap (ap (ap eqCode (ap p K)) (ap q K))
        (ap (ap eqCode (ap p falseSelector)) (ap q falseSelector)) := by unfold comparePair; beta
  induction t generalizing u <;> rw [h] <;> cases u <;>
    simp only [cases_s, cases_k, cases_j, cases_app, hn, hc, pair_k_apply, pair_false_apply, bot_apply, Term.app.injEq] <;> try solve | simp
  rename_i f x hf hx g y
  rw [hf, hx]
  split_ifs <;> simp_all [Observation.Behavior.identity_apply, bot_apply]

end Hstar.ScottTree
