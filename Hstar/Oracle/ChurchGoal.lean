module

public import Hstar.Oracle.GoalCode

/-! # Four-handler Church trees as directly executable subgoal codes -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode.Church

open Hstar.ClosedLambda Hstar.PlotkinFlat
open Hstar.PartrecCompiler (num encodeTerm pairC pair_num strictSucc strictSucc_num)
open Hstar.Plotkin (idB id_app)
open Behavior (fixed fixed_unfold)
local notation "ap" => Behavior.app

def leafS := lam4 v3
def leafK := lam4 v2
def leafJ := lam4 v1
def node := lam6 (v0 ⋆ (v5 ⋆ v3 ⋆ v2 ⋆ v1 ⋆ v0) ⋆ (v4 ⋆ v3 ⋆ v2 ⋆ v1 ⋆ v0))

def tree : Term → Behavior
  | .s => leafS
  | .k => leafK
  | .j => leafJ
  | .app f x => ap (ap node (tree f)) (tree x)

theorem fold_node (f x : Term) (a b c d : Behavior) :
    caseOf (tree (.app f x)) a b c d =
      ap (ap d (caseOf (tree f) a b c d)) (caseOf (tree x) a b c d) := by
  rw [tree]
  unfold caseOf node
  beta

def eval := lam1 (v0 ⋆ cst (Algebra.denote .s) ⋆ cst (Algebra.denote .k) ⋆
  cst (Algebra.denote .j) ⋆ cst idB)

theorem execute (t : Term) : ap eval (tree t) = Algebra.denote t := by
  have h (x : Behavior) : ap eval x =
      caseOf x (Algebra.denote .s) (Algebra.denote .k) (Algebra.denote .j) idB := by
    unfold eval caseOf
    beta
  induction t with
  | s => rw [h, tree]; unfold caseOf leafS; beta
  | k => rw [h, tree]; unfold caseOf leafK; beta
  | j => rw [h, tree]; unfold caseOf leafJ; beta
  | app f x hf hx =>
    rw [h, fold_node, id_app, ← h, ← h, hf, hx]
    rfl

def combine := lam2 (cst strictSucc ⋆ (cst strictSucc ⋆ (cst strictSucc ⋆
  (cst pairC ⋆ v1 ⋆ v0))))

def index := lam1 (v0 ⋆ cst (num 0) ⋆ cst (num 1) ⋆ cst (num 2) ⋆ cst combine)

theorem number (t : Term) : ap index (tree t) = num (encodeTerm t) := by
  have h (x : Behavior) : ap index x = caseOf x (num 0) (num 1) (num 2) combine := by
    unfold index caseOf
    beta
  induction t with
  | s => rw [h, tree]; unfold caseOf leafS; beta
  | k => rw [h, tree]; unfold caseOf leafK; beta
  | j => rw [h, tree]; unfold caseOf leafJ; beta
  | app f x hf hx =>
    have hc (a b : Behavior) : ap (ap combine a) b =
        ap strictSucc (ap strictSucc (ap strictSucc (ap (ap pairC a) b))) := by
      unfold combine
      beta
    rw [h, fold_node, ← h, ← h, hf, hx, hc, pair_num, strictSucc_num, strictSucc_num, strictSucc_num]
    rfl

/-- Recursion is confined to conversion from free Scott syntax. -/
def build := lam3 (cst node ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))
def convert := fixed (lam2 (v0 ⋆ cst leafS ⋆ cst leafK ⋆ cst leafJ ⋆ (cst build ⋆ v1)))

theorem convert_quote (t : Term) : ap convert (quote t) = tree t := by
  have h (x : Behavior) : ap convert x = caseOf x leafS leafK leafJ (ap build convert) := by
    unfold convert
    conv_lhs => rw [fixed_unfold]
    unfold caseOf
    beta
  induction t with
  | s => rw [h, case_s, tree]
  | k => rw [h, case_k, tree]
  | j => rw [h, case_j, tree]
  | app f x hf hx =>
    have hb (a b : Behavior) : ap (ap (ap build convert) a) b =
        ap (ap node (ap convert a)) (ap convert b) := by unfold build; beta
    rw [h, case_app, hb, hf, hx, tree]

def kit : GoalCode where
  pack := convert
  index := index
  eval := eval
  number t := by rw [convert_quote, number]
  execute t := by rw [convert_quote, execute]

theorem code_eq (t : Term) : kit.code t = tree t := convert_quote t

theorem reflect (t : Term) :
    embed (Behavior.box (tree t)) ≤ kit.W ↔ embed (ap eval (tree t)) ≤ kit.W := by
  rw [execute, ← code_eq, kit.program]

end Hstar.Observation.Completion.GoalCode.Church
