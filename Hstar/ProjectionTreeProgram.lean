module

public import Hstar.TreeOptionProgram
public import Hstar.TreeDispatch

/-!
# A verified recursive projection parser in finite SKJ

The program checks the four projection constructors and returns a canonical
optional projection code. Invalid tags or binary payloads are rejected.
-/

@[expose] public section

namespace Hstar

open TreeExpr

namespace TreeCode

def projectionBinary (k : Nat) (decode : QuotedTree → QuotedTree) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node a b => mergeOptions k (decode a) (decode b)

def projectionTable (a b : QuotedTree) : List (QuotedTree × QuotedTree) :=
  [(nat 0, optional projection (Option.some .bot)), (nat 1, optional projection (Option.some .identity)),
    (nat 2, a), (nat 3, b)]

def parsedProjection : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node k .leaf => TreeExpr.dispatchValue k (projectionTable .leaf .leaf)
  | .node k (.node a b) => TreeExpr.dispatchValue k
    (projectionTable (mergeOptions 2 (parsedProjection a) (parsedProjection b))
      (mergeOptions 3 (parsedProjection a) (parsedProjection b)))

theorem getNat_code {code : QuotedTree} {n : Nat} (h : getNat code = Option.some n) : code = nat n := by
  induction code generalizing n with
  | leaf =>
    have hn : 0 = n := Option.some.inj h
    subst n
    rfl
  | node a b ha hb =>
    cases a with
    | node c d => simp only [getNat] at h; contradiction
    | leaf =>
      cases hn : getNat b with
      | none => simp only [getNat, hn] at h; contradiction
      | some k =>
        simp only [getNat, hn] at h
        have hs : k + 1 = n := Option.some.inj h
        subst n
        rw [hb hn]
        rfl

private theorem getProjection_dispatch (key payload : QuotedTree) :
    optional projection (getProjection (.node key payload)) = TreeExpr.dispatchValue key
      (projectionTable (projectionBinary 2 (fun t => optional projection (getProjection t)) payload)
        (projectionBinary 3 (fun t => optional projection (getProjection t)) payload)) := by
  cases hn : getNat key with
  | none =>
    have hne (n : Nat) : key ≠ nat n := by
      intro he
      rw [he, getNat_nat] at hn
      contradiction
    simp [getProjection, hn, projectionTable, TreeExpr.dispatchValue, hne, optional]
  | some n =>
    have he := getNat_code hn
    subst key
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      cases payload with
      | leaf => rfl
      | node a b =>
        rw [getProjection.eq_def]
        simp only [getNat_nat]
        cases ha : getProjection a <;> cases hb : getProjection b <;>
          simp [ha, hb, TreeExpr.dispatchValue, projectionTable, projectionBinary,
            mergeOptions, optional, projection, tag, nat]
    | 3 =>
      cases payload with
      | leaf => rfl
      | node a b =>
        rw [getProjection.eq_def]
        simp only [getNat_nat]
        cases ha : getProjection a <;> cases hb : getProjection b <;>
          simp [ha, hb, TreeExpr.dispatchValue, projectionTable, projectionBinary,
            mergeOptions, optional, projection, tag, nat]
    | n + 4 =>
      rw [getProjection.eq_def]
      simp only [getNat_nat]
      simp [TreeExpr.dispatchValue, projectionTable, nat, optional]

theorem parsedProjection_correct (input : QuotedTree) :
    parsedProjection input = optional projection (getProjection input) :=
  match input with
  | .leaf => rfl
  | .node key .leaf => by rw [getProjection_dispatch]; rfl
  | .node key (.node a b) => by
    rw [getProjection_dispatch]
    simp only [parsedProjection, projectionBinary, parsedProjection_correct a, parsedProjection_correct b]

end TreeCode

namespace TreeExpr

def projectionBinary (k : Nat) : TreeExpr 3 :=
  .branch (.var 0) .leaf (taggedPairOptions k (.recur (.var 1)) (.recur (.var 0)))

def projectionProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (dispatch (.var 1)
      [(TreeCode.nat 0, .literal (TreeCode.optional TreeCode.projection (Option.some .bot))),
       (TreeCode.nat 1, .literal (TreeCode.optional TreeCode.projection (Option.some .identity))),
       (TreeCode.nat 2, projectionBinary 2), (TreeCode.nat 3, projectionBinary 3)])

theorem projectionProgram_executes (input : QuotedTree) :
    Eval projectionProgram (fun _ => input) projectionProgram (TreeCode.parsedProjection input) :=
  match input with
  | .leaf => .branchLeaf (.var _ _) (.leaf _)
  | .node key payload => by
    apply Eval.branchNode (.var _ _)
    cases payload with
    | leaf =>
      apply Eval.dispatch (.var _ _) _ (.leaf _)
      exact .cons ⟨rfl, .literal _ _⟩ (.cons ⟨rfl, .literal _ _⟩
        (.cons ⟨rfl, .branchLeaf (.var _ _) (.leaf _)⟩
          (.cons ⟨rfl, .branchLeaf (.var _ _) (.leaf _)⟩ .nil)))
    | node a b =>
      apply Eval.dispatch (.var _ _) _ (.leaf _)
      refine .cons ⟨rfl, .literal _ _⟩ (.cons ⟨rfl, .literal _ _⟩
        (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)))
      all_goals exact .branchNode (.var _ _) (.taggedPairOptions_raw
        (.recur (.var _ _) (projectionProgram_executes a))
        (.recur (.var _ _) (projectionProgram_executes b)))

end TreeExpr

def projectionTreeFunction : TreeFunction (fun input =>
    TreeCode.optional TreeCode.projection (TreeCode.getProjection input)) where
  program := TreeExpr.projectionProgram
  executes input := by
    rw [← TreeCode.parsedProjection_correct]
    exact TreeExpr.projectionProgram_executes input

end Hstar
