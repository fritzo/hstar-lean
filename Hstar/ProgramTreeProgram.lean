module

public import Hstar.BoundedNatTreeProgram
public import Hstar.ProjectionTreeProgram

/-!
# Recursive scoped cut-program parsing

The runtime parser receives a canonical scope bound and arbitrary syntax.
Its recursive calls preserve that protocol, including beneath binders.
-/

@[expose] public section

namespace Hstar

namespace TreeCode

def programTable (v a j l k c : QuotedTree) : List (QuotedTree × QuotedTree) :=
  [(nat 0, v), (nat 1, optional program (Option.some (.bot : CutProgram 0))),
    (nat 2, optional program (Option.some (.top : CutProgram 0))),
    (nat 3, a), (nat 4, j), (nat 5, l), (nat 6, k), (nat 7, c)]

def parsedProgram (n : Nat) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node key payload =>
    let binary : QuotedTree × QuotedTree × QuotedTree := match payload with
      | .leaf => (.leaf, .leaf, .leaf)
      | .node a b =>
        let x := parsedProgram n a
        let y := parsedProgram n b
        (mergeOptions 3 x y, mergeOptions 4 x y,
          mergeOptions 7 (parsedProjection a) y)
    TreeExpr.dispatchValue key (programTable
      (mapOption 0 (optional nat (boundedNat n payload)))
      binary.1 binary.2.1
      (mapOption 5 (parsedProgram (n + 1) payload))
      (mapOption 6 (parsedProgram n payload)) binary.2.2)

def decodedProgramTable (n : Nat) (payload : QuotedTree) : List (QuotedTree × QuotedTree) :=
  let binary : QuotedTree × QuotedTree × QuotedTree := match payload with
    | .leaf => (.leaf, .leaf, .leaf)
    | .node a b =>
      let x := optional program (getProgram n a)
      let y := optional program (getProgram n b)
      (mergeOptions 3 x y, mergeOptions 4 x y, mergeOptions 7 (parsedProjection a) y)
  programTable (mapOption 0 (optional nat (boundedNat n payload))) binary.1 binary.2.1
    (mapOption 5 (optional program (getProgram (n + 1) payload)))
    (mapOption 6 (optional program (getProgram n payload))) binary.2.2

private theorem getProgram_dispatch (n : Nat) (key payload : QuotedTree) :
    optional program (getProgram n (.node key payload)) =
      TreeExpr.dispatchValue key (decodedProgramTable n payload) := by
  cases hn : getNat key with
  | none =>
    have hne (j : Nat) : key ≠ nat j := by
      intro he
      rw [he, getNat_nat] at hn
      contradiction
    simp [getProgram, hn, decodedProgramTable, programTable, TreeExpr.dispatchValue, hne, optional]
  | some j =>
    have he := getNat_code hn
    subst key
    match j with
    | 0 =>
      rw [getProgram.eq_def]
      simp only [getNat_nat]
      change optional program _ = mapOption 0 (optional nat (boundedNat n payload))
      rw [boundedNat_eq]
      cases h : getNat payload with
      | none => simp [optional, mapOption]
      | some v =>
        by_cases hv : v < n <;> simp [hv, optional, mapOption, program, tag]
    | 1 => rfl
    | 2 => rfl
    | 3 =>
      cases payload with
      | leaf => rfl
      | node a b =>
        rw [getProgram.eq_def]
        simp only [getNat_nat]
        cases ha : getProgram n a <;> cases hb : getProgram n b <;>
          simp [ha, hb, decodedProgramTable, programTable, TreeExpr.dispatchValue,
            nat, optional, mergeOptions, program, tag]
    | 4 =>
      cases payload with
      | leaf => rfl
      | node a b =>
        rw [getProgram.eq_def]
        simp only [getNat_nat]
        cases ha : getProgram n a <;> cases hb : getProgram n b <;>
          simp [ha, hb, decodedProgramTable, programTable, TreeExpr.dispatchValue,
            nat, optional, mergeOptions, program, tag]
    | 5 =>
      rw [getProgram.eq_def]
      simp only [getNat_nat]
      cases h : getProgram (n + 1) payload <;>
        simp [h, decodedProgramTable, programTable, TreeExpr.dispatchValue, nat, optional, mapOption, program, tag]
    | 6 =>
      rw [getProgram.eq_def]
      simp only [getNat_nat]
      cases h : getProgram n payload <;>
        simp [h, decodedProgramTable, programTable, TreeExpr.dispatchValue, nat, optional, mapOption, program, tag]
    | 7 =>
      cases payload with
      | leaf => rfl
      | node a b =>
        rw [getProgram.eq_def]
        simp only [getNat_nat]
        cases ha : getProjection a <;> cases hb : getProgram n b <;>
          simp [ha, hb, decodedProgramTable, programTable, TreeExpr.dispatchValue,
            nat, optional, mergeOptions, program, tag, parsedProjection_correct]
    | j + 8 =>
      rw [getProgram.eq_def]
      simp only [getNat_nat]
      simp [decodedProgramTable, programTable, TreeExpr.dispatchValue, nat, optional]

theorem parsedProgram_correct (n : Nat) (input : QuotedTree) :
    parsedProgram n input = optional program (getProgram n input) :=
  match input with
  | .leaf => rfl
  | .node key payload => by
    rw [parsedProgram.eq_def, getProgram_dispatch]
    dsimp only []
    cases payload with
    | leaf => rfl
    | node a b =>
      simp only [decodedProgramTable, parsedProgram_correct n a, parsedProgram_correct n b,
        parsedProgram_correct (n + 1) (.node a b), parsedProgram_correct n (.node a b)]

end TreeCode

namespace TreeExpr

def programBinary (k : Nat) : TreeExpr 5 :=
  .branch (.var 0) .leaf (taggedPairOptions k
    (.recur (.node (.var 5) (.var 1))) (.recur (.node (.var 5) (.var 0))))

def programCut : TreeExpr 5 :=
  .branch (.var 0) .leaf (taggedPairOptions 7
    (.invoke projectionProgram (.var 1)) (.recur (.node (.var 5) (.var 0))))

def programParser : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 0) .leaf
      (dispatch (.var 1)
        [(TreeCode.nat 0, taggedOption 0 (.invoke boundedNatProgram (.node (.var 3) (.var 0)))),
         (TreeCode.nat 1, .literal (TreeCode.optional TreeCode.program (Option.some (.bot : CutProgram 0)))),
         (TreeCode.nat 2, .literal (TreeCode.optional TreeCode.program (Option.some (.top : CutProgram 0)))),
         (TreeCode.nat 3, programBinary 3), (TreeCode.nat 4, programBinary 4),
         (TreeCode.nat 5, taggedOption 5 (.recur (.node (.node .leaf (.var 3)) (.var 0)))),
         (TreeCode.nat 6, taggedOption 6 (.recur (.node (.var 3) (.var 0)))),
         (TreeCode.nat 7, programCut)]))

theorem programParser_executes (n : Nat) (input : QuotedTree) :
    Eval programParser (fun _ => .node (TreeCode.nat n) input) programParser
      (TreeCode.parsedProgram n input) :=
  match input with
  | .leaf => .branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _))
  | .node key payload => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [TreeCode.parsedProgram.eq_def]
    dsimp only []
    apply Eval.dispatch (.var _ _) _ (.leaf _)
    refine .cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .literal _ _⟩ (.cons ⟨rfl, .literal _ _⟩
      (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))
    · exact .taggedOption (.invoke (.node (.var _ _) (.var _ _)) (boundedNatProgram_executes n payload))
    · cases payload with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node a b => exact .branchNode (.var _ _) (.taggedPairOptions_raw
          (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n a))
          (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n b)))
    · cases payload with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node a b => exact .branchNode (.var _ _) (.taggedPairOptions_raw
          (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n a))
          (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n b)))
    · exact .taggedOption (.recur (.node (.node (.leaf _) (.var _ _)) (.var _ _))
        (programParser_executes (n + 1) payload))
    · exact .taggedOption (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n payload))
    · cases payload with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node a b => exact .branchNode (.var _ _) (.taggedPairOptions_raw
          (.invoke (.var _ _) (projectionProgram_executes a))
          (.recur (.node (.var _ _) (.var _ _)) (programParser_executes n b)))

end TreeExpr
theorem programParser_realizes (n : Nat) (input : QuotedTree) :
    Observation.Behavior.app (Algebra.denote (Term.treeProgram TreeExpr.programParser))
      (Observation.Behavior.quoteTree (.node (TreeCode.nat n) input)) =
      Observation.Behavior.quoteTree (TreeCode.optional TreeCode.program (TreeCode.getProgram n input)) := by
  rw [← TreeCode.parsedProgram_correct]
  exact TreeExpr.realizes (TreeExpr.programParser_executes n input)

end Hstar
