module

public import Hstar.NormalizationExecutionTreeProgram
public import Hstar.QuotedPairDescriptor

/-! # Parsing the finite input to the A admission test -/

@[expose] public section

namespace Hstar.TreeCode

theorem program_rename_same {n m : Nat} (t : CutProgram n) (ρ : Fin n → Fin m)
    (hρ : ∀ v, (ρ v).val = v.val) : program (t.rename ρ) = program t := by
  induction t generalizing m with
  | var v => exact congrArg (fun k => tag 0 (nat k)) (hρ v)
  | bot => rfl
  | top => rfl
  | app f x hf hx => exact congrArg₂ (fun a b => tag 3 (.node a b)) (hf ρ hρ) (hx ρ hρ)
  | join f x hf hx => exact congrArg₂ (fun a b => tag 4 (.node a b)) (hf ρ hρ) (hx ρ hρ)
  | lam b ih =>
    apply congrArg (fun b => tag 5 b)
    apply ih (LambdaKappa.liftRen ρ)
    intro v
    exact Fin.cases rfl (fun j => congrArg Nat.succ (hρ j)) v
  | kon b ih => exact congrArg (fun b => tag 6 b) (ih ρ hρ)
  | cut p b ih => exact congrArg (fun b => tag 7 (.node (projection p) b)) (ih ρ hρ)

def checkedPairSource (r s : CutProgram 0) (ps : List EtaProjection) : CutProgram 1 :=
  .app (r.rename Fin.elim0) (CutProgram.chain ps (.app (s.rename Fin.elim0) (.var 0)))

def executableCheckedPair (c : CheckedPair) : QuotedTree :=
  .node (program c.retraction) (.node (program c.section_) (.node (list projection c.chain)
    (.node (program (checkedPairSource c.retraction c.section_ c.chain)) (executableNormalization c.certificate))))

end Hstar.TreeCode

namespace Hstar.TreeExpr

def checkedPairSource {n : Nat} (r s ps : TreeExpr n) : TreeExpr n :=
  syntaxTag 3 (.node r (.invoke programChainProgram
    (.node ps (syntaxTag 3 (.node s (.literal (TreeCode.program (.var 0 : CutProgram 1))))))))

theorem Eval.checkedPairSource {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {retraction sectionExpr chain : TreeExpr n} {r s : CutProgram 0} {ps : List EtaProjection}
    (hr : Eval program env retraction (TreeCode.program r)) (hs : Eval program env sectionExpr (TreeCode.program s))
    (hp : Eval program env chain (TreeCode.list TreeCode.projection ps)) :
    Eval program env (TreeExpr.checkedPairSource retraction sectionExpr chain)
      (TreeCode.program (TreeCode.checkedPairSource r s ps)) := by
  have hr' : TreeCode.program (r.rename (m := 1) Fin.elim0) = TreeCode.program r :=
    TreeCode.program_rename_same r _ (fun v => Fin.elim0 v)
  have hs' : TreeCode.program (s.rename (m := 1) Fin.elim0) = TreeCode.program s :=
    TreeCode.program_rename_same s _ (fun v => Fin.elim0 v)
  apply Eval.syntaxTag
  apply Eval.node
  · simpa only [hr'] using hr
  · apply Eval.invoke _ (programChainProgram_executes ps (.app (s.rename Fin.elim0) (.var 0)))
    refine .node hp (.syntaxTag (.node ?_ (.literal _ _)))
    simpa only [hs'] using hs

def checkedPairParserBody : TreeExpr 7 :=
  bindOption (.invoke programParser (.node .leaf (.var 5)))
    (bindOption (.invoke programParser (.node .leaf (.var 4)))
      (bindOption (.invoke projectionListParser (.node .leaf (.var 3)))
        (.letE (checkedPairSource (.var 2) (.var 1) (.var 0))
          (bindOption (.invoke normalizationParser (.node .leaf (.node (.literal (TreeCode.nat 1))
            (.node (.var 0) (.node .leaf (.var 4))))))
            (some (.node (.var 4) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 0))))))))))

def checkedPairParser : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (.branch (.var 0) .leaf checkedPairParserBody))

theorem checkedPairParser_executes (input : QuotedTree) :
    Eval checkedPairParser (fun _ => input) checkedPairParser
      (TreeCode.optional TreeCode.executableCheckedPair (TreeCode.getCheckedPair input)) := by
  cases input with
  | leaf => exact .branchLeaf (.var _ _) (.leaf _)
  | node rawr tail =>
    apply Eval.branchNode (.var _ _)
    cases tail with
    | leaf => exact .branchLeaf (.var _ _) (.leaf _)
    | node raws tail =>
      apply Eval.branchNode (.var _ _)
      cases tail with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node rawps rawh =>
        apply Eval.branchNode (.var _ _)
        have hr := programParser_executes 0 rawr
        rw [TreeCode.parsedProgram_correct] at hr
        cases er : TreeCode.getProgram 0 rawr with
        | none =>
          simp only [er, TreeCode.optional] at hr
          simp only [TreeCode.getCheckedPair, er, Option.bind_eq_bind, Option.bind_none, TreeCode.optional]
          exact .bindOption_none (.invoke (.node (.leaf _) (.var _ 5)) hr)
        | some r =>
          simp only [er, TreeCode.optional] at hr
          simp only [TreeCode.getCheckedPair, er, Option.bind_eq_bind, Option.bind_some]
          apply Eval.bindOption_some (.invoke (.node (.leaf _) (.var _ 5)) hr)
          have hs := programParser_executes 0 raws
          rw [TreeCode.parsedProgram_correct] at hs
          cases es : TreeCode.getProgram 0 raws with
          | none =>
            simp only [es, TreeCode.optional] at hs
            simp only [Option.bind_none, TreeCode.optional]
            exact .bindOption_none (.invoke (.node (.leaf _) (.var _ 4)) hs)
          | some s =>
            simp only [es, TreeCode.optional] at hs
            simp only [Option.bind_some]
            apply Eval.bindOption_some (.invoke (.node (.leaf _) (.var _ 4)) hs)
            have hp := projectionListParser_executes .leaf rawps
            cases ep : TreeCode.getList TreeCode.getProjection rawps with
            | none =>
              simp only [ep, TreeCode.optional] at hp
              simp only [Option.bind_none, TreeCode.optional]
              exact .bindOption_none (.invoke (.node (.leaf _) (.var _ 3)) hp)
            | some ps =>
              simp only [ep, TreeCode.optional] at hp
              simp only [Option.bind_some]
              apply Eval.bindOption_some (.invoke (.node (.leaf _) (.var _ 3)) hp)
              apply Eval.letE (Eval.checkedPairSource (.var _ 2) (.var _ 1) (.var _ 0))
              have hh := normalizationParser_executes (TreeCode.checkedPairSource r s ps) [] rawh
              cases eh : TreeCode.getNormalization (TreeCode.checkedPairSource r s ps) [] rawh with
              | none =>
                simp only [eh, TreeCode.optional] at hh
                change Eval _ _ _ (TreeCode.optional TreeCode.executableCheckedPair
                  ((TreeCode.getNormalization (TreeCode.checkedPairSource r s ps) [] rawh).bind
                    (fun h => Option.some ⟨r, s, ps, h⟩)))
                rw [eh]
                apply Eval.bindOption_none
                apply Eval.invoke _ hh
                exact .node (.leaf _) (.node (.literal _ _) (.node (.var _ 0) (.node (.leaf _) (.var _ 4))))
              | some h =>
                simp only [eh, TreeCode.optional] at hh
                change Eval _ _ _ (TreeCode.optional TreeCode.executableCheckedPair
                  ((TreeCode.getNormalization (TreeCode.checkedPairSource r s ps) [] rawh).bind
                    (fun h => Option.some ⟨r, s, ps, h⟩)))
                rw [eh]
                refine Eval.bindOption_some (mark := .leaf) (x := TreeCode.executableNormalization h) ?_ ?_
                · apply Eval.invoke _ hh
                  exact .node (.leaf _) (.node (.literal _ _) (.node (.var _ 0) (.node (.leaf _) (.var _ 4))))
                · exact .node (.leaf _) (.node (.var _ 4) (.node (.var _ 3) (.node (.var _ 2) (.node (.var _ 1) (.var _ 0)))))

end Hstar.TreeExpr
