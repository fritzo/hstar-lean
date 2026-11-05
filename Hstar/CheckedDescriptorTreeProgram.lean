module

public import Hstar.CheckedPairTreeProgram
public import Hstar.EtaCompareTreeProgram
public import Hstar.BohmWeightTreeProgram
public import Hstar.NormalizationExecutionTreeProgram
public import Hstar.QuotedPairDescriptor

/-! # The complete finite admission program for A -/

@[expose] public section

namespace Hstar.TreeExpr

def compositeNormal {n : Nat} (projection source : TreeExpr n) : TreeExpr n :=
  syntaxTag 3 (normalCut projection (.invoke projectionNormalizerProgram
    (.node (.literal (TreeCode.nat 2)) (.node projection (.node .leaf source)))))

theorem Eval.compositeNormal {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {projection source : TreeExpr n} {p : EtaProjection} {b : Bohm 1}
    (hp : Eval program env projection (TreeCode.projection p)) (hb : Eval program env source (TreeCode.bohm b)) :
    Eval program env (TreeExpr.compositeNormal projection source)
      (TreeCode.bohm (.lam (p.normalizer.cut (p.normalizer.maskVar 0 b)) : Bohm 0)) := by
  apply Eval.syntaxTag
  apply Eval.normalCut hp
  exact .invoke (.node (.literal _ _) (.node hp (.node (.leaf _) hb))) (projectionMaskProgram_executes p 0 b)

def compareIdentity {n : Nat} (source : TreeExpr n) : TreeExpr n :=
  .invoke etaCompareProgram (.node (.literal (TreeCode.nat 2))
    (.node (.invoke bohmWeightProgram (.node .leaf source)) source))

theorem Eval.compareIdentity {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {source : TreeExpr n} {b : Bohm 0} (hb : Eval program env source (TreeCode.bohm b)) :
    Eval program env (TreeExpr.compareIdentity source) (TreeFunction.boolean (identityCompare b.weight b)) :=
  .invoke (.node (.literal _ _) (.node (.invoke (.node (.leaf _) hb) (bohmWeightProgram_executes b)) hb))
    (identityCompareProgram_executes b.weight b)

def pairAdmissionProgram : TreeExpr 1 :=
  .letE (.invoke projectionChainProgram (left (right (right (.var 0)))))
    (.letE (.invoke normalizationExecutionProgram (.node (.literal (TreeCode.nat 0))
      (.node (right (right (right (right (.var 1))))) (.node (left (right (right (right (.var 1))))) .leaf))))
      (.letE (compositeNormal (.var 1) (.var 0)) (compareIdentity (.var 0))))

theorem pairAdmissionProgram_executes (c : CheckedPair) :
    Eval pairAdmissionProgram (fun _ => TreeCode.executableCheckedPair c) pairAdmissionProgram
      (TreeFunction.boolean c.admissible) := by
  apply Eval.letE (.invoke (.first (.second (.second (.var _ 0)))) (projectionChainProgram_executes c.chain))
  apply Eval.letE
    (Eval.invoke (.node (.literal _ _) (.node (.second (.second (.second (.second (.var _ 1)))))
      (.node (.first (.second (.second (.second (.var _ 1))))) (.leaf _)))) (normalizationProgram_executes c.certificate))
  exact .letE (.compositeNormal (.var _ 1) (.var _ 0)) (.compareIdentity (.var _ 0))

def pairOutputProgram : TreeExpr 1 :=
  .letE (.invoke projectionChainProgram (left (right (right (.var 0)))))
    (.node (left (.var 1)) (.node (left (right (.var 1))) (syntaxTag 3 (.node (.var 0) (.var 0)))))

theorem pairOutputProgram_executes (c : CheckedPair) :
    Eval pairOutputProgram (fun _ => TreeCode.executableCheckedPair c) pairOutputProgram
      (TreeCode.pairDescriptor c.retraction c.section_ c.mask) :=
  .letE (.invoke (.first (.second (.second (.var _ 0)))) (projectionChainProgram_executes c.chain))
    (.node (.first (.var _ 1)) (.node (.first (.second (.var _ 1))) (.syntaxTag (.node (.var _ 0) (.var _ 0)))))

def checkedDescriptorProgram : TreeExpr 1 :=
  bindOption (.invoke checkedPairParser (.var 0))
    (choose (.invoke pairAdmissionProgram (.var 0)) (.invoke pairOutputProgram (.var 0)) .leaf)

theorem checkedDescriptorProgram_executes (input : QuotedTree) :
    Eval checkedDescriptorProgram (fun _ => input) checkedDescriptorProgram (TreeCode.checkedDescriptor input) := by
  have hp := checkedPairParser_executes input
  unfold TreeCode.checkedDescriptor
  cases hc : TreeCode.getCheckedPair input with
  | none =>
    rw [hc] at hp
    exact .bindOption_none (.invoke (.var _ 0) hp)
  | some c =>
    rw [hc] at hp
    apply Eval.bindOption_some (.invoke (.var _ 0) hp)
    dsimp only []
    have ha := pairAdmissionProgram_executes c
    cases he : c.admissible with
    | false =>
      rw [he] at ha
      exact .choose_false (.invoke (.var _ 0) ha) (.leaf _)
    | true =>
      rw [he] at ha
      exact .choose_true (.invoke (.var _ 0) ha) (.invoke (.var _ 0) (pairOutputProgram_executes c))

end Hstar.TreeExpr

namespace Hstar.TreeFunction

def checkedDescriptor : TreeFunction TreeCode.checkedDescriptor :=
  ⟨TreeExpr.checkedDescriptorProgram, TreeExpr.checkedDescriptorProgram_executes⟩

end Hstar.TreeFunction
