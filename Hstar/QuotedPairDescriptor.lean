module

public import Hstar.QuotedProgramEvaluation
public import Hstar.CheckedPair
public import Hstar.QuotedTreeEnumeration
public import Hstar.TreeFunctions

/-! # Compact pair descriptors and their finite SKJ interpreter

Validated pairs can be returned as closed de Bruijn/kappa programs and one
finite projection. Direct interpretation avoids generating bracket-abstracted
SKJ syntax at runtime. The final theorem isolates realization of the checked
descriptor function as the remaining implementation obligation.
-/

@[expose] public section

namespace Hstar

namespace Term

def quotedClosedProgram : Term := Expr.closeFin (Expr.bindFin
  (.app (.app (.const .quotedProgram) (.var 0)) (.const .bottom)))

end Term

namespace Observation.Behavior

theorem quotedClosedProgram_correct (t : CutProgram 0) :
    app (Algebra.denote .quotedClosedProgram) (quoteTree (TreeCode.program t)) = t.denote Fin.elim0 := by
  rw [Term.quotedClosedProgram, Expr.denote_closeFin, Expr.eval_bindFin_apply]
  change app (app (Algebra.denote .quotedProgram) (quoteTree (TreeCode.program t))) (Algebra.denote .bottom) = _
  rw [denote_quotedProgram]
  exact quotedProgram_correct t Fin.elim0 _ (fun v => Fin.elim0 v)

end Observation.Behavior

namespace Expr

def pairDescriptorBody : Expr (Fin 1) :=
  let p : Expr (Fin 5) := .app (.const .quotedProjection) (.var 0)
  let r : Expr (Fin 5) := .app (.const .quotedClosedProgram) (.var 3)
  let s : Expr (Fin 5) := .app (.const .quotedClosedProgram) (.var 1)
  treeCase (.var 0) (.const .bottom) (treeCase (.var 0) (.const .bottom)
    (.app (.app (.const .pair) (.app p r)) (.app p s)))

end Expr

namespace Term

def quotedPairDescriptor : Term := Expr.pairDescriptorBody.bindFin.closeFin

end Term

namespace TreeCode

def pairDescriptor (r s : CutProgram 0) (p : EtaProjection) : QuotedTree :=
  .node (program r) (.node (program s) (projection p))

def checkedDescriptor (input : QuotedTree) : QuotedTree :=
  match getCheckedPair input with
  | none => .leaf
  | some c => if c.admissible then pairDescriptor c.retraction c.section_ c.mask else .leaf

end TreeCode

namespace Observation.Behavior

theorem quotedPairDescriptor_leaf :
    app (Algebra.denote .quotedPairDescriptor) (quoteTree .leaf) = ⊥ := by
  rw [Term.quotedPairDescriptor, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.pairDescriptorBody]
  rw [Expr.eval_treeCase_leaf _ _ _ _ rfl]
  exact denote_bottom

theorem quotedPairDescriptor_correct (r s : CutProgram 0) (p : EtaProjection) :
    app (Algebra.denote .quotedPairDescriptor) (quoteTree (TreeCode.pairDescriptor r s p)) =
      Algebra.pair (app p.denote (r.denote Fin.elim0)) (app p.denote (s.denote Fin.elim0)) := by
  rw [Term.quotedPairDescriptor, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.pairDescriptorBody]
  rw [Expr.eval_treeCase_node _ _ _ _ (TreeCode.program r)
    (.node (TreeCode.program s) (TreeCode.projection p)) rfl]
  rw [Expr.eval_treeCase_node _ _ _ _ (TreeCode.program s) (TreeCode.projection p) rfl]
  change Algebra.pair
    (app (app (Algebra.denote .quotedProjection) (quoteTree (TreeCode.projection p)))
      (app (Algebra.denote .quotedClosedProgram) (quoteTree (TreeCode.program r))))
    (app (app (Algebra.denote .quotedProjection) (quoteTree (TreeCode.projection p)))
      (app (Algebra.denote .quotedClosedProgram) (quoteTree (TreeCode.program s)))) = _
  rw [denote_quotedProjection, quotedProjection_correct, quotedClosedProgram_correct, quotedClosedProgram_correct]

theorem quotedPairDescriptor_checked (input : QuotedTree) :
    app (Algebra.denote .quotedPairDescriptor) (quoteTree (TreeCode.checkedDescriptor input)) =
      (Algebra.denote (TreeCode.checkedTerm input) : Behavior) := by
  unfold TreeCode.checkedDescriptor TreeCode.checkedTerm
  cases hc : TreeCode.getCheckedPair input with
  | none => rw [quotedPairDescriptor_leaf, denote_bottom]
  | some c =>
    cases ha : c.admissible with
    | false => simp only [ha, Bool.false_eq_true, ↓reduceIte, quotedPairDescriptor_leaf, denote_bottom]
    | true => simp only [ha, ↓reduceIte, quotedPairDescriptor_correct, c.denote_term]

end Observation.Behavior

namespace Observation.Completion

theorem A_eq_sSup_checkedDescriptors :
    A = sSup {c | ∃ input : QuotedTree,
      c = embed (Behavior.app (Algebra.denote .quotedPairDescriptor) (Behavior.quoteTree (TreeCode.checkedDescriptor input)))} := by
  simp_rw [Behavior.quotedPairDescriptor_checked]
  exact A_eq_sSup_checkedTrees

/-- Exact denotation of the finite enumeration/interpreter assembly. -/
theorem quotedCheckedDescriptor_eq_A (checker : Term)
    (h : ∀ input : QuotedTree, Behavior.app (Algebra.denote checker) (Behavior.quoteTree input) =
      Behavior.quoteTree (TreeCode.checkedDescriptor input)) :
    embed (Algebra.denote (.app .quotedTrees (.comp .quotedPairDescriptor checker))) = A := by
  let callback : Term := .comp .quotedPairDescriptor checker
  change embed (Behavior.app (Algebra.denote .quotedTrees) (Algebra.denote callback)) = A
  rw [Behavior.denote_quotedTrees, embed_quotedTrees_callback, A_eq_sSup_checkedDescriptors]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro input
  rw [show (Algebra.denote callback : Behavior) = Algebra.comp (Algebra.denote .quotedPairDescriptor) (Algebra.denote checker) from rfl,
    Behavior.comp_apply, h input]

/-- A concrete finite implementation of the admission algorithm completes A.
No arbitrary host-function representability premise is used elsewhere. -/
theorem ADefinable_of_checkedDescriptor (checker : Term)
    (h : ∀ input : QuotedTree, Behavior.app (Algebra.denote checker) (Behavior.quoteTree input) =
      Behavior.quoteTree (TreeCode.checkedDescriptor input)) : ADefinable :=
  ⟨_, quotedCheckedDescriptor_eq_A checker h⟩

theorem ADefinable_of_checkedDescriptor_program (h : TreeFunction TreeCode.checkedDescriptor) : ADefinable :=
  ADefinable_of_checkedDescriptor _ h.realizes

end Observation.Completion
end Hstar
