module

public import Hstar.TreeParserBuilders
public import Hstar.ExecutableDecorationCode
public import Hstar.TreeDecorationCode
public import Hstar.TreeDispatch
public import Hstar.TreeOptionProgram
import Hstar.ProjectionTreeProgram

/-!
# Recursive checking of projection-executableDecoration trees

Runtime source and target data are tree codes. The recursive measure is the
certificate tree, independent of either declared program's size.
-/

@[expose] public section

namespace Hstar

namespace TreeCode

def acceptTag (k : Nat) (payload : QuotedTree := .leaf) : QuotedTree := .node .leaf (tag k payload)

def guardTags (k : Nat) (source target value : QuotedTree) : QuotedTree :=
  if source.hasTag k then if target.hasTag k then value else .leaf else .leaf

def decorationTable (source target b3 b4 b5 b6 b7 b8 : QuotedTree) : List (QuotedTree × QuotedTree) :=
  [(nat 0, guardTags 0 source target (if source == target then acceptTag 0 source.second else .leaf)),
   (nat 1, guardTags 1 source target (acceptTag 1)),
   (nat 2, guardTags 2 source target (acceptTag 2)),
   (nat 3, guardTags 3 source target b3),
   (nat 4, guardTags 4 source target b4),
   (nat 5, guardTags 5 source target b5),
   (nat 6, guardTags 6 source target b6),
   (nat 7, guardTags 7 source target
     (if source.second.first == target.second.first then b7 else .leaf)),
   (nat 8, if target.hasTag 7 then b8 else .leaf)]

def parsedDecoration (source target : QuotedTree) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node key payload =>
    let binary : QuotedTree × QuotedTree := match payload with
      | .leaf => (.leaf, .leaf)
      | .node a b =>
        let x := parsedDecoration source.second.first target.second.first a
        let y := parsedDecoration source.second.second target.second.second b
        (mergeOptions 3 x y, mergeOptions 4 x y)
    TreeExpr.dispatchValue key (decorationTable source target binary.1 binary.2
      (mapOption 5 (parsedDecoration source.second target.second payload))
      (mapOption 6 (parsedDecoration source.second target.second payload))
      (attachOption 7 source.second.first (parsedDecoration source.second.second target.second.second payload))
      (attachOption 8 target.second.first (parsedDecoration source target.second.second payload)))

private def programTag {n : Nat} : CutProgram n → Nat
  | .var _ => 0 | .bot => 1 | .top => 2 | .app _ _ => 3
  | .join _ _ => 4 | .lam _ => 5 | .kon _ => 6 | .cut _ _ => 7

private def programPayload {n : Nat} : CutProgram n → QuotedTree
  | .var v => nat v.val
  | .bot | .top => .leaf
  | .app f x | .join f x => .node (program f) (program x)
  | .lam b | .kon b => program b
  | .cut p b => .node (projection p) (program b)

private theorem first_node (a b : QuotedTree) : (QuotedTree.node a b).first = a := rfl
private theorem first_leaf : QuotedTree.leaf.first = .leaf := rfl
private theorem second_node (a b : QuotedTree) : (QuotedTree.node a b).second = b := rfl
private theorem second_leaf : QuotedTree.leaf.second = .leaf := rfl

private theorem first_program {n : Nat} (t : CutProgram n) :
    (program t).first = nat (programTag t) := by cases t <;> rfl

private theorem second_program {n : Nat} (t : CutProgram n) :
    (program t).second = programPayload t := by cases t <;> rfl

private theorem program_injective {n : Nat} : Function.Injective (@program n) := by
  intro a b h
  have he := congrArg (getProgram n) h
  simpa only [getProgram_program, Option.some.injEq] using he

private theorem nat_injective : Function.Injective nat := by
  intro a b h
  have he := congrArg getNat h
  simpa only [getNat_nat, Option.some.injEq] using he

private theorem projection_injective : Function.Injective projection := by
  intro a b h
  have he := congrArg getProjection h
  simpa only [getProjection_projection, Option.some.injEq] using he

private theorem mapOption_leaf (k : Nat) : mapOption k .leaf = .leaf := rfl

private theorem attachOption_leaf (k : Nat) (head : QuotedTree) : attachOption k head .leaf = .leaf := rfl

private theorem optional_none {α : Type} (encode : α → QuotedTree) :
    optional encode none = .leaf := rfl

private theorem optional_some {α : Type} (encode : α → QuotedTree) (a : α) :
    optional encode (some a) = .node .leaf (encode a) := rfl

private theorem getDecoration_leaf {n : Nat} (t u : CutProgram n) :
    getDecoration t u .leaf = none := by rw [getDecoration]

private theorem optional_map {α β : Type} (encode : β → QuotedTree) (f : α → β) (o : Option α) :
    optional encode (o.map f) = optional (fun x => encode (f x)) o := by
  cases o <;> rfl

private theorem mapOption_optional {α : Type} (k : Nat) (encode : α → QuotedTree) (o : Option α) :
    mapOption k (optional encode o) = optional (fun x => tag k (encode x)) o := by
  cases o <;> rfl

private theorem attachOption_optional {α : Type} (k : Nat) (head : QuotedTree) (encode : α → QuotedTree) (o : Option α) :
    attachOption k head (optional encode o) = optional (fun x => tag k (.node head (encode x))) o := by
  cases o <;> rfl

private theorem mergeOptions_decoration_app {n : Nat} {f g x y : CutProgram n}
    (a : Option (CutDecoration f g)) (b : Option (CutDecoration x y)) :
    mergeOptions 3 (optional executableDecoration a) (optional executableDecoration b) =
      optional executableDecoration (do return CutDecoration.app (← a) (← b)) := by
  cases a <;> cases b <;> rfl

private theorem mergeOptions_decoration_join {n : Nat} {f g x y : CutProgram n}
    (a : Option (CutDecoration f g)) (b : Option (CutDecoration x y)) :
    mergeOptions 4 (optional executableDecoration a) (optional executableDecoration b) =
      optional executableDecoration (do return CutDecoration.join (← a) (← b)) := by
  cases a <;> cases b <;> rfl

private theorem nat_beq_nat (j k : Nat) : (nat j == nat k) = (j == k) := by
  by_cases h : j = k
  · subst h; simp
  · simp [h, nat_injective.eq_iff]

private theorem hasTag_program {n : Nat} (k : Nat) (t : CutProgram n) :
    (program t).hasTag k = true ↔ programTag t = k := by
  rw [QuotedTree.hasTag, first_program, beq_iff_eq, nat_injective.eq_iff]

private theorem guardTags_program {n : Nat} (k : Nat) (s t : CutProgram n) (value : QuotedTree) :
    guardTags k (program s) (program t) value =
      if programTag s = k ∧ programTag t = k then value else .leaf := by
  unfold guardTags
  by_cases hs : programTag s = k <;> by_cases ht : programTag t = k <;>
    simp [hasTag_program, hs, ht]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem parsedDecoration_correct {n : Nat} (source target : CutProgram n) (input : QuotedTree) :
    parsedDecoration (program source) (program target) input =
      optional executableDecoration (getDecoration source target input) :=
  match input with
  | .leaf => by rw [getDecoration]; rfl
  | .node key payload => by
    rw [parsedDecoration.eq_def, getDecoration.eq_def]
    dsimp only []
    cases hn : getNat key with
    | none =>
      have hne (j : Nat) : key ≠ nat j := by
        intro he
        rw [he, getNat_nat] at hn
        contradiction
      simp [hn, decorationTable, TreeExpr.dispatchValue, hne, optional]
    | some j =>
      have he := getNat_code hn
      subst key
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
        -- Select this tag's table entry once, before splitting constructors.
        simp only [getNat_nat, decorationTable, TreeExpr.dispatchValue, nat_beq_nat, List.foldr,
          Nat.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
        cases payload <;> cases source <;> cases target
        -- Mismatched constructor tags reject on both sides; close them cheaply.
        all_goals try (rw [guardTags_program, ite_eq_right_of_eq_false]; rfl; simp [programTag]; done)
        all_goals try
          simp [getNat_nat, decorationTable, TreeExpr.dispatchValue, guardTags,
            getNat, QuotedTree.hasTag, first_program, second_program, programTag, programPayload,
            first_node, first_leaf, second_node, second_leaf, tag, nat, program_injective.eq_iff,
            optional_none, optional_some, mapOption_leaf, attachOption_leaf, acceptTag, nat_injective.eq_iff, projection_injective.eq_iff,
            parsedDecoration_correct, attachOption_optional, mapOption_optional, optional_map, getDecoration_leaf, Fin.val_inj,
            executableDecoration, mergeOptions_decoration_app, mergeOptions_decoration_join]
        all_goals
          split <;> subst_vars <;> simp_all [optional_none, optional_some, executableDecoration, attachOption_optional, mapOption_optional, optional_map, tag, nat]
      | j + 9 =>
        simp [getNat_nat, decorationTable, TreeExpr.dispatchValue, nat, optional]

end TreeCode

namespace TreeExpr

def guardTags {n : Nat} (k : Nat) (source target body : TreeExpr n) : TreeExpr n :=
  guardTag k source (guardTag k target body)

theorem Eval.guardTags {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {source target body : TreeExpr n} {x y value : QuotedTree}
    (hs : Eval program env source x) (ht : Eval program env target y) (hb : Eval program env body value) :
    Eval program env (TreeExpr.guardTags k source target body) (TreeCode.guardTags k x y value) :=
  .guardTag hs (.guardTag ht hb)

def decorationBinary {n : Nat} (k : Nat) (source target payload : TreeExpr n) : TreeExpr n :=
  let s := source.rename (fun i => i.succ.succ)
  let t := target.rename (fun i => i.succ.succ)
  .branch payload .leaf (taggedPairOptions k
    (.recur (triple (left (right s)) (left (right t)) (.var 1)))
    (.recur (triple (right (right s)) (right (right t)) (.var 0))))

def decorationParser : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 0) .leaf
      (.branch (.var 0) .leaf
        (dispatch (.var 1)
          [(TreeCode.nat 0, guardTags 0 (.var 5) (.var 3)
              (guardEqual (.var 5) (.var 3) (some (.node (.literal (TreeCode.nat 0)) (right (.var 5)))))),
           (TreeCode.nat 1, guardTags 1 (.var 5) (.var 3) (.literal (TreeCode.acceptTag 1))),
           (TreeCode.nat 2, guardTags 2 (.var 5) (.var 3) (.literal (TreeCode.acceptTag 2))),
           (TreeCode.nat 3, guardTags 3 (.var 5) (.var 3) (decorationBinary 3 (.var 5) (.var 3) (.var 0))),
           (TreeCode.nat 4, guardTags 4 (.var 5) (.var 3) (decorationBinary 4 (.var 5) (.var 3) (.var 0))),
           (TreeCode.nat 5, guardTags 5 (.var 5) (.var 3)
              (taggedOption 5 (.recur (triple (right (.var 5)) (right (.var 3)) (.var 0))))),
           (TreeCode.nat 6, guardTags 6 (.var 5) (.var 3)
              (taggedOption 6 (.recur (triple (right (.var 5)) (right (.var 3)) (.var 0))))),
           (TreeCode.nat 7, guardTags 7 (.var 5) (.var 3)
              (guardEqual (left (right (.var 5))) (left (right (.var 3)))
                (attachOption 7 (left (right (.var 5))) (.recur (triple (right (right (.var 5))) (right (right (.var 3))) (.var 0)))))),
           (TreeCode.nat 8, guardTag 7 (.var 3)
              (attachOption 8 (left (right (.var 3))) (.recur (triple (.var 5) (right (right (.var 3))) (.var 0)))))])))

theorem decorationParser_executes (source target input : QuotedTree) :
    Eval decorationParser (fun _ => .node source (.node target input)) decorationParser
      (TreeCode.parsedDecoration source target input) :=
  match input with
  | .leaf => .branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _)))
  | .node key payload => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [TreeCode.parsedDecoration.eq_def]
    dsimp only []
    apply Eval.dispatch (.var _ _) _ (.leaf _)
    refine .cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩
      (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil))))))))
    · exact .guardTags (.var _ _) (.var _ _) (.guardEqual (.var _ _) (.var _ _) (.node (.leaf _) (.node (.literal _ _) (.second (.var _ _)))))
    · exact .guardTags (.var _ _) (.var _ _) (.literal _ _)
    · exact .guardTags (.var _ _) (.var _ _) (.literal _ _)
    · apply Eval.guardTags (.var _ _) (.var _ _)
      cases payload with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node a b => exact .branchNode (.var _ _) (.taggedPairOptions_raw
          (.recur (.triple (.first (.second (.var _ _))) (.first (.second (.var _ _))) (.var _ _))
            (decorationParser_executes _ _ a))
          (.recur (.triple (.second (.second (.var _ _))) (.second (.second (.var _ _))) (.var _ _))
            (decorationParser_executes _ _ b)))
    · apply Eval.guardTags (.var _ _) (.var _ _)
      cases payload with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node a b => exact .branchNode (.var _ _) (.taggedPairOptions_raw
          (.recur (.triple (.first (.second (.var _ _))) (.first (.second (.var _ _))) (.var _ _))
            (decorationParser_executes _ _ a))
          (.recur (.triple (.second (.second (.var _ _))) (.second (.second (.var _ _))) (.var _ _))
            (decorationParser_executes _ _ b)))
    · exact .guardTags (.var _ _) (.var _ _) (.taggedOption
        (.recur (.triple (.second (.var _ _)) (.second (.var _ _)) (.var _ _))
          (decorationParser_executes _ _ payload)))
    · exact .guardTags (.var _ _) (.var _ _) (.taggedOption
        (.recur (.triple (.second (.var _ _)) (.second (.var _ _)) (.var _ _))
          (decorationParser_executes _ _ payload)))
    · exact .guardTags (.var _ _) (.var _ _)
        (.guardEqual (.first (.second (.var _ _))) (.first (.second (.var _ _)))
          (.attachOption (.first (.second (.var _ _))) (.recur (.triple (.second (.second (.var _ _)))
            (.second (.second (.var _ _))) (.var _ _)) (decorationParser_executes _ _ payload))))
    · exact .guardTag (.var _ _) (.attachOption (.first (.second (.var _ _)))
        (.recur (.triple (.var _ _) (.second (.second (.var _ _))) (.var _ _))
          (decorationParser_executes _ _ payload)))

end TreeExpr
end Hstar
