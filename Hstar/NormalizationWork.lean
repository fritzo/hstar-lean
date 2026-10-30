module

public import Hstar.ExecutableNormalizationCode

/-! # Finite work items for projected certificate execution

A projected beta/drop/arrow step branches structurally over its outer
projection. Each leaf resumes one strictly smaller normalization certificate.
Work items retain exactly the checked constructor operands used by that step.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def projectedNormalTree {n : Nat} : EtaProjection → (EtaProjection → EtaProjection → Bohm n) → Bohm n
  | .bot, _ => .bot
  | .identity, resolve => resolve .identity .identity
  | .join a b, resolve => .join (projectedNormalTree a resolve) (projectedNormalTree b resolve)
  | .arrow a b, resolve => resolve a b

theorem NormalValue.projectedApplication_tree {n : Nat} (p : EtaProjection)
    (f x : (Fin n → Behavior) → Behavior) (rest : (Fin n → Behavior) → List Behavior)
    (resolve : ∀ a b : EtaProjection, NormalValue (fun env => Observation.Behavior.applyList
      (Observation.Behavior.app b.denote
        (Observation.Behavior.app (f env) (Observation.Behavior.app a.denote (x env)))) (rest env))) :
    (NormalValue.projectedApplication p f x rest resolve).tree =
      projectedNormalTree p (fun a b => (resolve a b).tree) := by
  induction p with
  | bot => rfl
  | identity => rfl
  | join a b ha hb => exact congrArg₂ Bohm.join ha hb
  | arrow a b => rfl

inductive NormalizationWork : Nat → Type where
  | beta {n : Nat} {body : CutProgram (n + 1)} {x : CutProgram n} {args : List (CutProgram n)}
      (h : CutNormalization (body.substZero x) args)
      {newBody : CutProgram (n + 1)} {newX : CutProgram n} {rest : List (CutProgram n)}
      (db : CutDecoration body newBody) (dx : CutDecoration x newX) (ds : CutDecorations args rest) : NormalizationWork n
  | drop {n : Nat} {body : CutProgram n} {args : List (CutProgram n)} (h : CutNormalization body args)
      {newBody : CutProgram n} {rest : List (CutProgram n)}
      (db : CutDecoration body newBody) (ds : CutDecorations args rest) : NormalizationWork n
  | arrow {n : Nat} (chain : List EtaProjection) (codomain : EtaProjection)
      {f x : CutProgram n} {args : List (CutProgram n)}
      (h : CutNormalization (.cut codomain (.app f (CutProgram.chain chain x))) args)
      {newF newX : CutProgram n} {rest : List (CutProgram n)}
      (df : CutDecoration f newF) (dx : CutDecoration x newX) (ds : CutDecorations args rest) : NormalizationWork n

def NormalizationWork.resolveTree {n : Nat} : NormalizationWork n → EtaProjection → EtaProjection → Bohm n
  | .beta h db dx ds, a, b => (h.decorate _ _ (.mask b (db.substZero (.mask a dx))) ds).tree
  | .drop h db ds, _, b => (h.decorate _ _ (.mask b db) ds).tree
  | .arrow chain codomain h df dx ds, a, b =>
    (h.decorate _ _ (.mask b (.cut codomain (.app df (CutDecoration.chain chain (.mask a dx))))) ds).tree

namespace TreeCode

def normalizationWork {n : Nat} : NormalizationWork n → QuotedTree
  | .beta h db dx ds => tag 0 (.node (executableNormalization h) (.node (executableDecoration db)
      (.node (executableDecoration dx) (executableDecorations ds))))
  | .drop h db ds => tag 1 (.node (executableNormalization h) (.node (executableDecoration db) (executableDecorations ds)))
  | .arrow chain codomain h df dx ds => tag 2 (.node (executableNormalization h)
      (.node (list projection chain) (.node (projection codomain) (.node (executableDecoration df)
        (.node (executableDecoration dx) (executableDecorations ds))))))

end TreeCode
end Hstar
