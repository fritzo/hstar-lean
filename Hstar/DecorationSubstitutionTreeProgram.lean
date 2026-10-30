module

public import Hstar.DecorationRenamingTreeProgram

/-! # Lazy capture-avoiding substitution of checked decorations

A substitution is one replacement plus any number of binder lifts. The
quoted object shares the replacement rather than shifting it eagerly under
every binder. A variable lookup performs the required verified renaming.
-/

@[expose] public section

namespace Hstar

inductive DecorationSubstitution : {n m : Nat} → (Fin n → CutProgram m) → (Fin n → CutProgram m) → Type where
  | zero {n : Nat} {x y : CutProgram n} (d : CutDecoration x y) :
      DecorationSubstitution (Fin.cases x (fun v => .var v)) (Fin.cases y (fun v => .var v))
  | lift {n m : Nat} {σ τ : Fin n → CutProgram m} (s : DecorationSubstitution σ τ) :
      DecorationSubstitution (CutProgram.liftSub σ) (CutProgram.liftSub τ)

def DecorationSubstitution.entry {n m : Nat} {σ τ : Fin n → CutProgram m} (s : DecorationSubstitution σ τ) :
    (v : Fin n) → CutDecoration (σ v) (τ v) :=
  match s with
  | .zero d => Fin.cases d (fun v => .var v)
  | .lift s => Fin.cases (.var 0) (fun v => (s.entry v).rename Fin.succ)

namespace TreeCode

def decorationSubstitution {n m : Nat} {σ τ : Fin n → CutProgram m} : DecorationSubstitution σ τ → QuotedTree
  | .zero d => tag 0 (executableDecoration d)
  | .lift s => tag 1 (decorationSubstitution s)

end TreeCode

namespace TreeExpr

def decorationSubstitutionEntryProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .branch (.var 2) (.var 0) (syntaxTag 0 (.var 0))),
     (TreeCode.nat 1, .branch (.var 2) (.literal (TreeCode.tag 0))
       (.invoke decorationRenamingProgram (.node (.literal (TreeCode.indexRenaming (.succ .identity)))
         (.recur (.node (.var 2) (.var 0))))))]))

theorem decorationSubstitutionEntryProgram_executes {n m : Nat} {σ τ : Fin n → CutProgram m}
    (s : DecorationSubstitution σ τ) (v : Fin n) :
    Eval decorationSubstitutionEntryProgram (fun _ => .node (TreeCode.decorationSubstitution s) (TreeCode.nat v.val))
      decorationSubstitutionEntryProgram (TreeCode.executableDecoration (s.entry v)) := by
  induction s with
  | zero d =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    cases v using Fin.cases with
    | zero => exact .branchLeaf (.var _ _) (.var _ _)
    | succ v => exact .branchNode (.var _ _) (.syntaxTag (.var _ 0))
  | lift s ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    cases v using Fin.cases with
    | zero => exact .branchLeaf (.var _ _) (.literal _ _)
    | succ v => exact .branchNode (.var _ _) (.invoke
        (.node (.literal _ _) (.recur (.node (.var _ 2) (.var _ 0)) (ih v)))
        (decorationRenamingProgram_executes (s.entry v) (.succ .identity) Fin.succ (fun _ => rfl)))

def decorationSubstitutionProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .invoke decorationSubstitutionEntryProgram (.node (.var 3) (.var 0))),
     (TreeCode.nat 1, .var 2), (TreeCode.nat 2, .var 2),
     (TreeCode.nat 3, decorationRenameBinary 3), (TreeCode.nat 4, decorationRenameBinary 4),
     (TreeCode.nat 5, syntaxTag 5 (.recur (.node (syntaxTag 1 (.var 3)) (.var 0)))),
     (TreeCode.nat 6, syntaxTag 6 (.recur (.node (.var 3) (.var 0)))),
     (TreeCode.nat 7, decorationRenameProjection 7), (TreeCode.nat 8, decorationRenameProjection 8)]))

theorem decorationSubstitutionProgram_executes {n m : Nat} {σ τ : Fin n → CutProgram m}
    (s : DecorationSubstitution σ τ) {t u : CutProgram n} (d : CutDecoration t u) :
    Eval decorationSubstitutionProgram (fun _ => .node (TreeCode.decorationSubstitution s) (TreeCode.executableDecoration d))
      decorationSubstitutionProgram (TreeCode.executableDecoration (d.subst σ τ s.entry)) :=
  match d with
  | .var v => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .invoke (.node (.var _ 3) (.var _ 0)) (decorationSubstitutionEntryProgram_executes s v)
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 2)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 2)
  | .app f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node
      (.recur (.node (.var _ 5) (.var _ 1)) (decorationSubstitutionProgram_executes s f))
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationSubstitutionProgram_executes s x))))
  | .join f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node
      (.recur (.node (.var _ 5) (.var _ 1)) (decorationSubstitutionProgram_executes s f))
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationSubstitutionProgram_executes s x))))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .syntaxTag (.recur (.node (.syntaxTag (.var _ 3)) (.var _ 0)) (decorationSubstitutionProgram_executes s.lift b))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .syntaxTag (.recur (.node (.var _ 3) (.var _ 0)) (decorationSubstitutionProgram_executes s b))
  | .cut p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node (.var _ 1)
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationSubstitutionProgram_executes s b))))
  | .mask p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node (.var _ 1)
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationSubstitutionProgram_executes s b))))

theorem decorationBetaProgram_executes {n : Nat} {b c : CutProgram (n + 1)} {x y : CutProgram n}
    (db : CutDecoration b c) (dx : CutDecoration x y) :
    Eval decorationSubstitutionProgram
      (fun _ => .node (TreeCode.tag 0 (TreeCode.executableDecoration dx)) (TreeCode.executableDecoration db))
      decorationSubstitutionProgram (TreeCode.executableDecoration (db.substZero dx)) :=
  decorationSubstitutionProgram_executes (.zero dx) db

end TreeExpr
end Hstar
