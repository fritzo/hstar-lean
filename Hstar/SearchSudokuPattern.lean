module

public import Hstar.TypedSearchOccurrences

/-!
# A checked nine-digit choose/cell pruning pattern

Digits are the nine projections, each certified at all nine argument
positions. A cell receives eight arbitrary peer probes and then a `rest`
argument. `chooseTerm` is finite syntax for `λu. ⋁d∈D u d`, with a
nonempty finite candidate list `D`. The pruning theorem retains the same
selected cell throughout each branch, including copies in both payloads.
This proves the encoding pattern, not annotation inference or coverage of
an external Sudoku program.
-/

@[expose] public section

namespace Hstar.SearchSudoku

open Observation (Behavior)
open Observation.Behavior
open BindingExpr (arrows selector feed)

def digitType : BindingType := arrows 9 .any

def cellContext (peers : List (BindingExpr 1)) : TypedOccurrence 1 1 :=
  .appRight .any .any (feed (.hom .any .any) (.var 0) peers) .hole

def cellEnvType : Fin 1 → BindingType := Fin.cases digitType Fin.elim0

theorem cell_path_checked (peers : List (BindingExpr 1)) (h : peers.length = 8) :
    (cellContext peers).pathTest cellEnvType = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨BindingExpr.feed_checked cellEnvType (.hom .any .any) (.var 0) peers ?_, rfl⟩
  rw [h]
  decide

def boundCell (peers : List (BindingExpr 1)) (d : Fin 9) : TypedOccurrence 0 1 :=
  .bind digitType (selector 9 d) (cellContext peers)

theorem boundCell_checked (peers : List (BindingExpr 1)) (h : peers.length = 8) (d : Fin 9) :
    (boundCell peers d).pathTest Fin.elim0 = true :=
  Bool.and_eq_true_iff.mpr
    ⟨BindingExpr.selector_checked Fin.elim0 9 d, cell_path_checked peers h⟩

def digitTerm (d : Fin 9) : Term := (selector 9 d : BindingExpr 0).erase.compile

theorem digitTerm_applyList (d : Fin 9) (xs : Fin 9 → Behavior) :
    applyList (Algebra.denote (digitTerm d)) (List.ofFn xs) = xs d := by
  rw [digitTerm, LambdaKappa.denote_compile]
  exact BindingExpr.selector_applyList Fin.elim0 9 d xs

def cellContinuation (peers : List (BindingExpr 1)) (rest : LambdaKappa 1) : Behavior :=
  Algebra.denote (LambdaKappa.lam ((cellContext peers).erase.fill rest)).compile

theorem cell_continuation_pruning (peers : List (BindingExpr 1)) (h : peers.length = 8)
    (d : Fin 9) (p q : LambdaKappa 1) :
    app (cellContinuation peers (.join p q)) (Algebra.denote (digitTerm d)) =
      app (cellContinuation peers p) (Algebra.denote (digitTerm d)) ⊔
      app (cellContinuation peers q) (Algebra.denote (digitTerm d)) := by
  simp only [cellContinuation, digitTerm, LambdaKappa.denote_compile,
    LambdaKappa.denote_lam_apply]
  have hd := (selector 9 d : BindingExpr 0).check_sound Fin.elim0 digitType
    (BindingExpr.selector_checked Fin.elim0 9 d) Fin.elim0 (fun v => Fin.elim0 v)
  exact (cellContext peers).prune_join cellEnvType (cell_path_checked peers h)
    (Fin.cases _ Fin.elim0) (fun v => Fin.cases hd (fun i => Fin.elim0 i) v) p q

def choosePart (d : Fin 9) : Expr (Option Empty) :=
  .app (.var none) (.const (digitTerm d))

def chooseBody (d : Fin 9) (ds : List (Fin 9)) : Expr (Option Empty) :=
  ds.foldl (fun body i => .app (.app (.const .j) body) (choosePart i)) (choosePart d)

/-- Actual finite S/K/J syntax for a nonempty domain of digit choices. -/
def chooseTerm (d : Fin 9) (ds : List (Fin 9)) : Term :=
  (chooseBody d ds).abstract.close

private theorem chooseFold_eval (ds : List (Fin 9)) (body : Expr (Option Empty)) (u : Behavior) :
    Algebra.eval (Algebra.extend Empty.elim u)
      (ds.foldl (fun body i => .app (.app (.const .j) body) (choosePart i)) body) =
      ds.foldl (fun acc i => acc ⊔ app u (Algebra.denote (digitTerm i)))
        (Algebra.eval (Algebra.extend Empty.elim u) body) := by
  induction ds generalizing body with
  | nil => rfl
  | cons d ds ih =>
    change Algebra.eval _ (ds.foldl _ (.app (.app (.const .j) body) (choosePart d))) = _
    rw [ih]
    rfl

theorem chooseTerm_apply (d : Fin 9) (ds : List (Fin 9)) (u : Behavior) :
    app (Algebra.denote (chooseTerm d ds)) u =
      ds.foldl (fun acc i => acc ⊔ app u (Algebra.denote (digitTerm i)))
        (app u (Algebra.denote (digitTerm d))) := by
  change Algebra.app (Algebra.denote (chooseTerm d ds)) u = _
  rw [chooseTerm, Algebra.closed_abstract_apply, chooseBody, chooseFold_eval]
  rfl

private theorem fold_sup_distrib (ds : List (Fin 9)) (f g : Fin 9 → Behavior)
    (a b : Behavior) :
    ds.foldl (fun acc i => acc ⊔ (f i ⊔ g i)) (a ⊔ b) =
      ds.foldl (fun acc i => acc ⊔ f i) a ⊔ ds.foldl (fun acc i => acc ⊔ g i) b := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    change ds.foldl _ ((a ⊔ b) ⊔ (f d ⊔ g d)) = _
    rw [sup_sup_sup_comm, ih]
    rfl

/-- Exact pruning of `rest` through the typed variable head `cell`,
its eight fixed peer arguments, the binding, and the outer choice. -/
theorem choose_cell_pruning (peers : List (BindingExpr 1)) (h : peers.length = 8)
    (d : Fin 9) (ds : List (Fin 9)) (p q : LambdaKappa 1) :
    app (Algebra.denote (chooseTerm d ds)) (cellContinuation peers (.join p q)) =
      app (Algebra.denote (chooseTerm d ds)) (cellContinuation peers p) ⊔
      app (Algebra.denote (chooseTerm d ds)) (cellContinuation peers q) := by
  simp only [chooseTerm_apply, cell_continuation_pruning peers h]
  exact fold_sup_distrib ds _ _ _ _

end Hstar.SearchSudoku
