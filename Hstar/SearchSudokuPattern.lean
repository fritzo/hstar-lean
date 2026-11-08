module

public import Hstar.TypedSearchOccurrences

/-!
# Compositional pruning for the actual Sudoku peer-check encoding

`different left right rest` is `left case₁ … case₉ rest`, where case `i`
selects BOT or identity by applying `right` to nine cases. Thus `rest` is
argument ten. Both cell contracts take nine additive arguments and return
an additive function. A certified chooser observes continuations only at
such cells. `Schedule` composes these two path rules across any finite
nesting of choices and peer checks; pruning follows from `pathTest` alone.
-/

@[expose] public section

namespace Hstar.SearchSudoku

open Observation (Behavior)
open Observation.Behavior
open BindingExpr (arrowsOver selector feedOver)

/-- The contract of a case result, applied to the unrestricted continuation. -/
def caseType : BindingType := .hom .any .any

/-- All nine arguments and the selected result satisfy `caseType`. -/
def digitType : BindingType := arrowsOver 9 caseType caseType

def identity {n : Nat} : BindingExpr n := .lam (.var 0)

theorem identity_checked {n : Nat} (Γ : Fin n → BindingType) :
    (identity : BindingExpr n).check Γ caseType = true := by
  simp [identity, caseType, BindingExpr.check, BindingExpr.additiveInΓ]

def caseInput {n : Nat} (i j : Fin 9) : BindingExpr n :=
  if i = j then .bot else identity

def peerCase {n : Nat} (right : BindingExpr n) (i : Fin 9) : BindingExpr n :=
  feedOver caseType caseType right (List.ofFn (caseInput i))

def differentHead {n : Nat} (left right : BindingExpr n) : BindingExpr n :=
  feedOver caseType caseType left (List.ofFn (peerCase right))

def different {n : Nat} (left right rest : BindingExpr n) : BindingExpr n :=
  .app .any .any (differentHead left right) rest

theorem peerCase_checked {n : Nat} (Γ : Fin n → BindingType)
    (right : BindingExpr n) (hr : right.check Γ digitType = true) (i : Fin 9) :
    (peerCase right i).check Γ caseType = true := by
  apply BindingExpr.feedOver_checked
  · simpa only [List.length_ofFn, digitType] using hr
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    by_cases h : i = j
    · simp only [caseInput, ite_eq_left h, caseType, BindingExpr.check]
    · simpa only [caseInput, ite_eq_right h] using identity_checked Γ

theorem differentHead_checked {n : Nat} (Γ : Fin n → BindingType)
    (left right : BindingExpr n) (hl : left.check Γ digitType = true)
    (hr : right.check Γ digitType = true) :
    (differentHead left right).check Γ caseType = true := by
  apply BindingExpr.feedOver_checked
  · simpa only [List.length_ofFn, digitType] using hl
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact peerCase_checked Γ right hr i

private theorem identity_denote {n : Nat} (env : Fin n → Behavior) :
    (identity : BindingExpr n).erase.denote env = Algebra.denote .identity := by
  apply ext
  intro x
  rw [Observation.Behavior.identity_apply]
  exact LambdaKappa.denote_lam_apply env (.var 0) x

/-- Exact execution of the actual inequality check on two concrete digits. -/
theorem different_digits {n : Nat} (env : Fin n → Behavior)
    (i j : Fin 9) (rest : BindingExpr n) :
    (different (selector 9 i) (selector 9 j) rest).erase.denote env =
      if i = j then ⊥ else rest.erase.denote env := by
  change app ((differentHead (selector 9 i) (selector 9 j)).erase.denote env)
    (rest.erase.denote env) = _
  rw [differentHead, BindingExpr.feedOver_denote, List.map_ofFn, BindingExpr.selector_applyList]
  change app ((peerCase (selector 9 j) i).erase.denote env) (rest.erase.denote env) = _
  rw [peerCase, BindingExpr.feedOver_denote, List.map_ofFn, BindingExpr.selector_applyList]
  change app ((caseInput i j).erase.denote env) (rest.erase.denote env) = _
  by_cases h : i = j
  · simp only [caseInput, ite_eq_left h]
    change app (Algebra.denote .bottom) _ = _
    rw [denote_bottom, bot_apply]
  · simp only [caseInput, ite_eq_right h, identity_denote, Observation.Behavior.identity_apply]

def chooser {n : Nat} (d : Fin 9) (ds : List (Fin 9)) : ObserverExpr n :=
  .choose (selector 9 d) (ds.map (selector 9))

theorem chooser_checked {n : Nat} (Γ : Fin n → BindingType)
    (d : Fin 9) (ds : List (Fin 9)) : (chooser d ds : ObserverExpr n).check Γ digitType = true := by
  apply ObserverExpr.choose_checked
  · exact BindingExpr.selector_checked_over Γ 9 d caseType
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact BindingExpr.selector_checked_over Γ 9 i caseType

theorem chooser_observes {n : Nat} (Γ : Fin n → BindingType) (result : BindingType)
    (d : Fin 9) (ds : List (Fin 9)) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) :
    Observes digitType result ((chooser d ds : ObserverExpr n).erase.denote env) :=
  (chooser d ds).check_sound Γ digitType (chooser_checked Γ d ds) env he result

def digitTerm (d : Fin 9) : Term := (selector 9 d : BindingExpr 0).erase.compile

theorem digitTerm_applyList (d : Fin 9) (xs : Fin 9 → Behavior) :
    applyList (Algebra.denote (digitTerm d)) (List.ofFn xs) = xs d := by
  rw [digitTerm, LambdaKappa.denote_compile]
  exact BindingExpr.selector_applyList Fin.elim0 9 d xs

def chooseTerm (d : Fin 9) (ds : List (Fin 9)) : Term :=
  (chooser d ds : ObserverExpr 0).erase.compile

theorem chooseTerm_apply (d : Fin 9) (ds : List (Fin 9)) (g : Behavior) :
    app (Algebra.denote (chooseTerm d ds)) g =
      ds.foldl (fun acc i => acc ⊔ app g (Algebra.denote (digitTerm i)))
        (app g (Algebra.denote (digitTerm d))) := by
  rw [chooseTerm, LambdaKappa.denote_compile, chooser, ObserverExpr.choose_apply]
  simp only [List.foldl_map, digitTerm, LambdaKappa.denote_compile]

/-- All scoped occurrences denote the same closed chooser implementation. -/
theorem chooser_denote {n : Nat} (d : Fin 9) (ds : List (Fin 9)) (env : Fin n → Behavior) :
    (chooser d ds : ObserverExpr n).erase.denote env = Algebra.denote (chooseTerm d ds) := by
  apply ext
  intro g
  rw [chooser, ObserverExpr.choose_apply, chooseTerm_apply]
  simp only [List.foldl_map, digitTerm, LambdaKappa.denote_compile,
    BindingExpr.selector_denote_eq env Fin.elim0]

def differentPath {n m : Nat} (left right : BindingExpr n) (c : TypedOccurrence n m) :
    TypedOccurrence n m := .appRight .any .any (differentHead left right) c

theorem differentPath_checked {n m : Nat} (Γ : Fin n → BindingType)
    (left right : BindingExpr n) (c : TypedOccurrence n m)
    (hl : left.check Γ digitType = true) (hr : right.check Γ digitType = true)
    (hc : c.pathTest Γ = true) : (differentPath left right c).pathTest Γ = true :=
  Bool.and_eq_true_iff.mpr ⟨differentHead_checked Γ left right hl hr, hc⟩

def choosePath {n m : Nat} (d : Fin 9) (ds : List (Fin 9))
    (c : TypedOccurrence (n + 1) m) : TypedOccurrence n m := .observe digitType (chooser d ds) c

theorem choosePath_checked {n m : Nat} (Γ : Fin n → BindingType)
    (d : Fin 9) (ds : List (Fin 9)) (c : TypedOccurrence (n + 1) m)
    (hc : c.pathTest (Fin.cases digitType Γ) = true) :
    (choosePath d ds c).pathTest Γ = true :=
  Bool.and_eq_true_iff.mpr ⟨chooser_checked Γ d ds, hc⟩

/-- A peer may be a previously bound cell or a given concrete digit. -/
inductive CellRef (n : Nat) where
  | var : Fin n → CellRef n
  | digit : Fin 9 → CellRef n

def CellRef.expr {n : Nat} : CellRef n → BindingExpr n
  | .var v => .var v
  | .digit d => selector 9 d

def cellTypes (n : Nat) : Fin n → BindingType := fun _ => digitType

theorem CellRef.checked {n : Nat} (v : CellRef n) : v.expr.check (cellTypes n) digitType = true := by
  cases v with
  | var i => exact BindingExpr.var_checked (cellTypes n) i
  | digit d => exact BindingExpr.selector_checked_over (cellTypes n) 9 d caseType

/-- Arbitrary nesting of the actual continuation and peer-check path forms. -/
inductive Schedule : Nat → Nat → Type where
  | hole {n : Nat} : Schedule n n
  | choose {n m : Nat} : Fin 9 → List (Fin 9) → Schedule (n + 1) m → Schedule n m
  | different {n m : Nat} : CellRef n → CellRef n → Schedule n m → Schedule n m
  | appLeft {n m : Nat} : Schedule n m → BindingExpr n → Schedule n m

def Schedule.path {n m : Nat} : Schedule n m → TypedOccurrence n m
  | .hole => .hole
  | .choose d ds c => choosePath d ds c.path
  | .different left right c => differentPath left.expr right.expr c.path
  | .appLeft c arg => .appLeft c.path arg

theorem Schedule.path_checked {n m : Nat} (s : Schedule n m) :
    s.path.pathTest (cellTypes n) = true := by
  induction s with
  | hole => rfl
  | @choose n m d ds c ih =>
    apply choosePath_checked
    have he : Fin.cases digitType (cellTypes n) = cellTypes (n + 1) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]
    exact ih
  | different left right c ih => exact differentPath_checked _ _ _ _ left.checked right.checked ih
  | appLeft c arg ih => exact ih

/-- No per-root choice unfolding: acceptance of the compositional path
certificate alone supplies pruning for every nonempty finite branch family. -/
theorem Schedule.compile_prune_finite {m : Nat} (s : Schedule 0 m)
    (p : LambdaKappa m) (ps : List (LambdaKappa m)) :
    (Algebra.denote (s.path.erase.fill (ps.foldl .join p)).compile : Behavior) =
      ps.foldl (fun acc q => acc ⊔ Algebra.denote (s.path.erase.fill q).compile)
        (Algebra.denote (s.path.erase.fill p).compile) := by
  apply s.path.compile_prune_finite
  have he : Fin.elim0 = cellTypes 0 := by funext i; exact Fin.elim0 i
  rw [he]
  exact s.path_checked

/-- The full nine-digit chooser at three nested cells, with comparisons
before and after an inner continuation binder. -/
def threeCells (continuation : BindingExpr 3) : Schedule 0 3 :=
  .choose 0 ((List.finRange 8).map Fin.succ) (.choose 0 ((List.finRange 8).map Fin.succ)
    (.different (.var 0) (.var 1) (.choose 0 ((List.finRange 8).map Fin.succ)
      (.different (.var 0) (.var 1) (.different (.var 0) (.var 2)
        (.appLeft .hole continuation))))))

theorem threeCells_path_checked (continuation : BindingExpr 3) :
    (threeCells continuation).path.pathTest Fin.elim0 = true := by
  have he : Fin.elim0 = cellTypes 0 := by funext i; exact Fin.elim0 i
  rw [he]
  exact (threeCells continuation).path_checked

end Hstar.SearchSudoku
