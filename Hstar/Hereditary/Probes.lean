module

public import Hstar.Polynomial.Casts
import Hstar.ArgumentMasks
public import Mathlib.Logic.Equiv.Fin.Basic
public import Hstar.ScopedExpr
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-!
# Exact pairs with finite forwarding probes

A probe stack starts with distinct markers, followed by a clock and two
selectors. The selectors choose a marker environment and inspect the
result tag. A marker of rank n+1 checks its arguments using rank n probes.
Exactness follows by induction on the sum of two ranks.
-/

@[expose] public section

namespace Hstar.Hereditary.Forwarding

open Observation (Behavior)
open Observation.Behavior

structure Layout where
  width : Nat
  worlds : Nat

abbrev Layout.Label (p : Layout) := Option (Fin p.worlds × Fin p.width)

def Layout.labelIndex (p : Layout) : p.Label → Fin (p.worlds * p.width + 1)
  | none => 0
  | some a => (finProdFinEquiv a).succ

theorem labelIndex_injective (p : Layout) : Function.Injective p.labelIndex := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (Fin.succ_ne_zero _ h.symm)
  · simp [Layout.labelIndex] at h
  · exact congrArg some (finProdFinEquiv.injective (Fin.succ_inj.mp h))

def selectTerm {n : Nat} (i : Fin n) : Term := (Expr.var i : Expr (Fin n)).abstractAll

theorem select_apply {n : Nat} (i : Fin n) (env : Fin n → Behavior) :
    applyList (Algebra.denote (selectTerm i)) (List.ofFn env).reverse = env i :=
  Expr.abstractAll_apply (.var i) env

def call {m n : Nat} (f : Expr (Fin n)) (xs : Fin m → Expr (Fin n)) : Expr (Fin n) :=
  (List.ofFn xs).reverse.foldl Expr.app f

theorem eval_call {m n : Nat} (f : Expr (Fin n)) (xs : Fin m → Expr (Fin n)) (env : Fin n → Behavior) :
    Algebra.eval env (call f xs) =
      applyList (Algebra.eval env f) (List.ofFn (fun i => Algebra.eval env (xs i))).reverse := by
  rw [call, Expr.eval_foldl_app, List.map_reverse, List.map_ofFn]
  rfl

def joinExpr {n : Nat} (xs : List (Expr (Fin n))) : Expr (Fin n) :=
  xs.foldr (fun x y => .app (.app (.const .j) x) y) (.const .bottom)

theorem eval_joinExpr {n : Nat} (xs : List (Expr (Fin n))) (env : Fin n → Behavior) :
    Algebra.eval env (joinExpr xs) = (xs.map (Algebra.eval env)).foldr (· ⊔ ·) ⊥ := by
  induction xs with
  | nil => exact denote_bottom
  | cons a xs ih =>
    change app (app (Algebra.denote .j) (Algebra.eval env a)) (Algebra.eval env (joinExpr xs)) = _
    rw [Observation.Behavior.j_apply, ih]
    rfl

theorem le_foldJoin {x : Behavior} {xs : List Behavior} (h : x ∈ xs) :
    x ≤ xs.foldr (· ⊔ ·) ⊥ := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem foldJoin_le {z : Behavior} {xs : List Behavior} (h : ∀ x ∈ xs, x ≤ z) :
    xs.foldr (· ⊔ ·) ⊥ ≤ z := by
  induction xs with
  | nil => exact _root_.bot_le
  | cons a xs ih => exact sup_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

def modeCase {p : Layout} (target : p.Label) (i : Fin (p.worlds * p.width + 1)) : Expr (Fin 2) :=
  match target with
  | none => if i = 0 then .var 0 else .const .top
  | some label => if i = p.labelIndex (some label) then .const .bottom else .const .top

def modeTerm {p : Layout} (target : p.Label) : Term := (call (.var 1) (modeCase target)).abstractAll

def answer {p : Layout} (target tag : p.Label) (x : Behavior) : Behavior :=
  match target with
  | none => if tag = none then x else ⊤
  | some a => if tag = some a then ⊥ else ⊤

theorem mode_apply {p : Layout} (target tag : p.Label) (x : Behavior) :
    app (app (Algebra.denote (modeTerm target)) (Algebra.denote (selectTerm (p.labelIndex tag)))) x =
      answer target tag x := by
  let env : Fin 2 → Behavior := Fin.cases x (Fin.cases (Algebra.denote (selectTerm (p.labelIndex tag))) Fin.elim0)
  have he := Expr.abstractAll_apply (call (.var 1) (modeCase target)) env
  change app (app (Algebra.denote (modeTerm target)) (Algebra.denote (selectTerm (p.labelIndex tag)))) x =
    Algebra.eval env (call (.var 1) (modeCase target)) at he
  rw [he, eval_call]
  change applyList (Algebra.denote (selectTerm (p.labelIndex tag))) _ = _
  rw [select_apply]
  cases target with
  | none =>
    cases tag <;> simp [modeCase, Layout.labelIndex, answer, Algebra.eval, env, denote_top]
  | some a =>
    by_cases h : tag = some a
    · simp [modeCase, h, answer, Algebra.eval, denote_bottom]
    · have hn : p.labelIndex tag ≠ p.labelIndex (some a) := fun he => h (labelIndex_injective p he)
      simp [modeCase, hn, h, answer, Algebra.eval, denote_top]

abbrev Layout.Table (p : Layout) := Fin p.worlds → Fin p.width → Term

def packetBody {p : Layout} (guard : p.Table) (tag : p.Label) : Expr (Fin (p.width + 3)) :=
  let field i := Expr.var (Fin.succ (Fin.succ (Fin.castSucc i)))
  let payload := Expr.var (Fin.succ (Fin.succ (Fin.last p.width)))
  let code := Expr.const (selectTerm (p.labelIndex tag))
  let check w := joinExpr ((List.finRange p.width).map (fun i => .app (.const (guard w i)) (field i)))
  .app (.app (.const .j) (.app (.app (.var 0) code) payload)) (call (.var 1) check)

def packetTerm {p : Layout} (guard : p.Table) (tag : p.Label) : Term :=
  let delayed := Expr.app (.const (Polynomial.constantTerm (2 * p.width + 1)))
    (packetBody guard tag).bindFin.bindFin
  Term.join delayed.abstractAll
    (.app .k (.app (Polynomial.constantTerm (2 * p.width)) .div))

def packet {p : Layout} (guard : p.Table) (tag : p.Label) (x : Behavior) : Behavior :=
  app (Algebra.denote (packetTerm guard tag)) x

def clockStack (n : Nat) : List Behavior :=
  List.replicate n ⊤ ++ [⊥] ++ List.replicate n ⊤

def clockTerms (n : Nat) : List Term :=
  List.replicate n .top ++ [.bottom] ++ List.replicate n .top

theorem denote_clockTerms (n : Nat) :
    (clockTerms n).map (Algebra.denote : Term → Behavior) = clockStack n := by
  simp [clockTerms, clockStack, denote_top, denote_bottom]

def stack {p : Layout} (fields : Fin p.width → Behavior) (w : Fin p.worlds)
    (target : p.Label) : List Behavior :=
  (List.ofFn fields).reverse ++ clockStack p.width ++
    [Algebra.denote (selectTerm w), Algebra.denote (modeTerm target)]

def guardValue {p : Layout} (guard : p.Table) (w : Fin p.worlds)
    (fields : Fin p.width → Behavior) : Behavior :=
  ((List.finRange p.width).map (fun i => app (Algebra.denote (guard w i)) (fields i))).foldr (· ⊔ ·) ⊥

theorem guardValue_le {p : Layout} (guard : p.Table) (w : Fin p.worlds)
    (fields : Fin p.width → Behavior) (z : Behavior)
    (h : ∀ i, app (Algebra.denote (guard w i)) (fields i) ≤ z) : guardValue guard w fields ≤ z := by
  apply foldJoin_le
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact h i

theorem guardValue_ge {p : Layout} (guard : p.Table) (w : Fin p.worlds)
    (fields : Fin p.width → Behavior) (i : Fin p.width) :
    app (Algebra.denote (guard w i)) (fields i) ≤ guardValue guard w fields :=
  le_foldJoin (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem packet_clock_le {p : Layout} (guard : p.Table) (tag : p.Label) (x : Behavior) :
    Polynomial.constant (2 * p.width) div ≤ packet guard tag x := by
  unfold packet packetTerm
  change Polynomial.constant (2 * p.width) div ≤ app (app (app (Algebra.denote .j) _)
    (app (Algebra.denote .k) (app (Algebra.denote (Polynomial.constantTerm _)) (Algebra.denote .div)))) x
  rw [Observation.Behavior.j_apply, sup_app, k_apply, Polynomial.constantTerm_apply, denote_div]
  exact le_sup_right

theorem packet_apply {p : Layout} (guard : p.Table) (tag target : p.Label) (x : Behavior)
    (fields : Fin p.width → Behavior) (w : Fin p.worlds) :
    applyList (packet guard tag x) (stack fields w target) =
      answer target tag x ⊔ guardValue guard w fields := by
  let delay := Expr.app (.const (Polynomial.constantTerm (2 * p.width + 1)))
    (packetBody guard tag).bindFin.bindFin
  have he := Expr.abstractAll_apply delay (Fin.snoc fields x)
  rw [reverse_ofFn_snoc, applyList] at he
  change applyList (app (Algebra.denote delay.abstractAll) x) (List.ofFn fields).reverse =
    app (Algebra.denote (Polynomial.constantTerm (2 * p.width + 1)))
      (Algebra.eval (Fin.snoc fields x) (packetBody guard tag).bindFin.bindFin) at he
  have hclock : (clockStack p.width).length = 2 * p.width + 1 := by
    simp [clockStack]; omega
  have hz : applyList (Polynomial.constant (2 * p.width) div) (stack fields w target) = ⊥ := by
    have hs : stack fields w target =
        ((List.ofFn fields).reverse ++ List.replicate p.width ⊤) ++
          ⊥ :: (List.replicate p.width ⊤ ++ [Algebra.denote (selectTerm w), Algebra.denote (modeTerm target)]) := by
      simp [stack, clockStack, List.append_assoc]
    rw [hs, Polynomial.apply_constant_prefix _ _ _ _ (by simp; omega), applyList, div_bot, applyList_bot]
  change applyList (app (app (app (Algebra.denote .j) (Algebra.denote delay.abstractAll))
    (app (Algebra.denote .k) (app (Algebra.denote (Polynomial.constantTerm _)) (Algebra.denote .div)))) x) _ = _
  rw [Observation.Behavior.j_apply, sup_app, k_apply, Polynomial.constantTerm_apply, denote_div,
    applyList_sup, hz, sup_bot_eq]
  rw [stack, applyList_append, applyList_append, he, Polynomial.constantTerm_apply]
  have hd := Polynomial.apply_constant_prefix (2 * p.width + 1)
    (Algebra.eval (Fin.snoc fields x) (packetBody guard tag).bindFin.bindFin) (clockStack p.width)
    [Algebra.denote (selectTerm w), Algebra.denote (modeTerm target)] hclock
  rw [applyList_append] at hd
  rw [hd]
  simp only [applyList, Expr.eval_bindFin_apply, packetBody, Algebra.eval, Fin.cases_zero,
    Fin.cases_succ, Fin.snoc_last, eval_call, eval_joinExpr,
    List.map_map, Function.comp_def, Fin.snoc_castSucc]
  change app (app (Algebra.denote .j)
      (app (app (Algebra.denote (modeTerm target)) (Algebra.denote (selectTerm (p.labelIndex tag)))) x))
      (applyList (Algebra.denote (selectTerm w)) (List.ofFn (fun u => guardValue guard u fields)).reverse)
    = _
  rw [mode_apply, select_apply, Observation.Behavior.j_apply]

def stackTerms {p : Layout} (fields : Fin p.width → Term) (w : Fin p.worlds)
    (target : p.Label) : List Term :=
  (List.ofFn fields).reverse ++ clockTerms p.width ++ [selectTerm w, modeTerm target]

theorem denote_stackTerms {p : Layout} (fields : Fin p.width → Term) (w : Fin p.worlds)
    (target : p.Label) :
    (stackTerms fields w target).map (Algebra.denote : Term → Behavior) =
      stack (fun i => Algebra.denote (fields i)) w target := by
  simp [stackTerms, stack, List.map_reverse, List.map_ofFn, denote_clockTerms, Function.comp_def]

def evaluate (args : List Term) : Expr (Fin 1) :=
  (args.map Expr.const).foldl Expr.app (.var 0)

def testTerm {p : Layout} (fields : Fin p.worlds → Fin p.width → Term) (target : p.Label) : Term :=
  Expr.closeFin (joinExpr ((List.finRange p.worlds).map
    (fun w => evaluate (stackTerms (fields w) w target)))).bindFin

def test {p : Layout} (fields : Fin p.worlds → Fin p.width → Term) (target : p.Label)
    (x : Behavior) : Behavior := app (Algebra.denote (testTerm fields target)) x

theorem test_apply {p : Layout} (fields : Fin p.worlds → Fin p.width → Term) (target : p.Label)
    (x : Behavior) :
    test fields target x = ((List.finRange p.worlds).map (fun w =>
      applyList x (stack (fun i => Algebra.denote (fields w i)) w target))).foldr (· ⊔ ·) ⊥ := by
  simp only [test, testTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply, eval_joinExpr,
    List.map_map, Function.comp_def, evaluate, Expr.eval_foldl_app, Algebra.eval,
    Fin.cases_zero, denote_stackTerms]

theorem test_lower {p : Layout} (fields : Fin p.worlds → Fin p.width → Term) (target : p.Label)
    (x : Behavior) (w : Fin p.worlds) :
    applyList x (stack (fun i => Algebra.denote (fields w i)) w target) ≤ test fields target x := by
  rw [test_apply]
  exact le_foldJoin (List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩)

theorem test_upper {p : Layout} (fields : Fin p.worlds → Fin p.width → Term) (target : p.Label)
    (x z : Behavior)
    (h : ∀ w, applyList x (stack (fun i => Algebra.denote (fields w i)) w target) ≤ z) :
    test fields target x ≤ z := by
  rw [test_apply]
  apply foldJoin_le
  intro y hy
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
  exact h w

def markerFrom {p : Layout} (guard : p.Table) (w : Fin p.worlds) (i : Fin p.width) : Term :=
  .app (packetTerm guard (some (w, i))) .bottom

def guards (p : Layout) : Nat → p.Table
  | 0 => fun _ _ => .bottom
  | n + 1 => fun w i => testTerm (markerFrom (guards p n)) (some (w, i))

def markerTerm (p : Layout) (rank : Nat) : p.Table := markerFrom (guards p rank)

def marker (p : Layout) (rank : Nat) (w : Fin p.worlds) (i : Fin p.width) : Behavior :=
  Algebra.denote (markerTerm p rank w i)

def probeStack {p : Layout} (rank : Nat) (w : Fin p.worlds) (target : p.Label) : List Behavior :=
  stack (marker p rank w) w target

def observe {p : Layout} (rank : Nat) (target : p.Label) (x : Behavior) : Behavior :=
  test (markerTerm p rank) target x

theorem observe_lower {p : Layout} (rank : Nat) (target : p.Label) (x : Behavior)
    (w : Fin p.worlds) : applyList x (probeStack rank w target) ≤ observe rank target x :=
  test_lower _ _ _ _

theorem observe_upper {p : Layout} (rank : Nat) (target : p.Label) (x z : Behavior)
    (h : ∀ w, applyList x (probeStack rank w target) ≤ z) : observe rank target x ≤ z :=
  test_upper _ _ _ _ h

theorem marker_eq (p : Layout) (rank : Nat) (w : Fin p.worlds) (i : Fin p.width) :
    marker p rank w i = packet (guards p rank) (some (w, i)) ⊥ := by
  change app (Algebra.denote (packetTerm (guards p rank) (some (w, i)))) (Algebra.denote .bottom) = _
  rw [denote_bottom]
  rfl

theorem check_marker {p : Layout} (a b : Nat) (w : Fin p.worlds) (i : Fin p.width) :
    observe a (some (w, i)) (marker p b w i) = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply observe_upper
  intro u
  rw [probeStack, marker_eq p b w i, packet_apply]
  simp only [answer, ↓reduceIte, bot_sup_eq]
  apply guardValue_le
  intro j
  cases b with
  | zero => change app (Algebra.denote .bottom) _ ≤ _; rw [denote_bottom, bot_apply]
  | succ b =>
    change observe b (some (u, j)) (marker p a u j) ≤ ⊥
    rw [check_marker b a u j]
termination_by a + b

def retract {p : Layout} (rank : Nat) : Behavior := Algebra.denote (testTerm (markerTerm p rank) none)

theorem retract_apply {p : Layout} (rank : Nat) (x : Behavior) :
    app (retract (p := p) rank) x = observe (p := p) rank none x := rfl

def sectionMap {p : Layout} (rank : Nat) : Behavior := Algebra.denote (packetTerm (guards p (rank + 1)) none)

theorem cancel {p : Layout} (hw : 0 < p.worlds) (rank : Nat) (x : Behavior) :
    app (retract (p := p) rank) (app (sectionMap (p := p) rank) x) = x := by
  change observe rank none (packet (guards p (rank + 1)) none x) = x
  have he (w : Fin p.worlds) :
      applyList (packet (guards p (rank + 1)) none x) (probeStack rank w none) = x := by
    rw [probeStack, packet_apply]
    simp only [answer, ↓reduceIte]
    apply le_antisymm ?_ le_sup_left
    refine sup_le le_rfl ((guardValue_le _ _ _ ⊥ fun i => ?_).trans _root_.bot_le)
    change observe rank (some (w, i)) (marker p rank w i) ≤ ⊥
    rw [check_marker]
  apply le_antisymm (observe_upper _ _ _ _ (fun w => (he w).le))
  exact (he ⟨0, hw⟩).ge.trans (observe_lower _ _ _ ⟨0, hw⟩)

/-- The retraction and section form an admissible pair. Callers with a concrete layout
should use this lemma: unifying `cancel` against `Algebra.admissible_iff` there unfolds
the large compiled terms and costs seconds. -/
theorem admissible_retract_sectionMap {p : Layout} (hw : 0 < p.worlds) (rank : Nat) :
    Algebra.Admissible (retract (p := p) rank) (sectionMap (p := p) rank) :=
  (Algebra.admissible_iff _ _).mpr (fun x => (cancel hw rank x).le)

end Hstar.Hereditary.Forwarding
