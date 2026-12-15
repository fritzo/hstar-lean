module

public import Hstar.TestableList
public import Hstar.Oracle.BohmSeparation
import Hstar.Oracle.Coupled

/-! # Shape-agnostic Huffman structural Scott codes

Defines an inductive `CodeShape` for arbitrary finite prefix trees over
`Unit`, `Bool`, `Maybe`, `Sum`, and binary `Prod` nodes, together with generic
structural cast (`CODE`), totality test (`test`, `TESTCODE`), evaluator (`eval`),
structural equality (`eqCode`), and enumerator (`enumCode`).
-/

@[expose] public noncomputable section

namespace Hstar.HuffmanCode

open Observation (Behavior Completion)
open Observation.Behavior TypeConstruction ClosedLambda TestingLogic TestingLogic.Testable
open Observation.Completion (embed embed_sup embed_bot_le app_embed embed_fixed iSup_app_embed)
open Oracle.BohmSeparation (LiteralBasis)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "ap" => Behavior.app

local macro "beta_step" : tactic =>
  `(tactic| simp only [lam1_apply, lam2_apply, lam3_apply, lam4_apply,
    Algebra.eval, eval_cst, Fin.cases_zero, Fin.cases_succ])

/-- A finite prefix-tree datatype shape over `Unit`, `Bool`, `Maybe`, `Sum`, binary `Prod`,
and finite literal bases. -/
inductive CodeShape where
  | unit (val : Behavior)
  | bin (op : Behavior)
  | bool (tVal fVal : Behavior)
  | maybe (noneVal : Behavior) (someShape : CodeShape)
  | sum (left right : CodeShape)
  | literal (n : Nat) (basis : LiteralBasis n)

/-- Syntax trees inhabited by a subshape `s` with recursive children at `root`. -/
inductive Val (root : CodeShape) : CodeShape → Type where
  | unit (v : Behavior) : Val root (.unit v)
  | bin (op : Behavior) (l r : Val root root) : Val root (.bin op)
  | boolT (tv fv : Behavior) : Val root (.bool tv fv)
  | boolF (tv fv : Behavior) : Val root (.bool tv fv)
  | none (v : Behavior) (r : CodeShape) : Val root (.maybe v r)
  | some (v : Behavior) {r : CodeShape} (x : Val root r) : Val root (.maybe v r)
  | inl {l r : CodeShape} (x : Val root l) : Val root (.sum l r)
  | inr {l r : CodeShape} (x : Val root r) : Val root (.sum l r)
  | literal {n : Nat} (basis : LiteralBasis n) (i : Fin n) : Val root (.literal n basis)

/-- Closed syntax trees for a `CodeShape`. -/
abbrev CodeTerm (root : CodeShape) := Val root root

/-- Structural Scott encoding of a `Val`. -/
def Val.code {root s : CodeShape} : Val root s → Behavior
  | .unit _ => I
  | .bin _ l r => Algebra.pair l.code r.code
  | .boolT _ _ => K
  | .boolF _ _ => F
  | .none _ _ => K
  | .some _ x => Behavior.inr x.code
  | .inl x => Behavior.inl x.code
  | .inr x => Behavior.inr x.code
  | .literal basis i => basis.testable.encode i

/-- Semantic denotation of a `Val` in `Observation.Behavior`. -/
def Val.denote {root s : CodeShape} : Val root s → Behavior
  | .unit v => v
  | .bin op l r => ap (ap op l.denote) r.denote
  | .boolT tv _ => tv
  | .boolF _ fv => fv
  | .none v _ => v
  | .some _ x => x.denote
  | .inl x => x.denote
  | .inr x => x.denote
  | .literal basis i => basis.testable.encode i

private theorem rawSemi_eq_of_isSemi {x : Behavior} (h : IsSemi x) : ap rawSemi x = x :=
  (rawSemi_fixed_iff x).mpr h

private theorem rawSemi_bot' : ap rawSemi ⊥ = ⊥ := rawSemi_eq_of_isSemi (.inl rfl)
private theorem rawSemi_top' : ap rawSemi TOP = TOP := rawSemi_eq_of_isSemi (.inr (.inr rfl))

/-! ## Generic cast functor and totality test -/

def sumMapProgram : Behavior :=
  lam3 (v0 ⋆ (cst (Algebra.denote .b) ⋆ cst (Algebra.denote .inl) ⋆ v2) ⋆
    (cst (Algebra.denote .b) ⋆ cst (Algebra.denote .inr) ⋆ v1))

theorem sumMapProgram_apply (a b : Behavior) :
    ap (ap sumMapProgram a) b = sumMap a b := by
  apply Behavior.ext; intro x
  rw [sumMap_apply]
  unfold sumMapProgram; beta

def sumTypeProgram : Behavior :=
  lam2 (cst (Algebra.denote .intersection) ⋆ cst sumCast ⋆ (cst sumMapProgram ⋆ v1 ⋆ v0))

theorem sumTypeProgram_apply (a b : Behavior) :
    ap (ap sumTypeProgram a) b = sumType a b := by
  rw [sumTypeProgram]; beta_step
  change ap (ap (Algebra.denote .intersection) sumCast) (ap (ap sumMapProgram a) b) = _
  rw [sumMapProgram_apply, sumType, intersection_apply]

def maybeTypeProgram : Behavior :=
  lam1 (cst (Algebra.denote .intersection) ⋆ cst maybeCast ⋆ (cst maybeMapProgram ⋆ v0))

theorem maybeTypeProgram_apply (a : Behavior) :
    ap maybeTypeProgram a = maybeType a := by
  rw [maybeTypeProgram]; beta_step
  change ap (ap (Algebra.denote .intersection) maybeCast) (ap maybeMapProgram a) = _
  rw [maybeType, intersection_apply]; rfl

/-- Pure combinator mapping a recursive cast `t` to the cast for subshape `s`. -/
def layerOf : CodeShape → Behavior
  | .unit _ => lam1 (cst unit.cast)
  | .bin _ => lam1 (cst prodTypeProgram ⋆ v0 ⋆ v0)
  | .bool _ _ => lam1 (cst bool.cast)
  | .maybe _ r => lam1 (cst maybeTypeProgram ⋆ (cst (layerOf r) ⋆ v0))
  | .sum l r => lam1 (cst sumTypeProgram ⋆ (cst (layerOf l) ⋆ v0) ⋆ (cst (layerOf r) ⋆ v0))
  | .literal _ basis => lam1 (cst basis.testable.cast)

theorem layerOf_unit (v t : Behavior) : ap (layerOf (.unit v)) t = unit.cast := by
  rw [layerOf]; beta_step

theorem layerOf_bin (op t : Behavior) : ap (layerOf (.bin op)) t = prodType t t := by
  rw [layerOf]; beta_step
  exact prodTypeProgram_apply t t

theorem layerOf_bool (tv fv t : Behavior) : ap (layerOf (.bool tv fv)) t = bool.cast := by
  rw [layerOf]; beta_step

theorem layerOf_maybe (nv : Behavior) (r : CodeShape) (t : Behavior) :
    ap (layerOf (.maybe nv r)) t = maybeType (ap (layerOf r) t) := by
  rw [layerOf]; beta_step
  exact maybeTypeProgram_apply _

theorem layerOf_sum (l r : CodeShape) (t : Behavior) :
    ap (layerOf (.sum l r)) t = sumType (ap (layerOf l) t) (ap (layerOf r) t) := by
  rw [layerOf]; beta_step
  exact sumTypeProgram_apply _ _

theorem layerOf_literal (n : Nat) (basis : LiteralBasis n) (t : Behavior) :
    ap (layerOf (.literal n basis)) t = basis.testable.cast := by
  rw [layerOf]; beta_step

theorem layerOf_isClosure (s : CodeShape) (t : Behavior) : IsClosure (ap (layerOf s) t) := by
  induction s with
  | unit _ => rw [layerOf_unit]; exact unit.isClosure
  | bin _ => rw [layerOf_bin, prodType]; exact closure_intersection _ _
  | bool _ _ => rw [layerOf_bool]; exact bool.isClosure
  | maybe _ _ => rw [layerOf_maybe, maybeType]; exact closure_intersection _ _
  | sum _ _ => rw [layerOf_sum, sumType]; exact closure_intersection _ _
  | literal _ basis => rw [layerOf_literal]; exact basis.testable.isClosure

def shape (root : CodeShape) : Behavior := closedFixedPoint (layerOf root)

theorem shape_closure (root : CodeShape) : IsClosure (shape root) :=
  isClosure_closedFixedPoint (layerOf root)

theorem shape_unfold (root : CodeShape) :
    shape root = ap (layerOf root) (shape root) :=
  closedFixedPoint_unfold_of_preserves (layerOf root) fun t _ => layerOf_isClosure root t

/-- Pure combinator mapping a recursive test `t` to the test for subshape `s`. -/
def visitOf : CodeShape → Behavior
  | .unit _ => lam1 (cst unit.test)
  | .bin _ => lam1 (cst prodTestProgram ⋆ v0 ⋆ v0)
  | .bool _ _ => lam1 (cst bool.test)
  | .maybe _ r => lam1 (cst branchTestProgram ⋆ cst I ⋆ (cst (visitOf r) ⋆ v0))
  | .sum l r => lam1 (cst branchTestProgram ⋆ (cst (visitOf l) ⋆ v0) ⋆ (cst (visitOf r) ⋆ v0))
  | .literal _ basis => lam1 (cst basis.testable.test)

theorem visitOf_unit (v t : Behavior) : ap (visitOf (.unit v)) t = unit.test := by
  rw [visitOf]; beta_step

theorem visitOf_bin (op t : Behavior) : ap (visitOf (.bin op)) t = prodTest t t := by
  rw [visitOf]; beta_step
  exact prodTestProgram_apply t t

theorem visitOf_bool (tv fv t : Behavior) : ap (visitOf (.bool tv fv)) t = bool.test := by
  rw [visitOf]; beta_step

theorem visitOf_maybe (nv : Behavior) (r : CodeShape) (t : Behavior) :
    ap (visitOf (.maybe nv r)) t = branchTest I (ap (visitOf r) t) := by
  rw [visitOf]; beta_step
  exact branchTestProgram_apply _ _

theorem visitOf_sum (l r : CodeShape) (t : Behavior) :
    ap (visitOf (.sum l r)) t = branchTest (ap (visitOf l) t) (ap (visitOf r) t) := by
  rw [visitOf]; beta_step
  exact branchTestProgram_apply _ _

theorem visitOf_literal (n : Nat) (basis : LiteralBasis n) (t : Behavior) :
    ap (visitOf (.literal n basis)) t = basis.testable.test := by
  rw [visitOf]; beta_step

theorem visitOf_isTest (s : CodeShape) {t : Behavior} (ht : IsTest t) :
    IsTest (ap (visitOf s) t) := by
  induction s with
  | unit _ => rw [visitOf_unit]; exact unit.isTest
  | bin _ => rw [visitOf_bin]; exact isTest_prodTest ht ht
  | bool _ _ => rw [visitOf_bool]; exact bool.isTest
  | maybe _ _ => rw [visitOf_maybe]; exact isTest_branchTest _ _
  | sum _ _ => rw [visitOf_sum]; exact isTest_branchTest _ _
  | literal _ basis => rw [visitOf_literal]; exact basis.testable.isTest

theorem visitOf_bot (s : CodeShape) {t : Behavior} (ht : ap t ⊥ = ⊥) :
    ap (ap (visitOf s) t) ⊥ = ⊥ := by
  induction s with
  | unit _ => rw [visitOf_unit]; exact unit.test_bot
  | bin _ => rw [visitOf_bin]; exact prodTest_bot_of ht ht
  | bool _ _ => rw [visitOf_bool]; exact bool.test_bot
  | maybe _ _ => rw [visitOf_maybe]; exact branchTest_bot _ _
  | sum _ _ => rw [visitOf_sum]; exact branchTest_bot _ _
  | literal _ basis => rw [visitOf_literal]; exact basis.testable.test_bot

def visitRoot (root : CodeShape) : Behavior :=
  lam1 (cst (Algebra.denote .b) ⋆ cst rawSemi ⋆ (cst (visitOf root) ⋆ v0))

theorem visitRoot_apply (root : CodeShape) (t x : Behavior) :
    ap (ap (visitRoot root) t) x = ap rawSemi (ap (ap (visitOf root) t) x) := by
  rw [visitRoot]; beta_step
  exact Algebra.b_apply (D := Behavior) _ _ _

def test (root : CodeShape) : Behavior := fixed (visitRoot root)

theorem isTest (root : CodeShape) : IsTest (test root) := by
  apply (isTest_iff _).mpr
  intro x
  rw [test, fixed_unfold, visitRoot_apply]
  exact isSemi_rawSemi _

theorem test_apply (root : CodeShape) (x : Behavior) :
    ap (test root) x = ap (ap (visitOf root) (test root)) x := by
  conv_lhs => rw [test, fixed_unfold]
  rw [visitRoot_apply]
  exact rawSemi_eq_of_isSemi ((visitOf_isTest root (isTest root)).isSemi x)

theorem test_bot (root : CodeShape) : ap (test root) ⊥ = ⊥ := by
  apply le_bot_iff.mp
  rw [test, fixed_app_le_iff_unfold]
  intro n
  induction n with
  | zero => rw [unfold, bot_apply]
  | succ n ih =>
    rw [unfold, visitRoot_apply, visitOf_bot root (le_bot_iff.mp ih), rawSemi_bot']

/-- A root shape that is not a bare `.bin` node (so `test root TOP = TOP`). -/
def CodeShape.NonBin : CodeShape → Prop
  | .bin _ => False
  | _ => True

theorem test_top {root : CodeShape} (hnb : root.NonBin) : ap (test root) TOP = TOP := by
  rw [test_apply]
  cases root with
  | unit _ => rw [visitOf_unit]; exact unit.test_top
  | bool _ _ => rw [visitOf_bool]; exact bool.test_top
  | maybe _ _ => rw [visitOf_maybe]; exact branchTest_top _ _
  | sum _ _ => rw [visitOf_sum]; exact branchTest_top _ _
  | literal _ basis => rw [visitOf_literal]; exact basis.testable.test_top
  | bin _ => exact hnb.elim

/-! ## Canonical trees and finite-unfolding inversion -/

private theorem canonical_val {root s : CodeShape} (v : Val root s) :
    ap (ap (layerOf s) (shape root)) v.code = v.code ∧
    Passes (ap (visitOf s) (test root)) v.code := by
  induction v with
  | unit _ =>
    rw [Val.code, layerOf_unit, visitOf_unit]
    exact unit.total_encode ()
  | bin _ l r hl hr =>
    rw [Val.code, layerOf_bin, visitOf_bin,
      prodType_fixed_iff (shape_closure root) (shape_closure root)]
    have hl1 : ap (shape root) l.code = l.code := by rw [shape_unfold]; exact hl.1
    have hr1 : ap (shape root) r.code = r.code := by rw [shape_unfold]; exact hr.1
    have hl2 : Passes (test root) l.code := by rw [Passes, test_apply]; exact hl.2
    have hr2 : Passes (test root) r.code := by rw [Passes, test_apply]; exact hr.2
    exact ⟨.inr ⟨_, _, rfl, hl1, hr1⟩,
      (prodTest_pass_pair_iff (isTest root) (isTest root) _ _).mpr ⟨hl2, hr2⟩⟩
  | boolT _ _ =>
    rw [Val.code, layerOf_bool, visitOf_bool]
    exact bool.total_encode true
  | boolF _ _ =>
    rw [Val.code, layerOf_bool, visitOf_bool]
    exact bool.total_encode false
  | none _ r =>
    rw [Val.code, layerOf_maybe, visitOf_maybe,
      maybeType_fixed_iff (layerOf_isClosure r (shape root)),
      Passes, branchTest_k (.inr (.inl rfl))]
    exact ⟨.inr (.inr (.inl rfl)), rfl⟩
  | some _ x hx =>
    rw [Val.code, layerOf_maybe, visitOf_maybe,
      maybeType_fixed_iff (layerOf_isClosure _ (shape root)),
      Passes, branchTest_inr (visitOf_isTest _ (isTest root))]
    exact ⟨.inr (.inr (.inr ⟨_, rfl, hx.1⟩)), hx.2⟩
  | inl x hx =>
    rw [Val.code, layerOf_sum, visitOf_sum,
      sumType_fixed_iff (layerOf_isClosure _ (shape root)) (layerOf_isClosure _ (shape root)),
      Passes, branchTest_inl (visitOf_isTest _ (isTest root))]
    exact ⟨.inr (.inr (.inl ⟨_, rfl, hx.1⟩)), hx.2⟩
  | inr x hx =>
    rw [Val.code, layerOf_sum, visitOf_sum,
      sumType_fixed_iff (layerOf_isClosure _ (shape root)) (layerOf_isClosure _ (shape root)),
      Passes, branchTest_inr (visitOf_isTest _ (isTest root))]
    exact ⟨.inr (.inr (.inr ⟨_, rfl, hx.1⟩)), hx.2⟩
  | literal basis i =>
    rw [Val.code, layerOf_literal, visitOf_literal]
    exact basis.testable.total_encode i

theorem canonical {root : CodeShape} (t : CodeTerm root) :
    ap (shape root) t.code = t.code ∧ Passes (test root) t.code := by
  have h := canonical_val t
  rw [← shape_unfold] at h
  exact ⟨h.1, by rw [Passes, test_apply]; exact h.2⟩

private theorem finite_test (root : CodeShape) (n : ℕ) : IsTest (unfold (visitRoot root) n) := by
  apply (isTest_iff _).mpr
  intro x
  cases n with
  | zero => rw [unfold, bot_apply]; exact .inl rfl
  | succ n => rw [unfold, visitRoot_apply]; exact isSemi_rawSemi _

private theorem finite_test_top {root : CodeShape} (hnb : root.NonBin) (n : ℕ) :
    ap (unfold (visitRoot root) (n + 1)) TOP = TOP := by
  rw [unfold, visitRoot_apply]
  cases root with
  | unit _ => rw [visitOf_unit, unit.test_top, rawSemi_top']
  | bool _ _ => rw [visitOf_bool, bool.test_top, rawSemi_top']
  | maybe _ _ => rw [visitOf_maybe, branchTest_top, rawSemi_top']
  | sum _ _ => rw [visitOf_sum, branchTest_top, rawSemi_top']
  | literal _ basis => rw [visitOf_literal, basis.testable.test_top, rawSemi_top']
  | bin _ => exact hnb.elim

private theorem read_val {root : CodeShape} (hnb : root.NonBin) (n : ℕ)
    (ih : ∀ x, ap (shape root) x = x → Passes (unfold (visitRoot root) n) x →
      ∃ t : CodeTerm root, x = t.code)
    (s : CodeShape) (x : Behavior)
    (hx : ap (ap (layerOf s) (shape root)) x = x)
    (hp : Passes (ap (visitOf s) (unfold (visitRoot root) n)) x) :
    ∃ v : Val root s, x = v.code := by
  have ht := finite_test root n
  induction s generalizing x with
  | unit v =>
    rw [layerOf_unit] at hx
    rw [visitOf_unit] at hp
    obtain ⟨⟨⟩, rfl⟩ := (unit.total_iff x).mp ⟨hx, hp⟩
    exact ⟨.unit v, rfl⟩
  | bool tv fv =>
    rw [layerOf_bool] at hx
    rw [visitOf_bool] at hp
    obtain ⟨b, rfl⟩ := (bool.total_iff x).mp ⟨hx, hp⟩
    cases b
    · exact ⟨.boolF tv fv, rfl⟩
    · exact ⟨.boolT tv fv, rfl⟩
  | bin op =>
    rw [layerOf_bin] at hx
    rw [visitOf_bin] at hp
    rcases (prodType_fixed_iff (shape_closure root) (shape_closure root)).mp hx with
      rfl | ⟨a, b, rfl, ha, hb⟩
    · cases n with
      | zero =>
        simp only [Passes, unfold, prodTest, testAnd_apply, fieldTest_apply, bot_apply, sup_idem] at hp
        exact (Plotkin.idB_ne_bot hp.symm).elim
      | succ n =>
        rw [Passes, prodTest_top_of (finite_test_top hnb n) (finite_test_top hnb n)] at hp
        exact (Verdict.identity_ne_top hp.symm).elim
    · obtain ⟨hl, hr⟩ := (prodTest_pass_pair_iff ht ht a b).mp hp
      obtain ⟨ta, rfl⟩ := ih a ha hl
      obtain ⟨tb, rfl⟩ := ih b hb hr
      exact ⟨.bin op ta tb, rfl⟩
  | maybe nv r ihr =>
    rw [layerOf_maybe] at hx
    rw [visitOf_maybe, Passes] at hp
    rcases (maybeType_fixed_iff (layerOf_isClosure r (shape root))).mp hx with
      rfl | rfl | rfl | ⟨w, rfl, hw⟩
    · rw [branchTest_top] at hp; exact (Verdict.identity_ne_top hp.symm).elim
    · rw [branchTest_bot] at hp; exact (Plotkin.idB_ne_bot hp.symm).elim
    · exact ⟨.none nv r, rfl⟩
    · rw [branchTest_inr (visitOf_isTest r ht)] at hp
      obtain ⟨v, rfl⟩ := ihr w hw hp
      exact ⟨.some nv v, rfl⟩
  | sum l r ihl ihr =>
    rw [layerOf_sum] at hx
    rw [visitOf_sum, Passes] at hp
    rcases (sumType_fixed_iff (layerOf_isClosure l (shape root))
        (layerOf_isClosure r (shape root))).mp hx with
      rfl | rfl | ⟨u, rfl, hu⟩ | ⟨w, rfl, hw⟩
    · rw [branchTest_top] at hp; exact (Verdict.identity_ne_top hp.symm).elim
    · rw [branchTest_bot] at hp; exact (Plotkin.idB_ne_bot hp.symm).elim
    · rw [branchTest_inl (visitOf_isTest l ht)] at hp
      obtain ⟨v, rfl⟩ := ihl u hu hp
      exact ⟨.inl v, rfl⟩
    · rw [branchTest_inr (visitOf_isTest r ht)] at hp
      obtain ⟨v, rfl⟩ := ihr w hw hp
      exact ⟨.inr v, rfl⟩
  | literal n basis =>
    rw [layerOf_literal] at hx
    rw [visitOf_literal] at hp
    obtain ⟨i, rfl⟩ := (basis.testable.total_iff x).mp ⟨hx, hp⟩
    exact ⟨.literal basis i, rfl⟩

private theorem read_tree {root : CodeShape} (hnb : root.NonBin) (n : ℕ) (x : Behavior)
    (hx : ap (shape root) x = x) (hp : Passes (unfold (visitRoot root) n) x) :
    ∃ t : CodeTerm root, x = t.code := by
  induction n generalizing x with
  | zero => exact (Plotkin.idB_ne_bot (hp.symm.trans (bot_apply _))).elim
  | succ n ih =>
    rw [Passes, unfold, visitRoot_apply] at hp
    have hp' : Passes (ap (visitOf root) (unfold (visitRoot root) n)) x := by
      rw [Passes]
      rw [rawSemi_eq_of_isSemi ((visitOf_isTest root (finite_test root n)).isSemi x)] at hp
      exact hp
    rw [shape_unfold] at hx
    exact read_val hnb n ih root x hx hp'

theorem shape_total {root : CodeShape} (hnb : root.NonBin) (x : Behavior)
    (hx : ap (shape root) x = x) (hp : Passes (test root) x) :
    ∃ t : CodeTerm root, x = t.code := by
  by_contra hn
  have h (n : ℕ) : ap (unfold (visitRoot root) n) x ≤ ⊥ := by
    have hl := Behavior.app_mono (unfold_le_fixed (visitRoot root) n) (le_refl x)
    rw [show ap (fixed (visitRoot root)) x = I from hp] at hl
    rcases (finite_test root n).isSemi x with h | h | h
    · exact h.le
    · exact (hn (read_tree hnb n x hx h)).elim
    · rw [h] at hl
      exact (Verdict.identity_ne_top (top_le_iff.mp hl)).elim
  exact Plotkin.idB_ne_bot
    (hp.symm.trans (le_bot_iff.mp ((fixed_app_le_iff_unfold _ _ _).mpr h)))

def reject (root : CodeShape) : Behavior := lam1 (cst (test root) ⋆ v0 ⋆ cst ⊥)
def CODE (root : CodeShape) : Behavior := intersection (shape root) (reject root)
def TESTCODE (root : CodeShape) : Behavior := Algebra.comp (test root) (CODE root)

theorem cast_iff (root : CodeShape) (x : Behavior) :
    ap (CODE root) x = x ↔ ap (shape root) x = x ∧ ap (ap (test root) x) ⊥ ≤ x := by
  have h : ap (reject root) x = ap (ap (test root) x) ⊥ := by unfold reject; beta
  rw [CODE, refine_fixed_iff (shape_closure root), h]

def data {root : CodeShape} (hnb : root.NonBin) : Testable (CodeTerm root) where
  cast := CODE root
  test := test root
  encode := Val.code
  isClosure := closure_intersection _ _
  isTest := isTest root
  test_bot := test_bot root
  test_top := test_top hnb
  total_iff x := by
    rw [cast_iff]
    constructor
    · exact fun h => shape_total hnb x h.1.1 h.2
    · rintro ⟨t, rfl⟩
      obtain ⟨hc, hp⟩ := canonical t
      exact ⟨⟨hc, by rw [show ap (test root) t.code = I from hp, Behavior.identity_apply]; exact bot_le⟩, hp⟩

/-! ## Generic evaluator, equality test, and enumerator -/

def evalPair (op : Behavior) : Behavior :=
  lam2 (cst op ⋆ (v1 ⋆ (v0 ⋆ cst K)) ⋆ (v1 ⋆ (v0 ⋆ cst F)))

theorem evalPair_apply (op f p : Behavior) :
    ap (ap (evalPair op) f) p = ap (ap op (ap f (ap p K))) (ap f (ap p F)) := by
  unfold evalPair; beta

def evalOf : CodeShape → Behavior
  | .unit v => lam2 (cst v)
  | .bin op => evalPair op
  | .bool tv fv => lam2 (v0 ⋆ cst tv ⋆ cst fv)
  | .maybe nv r => lam2 (v0 ⋆ cst nv ⋆ (cst (evalOf r) ⋆ v1))
  | .sum l r => lam2 (v0 ⋆ (cst (evalOf l) ⋆ v1) ⋆ (cst (evalOf r) ⋆ v1))
  | .literal _ _ => lam2 v0

theorem evalOf_unit (v e x : Behavior) : ap (ap (evalOf (.unit v)) e) x = v := by
  rw [evalOf]; beta_step

theorem evalOf_bin (op e p : Behavior) :
    ap (ap (evalOf (.bin op)) e) p = ap (ap op (ap e (ap p K))) (ap e (ap p F)) :=
  evalPair_apply op e p

theorem evalOf_bool (tv fv e x : Behavior) :
    ap (ap (evalOf (.bool tv fv)) e) x = ap (ap x tv) fv := by
  rw [evalOf]; beta

theorem evalOf_maybe (nv : Behavior) (r : CodeShape) (e x : Behavior) :
    ap (ap (evalOf (.maybe nv r)) e) x = ap (ap x nv) (ap (evalOf r) e) := by
  rw [evalOf]; beta

theorem evalOf_sum (l r : CodeShape) (e x : Behavior) :
    ap (ap (evalOf (.sum l r)) e) x = ap (ap x (ap (evalOf l) e)) (ap (evalOf r) e) := by
  rw [evalOf]; beta

theorem evalOf_literal (n : Nat) (basis : LiteralBasis n) (e x : Behavior) :
    ap (ap (evalOf (.literal n basis)) e) x = x := by
  rw [evalOf]; beta

def eval (root : CodeShape) : Behavior := fixed (evalOf root)

theorem eval_unfold (root : CodeShape) (x : Behavior) :
    ap (eval root) x = ap (ap (evalOf root) (eval root)) x := by
  conv_lhs => rw [eval, fixed_unfold]
  rfl

private theorem execute_val {root s : CodeShape} (v : Val root s) :
    ap (ap (evalOf s) (eval root)) v.code = v.denote := by
  induction v with
  | unit _ => exact evalOf_unit _ _ _
  | bin op l r hl hr =>
    rw [Val.code, evalOf_bin, pair_k_apply, pair_false_apply, eval_unfold, eval_unfold, hl, hr]
    rfl
  | boolT _ _ => rw [Val.code, evalOf_bool, Behavior.k_apply]; rfl
  | boolF _ _ => rw [Val.code, evalOf_bool, Behavior.falseSelector_apply]; rfl
  | none _ _ => rw [Val.code, evalOf_maybe, Behavior.k_apply]; rfl
  | some _ _ hx => rw [Val.code, evalOf_maybe, Behavior.inr_apply]; exact hx
  | inl _ hx => rw [Val.code, evalOf_sum, Behavior.inl_apply]; exact hx
  | inr _ hx => rw [Val.code, evalOf_sum, Behavior.inr_apply]; exact hx
  | literal _ _ => rw [Val.code, Val.denote, evalOf_literal]

theorem execute {root : CodeShape} (t : CodeTerm root) :
    ap (eval root) t.code = t.denote := by
  rw [eval_unfold]
  exact execute_val t

/-- Unconditional evaluation of any `INR`-tagged literal, with no normality or basis guard. -/
theorem eval_inr_literal (l : CodeShape) (n : Nat) (basis : LiteralBasis n) (x : Behavior) :
    ap (eval (.sum l (.literal n basis))) (Behavior.inr x) = x := by
  rw [eval_unfold, evalOf_sum, Behavior.inr_apply, evalOf_literal]

def eqBool : Behavior :=
  lam2 (v1 ⋆ (v0 ⋆ cst I ⋆ cst ⊥) ⋆ (v0 ⋆ cst ⊥ ⋆ cst I))

def eqMaybeSome : Behavior := lam3 (v1 ⋆ cst ⊥ ⋆ (v2 ⋆ v0))

def eqMaybeProgram : Behavior :=
  lam3 (v1 ⋆ (v0 ⋆ cst I ⋆ (cst K ⋆ cst ⊥)) ⋆ (cst eqMaybeSome ⋆ v2 ⋆ v0))

def eqSumLeft : Behavior := lam3 (v1 ⋆ (v2 ⋆ v0) ⋆ (cst K ⋆ cst ⊥))
def eqSumRight : Behavior := lam3 (v1 ⋆ (cst K ⋆ cst ⊥) ⋆ (v2 ⋆ v0))

def eqSumProgram : Behavior :=
  lam4 (v1 ⋆ (cst eqSumLeft ⋆ v3 ⋆ v0) ⋆ (cst eqSumRight ⋆ v2 ⋆ v0))

def eqPair : Behavior :=
  lam3 ((v2 ⋆ (v1 ⋆ cst K) ⋆ (v0 ⋆ cst K)) ⋆
    (v2 ⋆ (v1 ⋆ cst F) ⋆ (v0 ⋆ cst F)))

def eqOf : CodeShape → Behavior
  | .unit _ => lam3 (cst I)
  | .bin _ => eqPair
  | .bool _ _ => lam1 (cst eqBool)
  | .maybe _ r => lam1 (cst eqMaybeProgram ⋆ (cst (eqOf r) ⋆ v0))
  | .sum l r => lam1 (cst eqSumProgram ⋆ (cst (eqOf l) ⋆ v0) ⋆ (cst (eqOf r) ⋆ v0))
  | .literal _ basis => lam1 (cst basis.eq)

def eqCode (root : CodeShape) : Behavior := fixed (eqOf root)

private theorem eqPair_apply (eq a b c d : Behavior) :
    ap (ap (ap eqPair eq) (Algebra.pair a b)) (Algebra.pair c d) =
      ap (ap (ap eq a) c) (ap (ap eq b) d) := by
  have h : ap (ap (ap eqPair eq) (Algebra.pair a b)) (Algebra.pair c d) =
      ap (ap (ap eq (ap (Algebra.pair a b) K)) (ap (Algebra.pair c d) K))
        (ap (ap eq (ap (Algebra.pair a b) F)) (ap (Algebra.pair c d) F)) := by
    unfold eqPair; beta
  rw [h, pair_k_apply, pair_k_apply, pair_false_apply, pair_false_apply]

private theorem eqMaybe_k_k (eq : Behavior) :
    ap (ap (ap eqMaybeProgram eq) K) K = I := by
  have h : ap (ap (ap eqMaybeProgram eq) K) K =
      ap (ap K (ap (ap K I) (ap K ⊥))) (ap (ap eqMaybeSome eq) K) := by
    unfold eqMaybeProgram; beta
  rw [h, Behavior.k_apply, Behavior.k_apply]

private theorem eqMaybe_k_inr (eq w : Behavior) :
    ap (ap (ap eqMaybeProgram eq) K) (Behavior.inr w) = ⊥ := by
  have h : ap (ap (ap eqMaybeProgram eq) K) (Behavior.inr w) =
      ap (ap K (ap (ap (Behavior.inr w) I) (ap K ⊥))) (ap (ap eqMaybeSome eq) (Behavior.inr w)) := by
    unfold eqMaybeProgram; beta
  rw [h, Behavior.k_apply, Behavior.inr_apply, Behavior.k_apply]

private theorem eqMaybe_inr_k (eq x : Behavior) :
    ap (ap (ap eqMaybeProgram eq) (Behavior.inr x)) K = ⊥ := by
  have h1 : ap (ap (ap eqMaybeProgram eq) (Behavior.inr x)) K =
      ap (ap (Behavior.inr x) (ap (ap K I) (ap K ⊥))) (ap (ap eqMaybeSome eq) K) := by
    unfold eqMaybeProgram; beta
  have h2 : ap (ap (ap eqMaybeSome eq) K) x = ap (ap K ⊥) (ap eq x) := by
    unfold eqMaybeSome; beta
  rw [h1, Behavior.inr_apply, h2, Behavior.k_apply]

private theorem eqMaybe_inr_inr (eq x w : Behavior) :
    ap (ap (ap eqMaybeProgram eq) (Behavior.inr x)) (Behavior.inr w) = ap (ap eq x) w := by
  have h1 : ap (ap (ap eqMaybeProgram eq) (Behavior.inr x)) (Behavior.inr w) =
      ap (ap (Behavior.inr x) (ap (ap (Behavior.inr w) I) (ap K ⊥)))
        (ap (ap eqMaybeSome eq) (Behavior.inr w)) := by
    unfold eqMaybeProgram; beta
  have h2 : ap (ap (ap eqMaybeSome eq) (Behavior.inr w)) x = ap (ap (Behavior.inr w) ⊥) (ap eq x) := by
    unfold eqMaybeSome; beta
  rw [h1, Behavior.inr_apply, h2, Behavior.inr_apply]

private theorem eqSum_inl_inl (eqL eqR x w : Behavior) :
    ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inl x)) (Behavior.inl w) = ap (ap eqL x) w := by
  have h1 : ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inl x)) (Behavior.inl w) =
      ap (ap (Behavior.inl x) (ap (ap eqSumLeft eqL) (Behavior.inl w)))
        (ap (ap eqSumRight eqR) (Behavior.inl w)) := by
    unfold eqSumProgram; beta
  have h2 : ap (ap (ap eqSumLeft eqL) (Behavior.inl w)) x =
      ap (ap (Behavior.inl w) (ap eqL x)) (ap K ⊥) := by
    unfold eqSumLeft; beta
  rw [h1, Behavior.inl_apply, h2, Behavior.inl_apply]

private theorem eqSum_inl_inr (eqL eqR x w : Behavior) :
    ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inl x)) (Behavior.inr w) = ⊥ := by
  have h1 : ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inl x)) (Behavior.inr w) =
      ap (ap (Behavior.inl x) (ap (ap eqSumLeft eqL) (Behavior.inr w)))
        (ap (ap eqSumRight eqR) (Behavior.inr w)) := by
    unfold eqSumProgram; beta
  have h2 : ap (ap (ap eqSumLeft eqL) (Behavior.inr w)) x =
      ap (ap (Behavior.inr w) (ap eqL x)) (ap K ⊥) := by
    unfold eqSumLeft; beta
  rw [h1, Behavior.inl_apply, h2, Behavior.inr_apply, Behavior.k_apply]

private theorem eqSum_inr_inl (eqL eqR x w : Behavior) :
    ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inr x)) (Behavior.inl w) = ⊥ := by
  have h1 : ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inr x)) (Behavior.inl w) =
      ap (ap (Behavior.inr x) (ap (ap eqSumLeft eqL) (Behavior.inl w)))
        (ap (ap eqSumRight eqR) (Behavior.inl w)) := by
    unfold eqSumProgram; beta
  have h2 : ap (ap (ap eqSumRight eqR) (Behavior.inl w)) x =
      ap (ap (Behavior.inl w) (ap K ⊥)) (ap eqR x) := by
    unfold eqSumRight; beta
  rw [h1, Behavior.inr_apply, h2, Behavior.inl_apply, Behavior.k_apply]

private theorem eqSum_inr_inr (eqL eqR x w : Behavior) :
    ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inr x)) (Behavior.inr w) = ap (ap eqR x) w := by
  have h1 : ap (ap (ap (ap eqSumProgram eqL) eqR) (Behavior.inr x)) (Behavior.inr w) =
      ap (ap (Behavior.inr x) (ap (ap eqSumLeft eqL) (Behavior.inr w)))
        (ap (ap eqSumRight eqR) (Behavior.inr w)) := by
    unfold eqSumProgram; beta
  have h2 : ap (ap (ap eqSumRight eqR) (Behavior.inr w)) x =
      ap (ap (Behavior.inr w) (ap K ⊥)) (ap eqR x) := by
    unfold eqSumRight; beta
  rw [h1, Behavior.inr_apply, h2, Behavior.inr_apply]

private theorem eqOf_unit (v e x w : Behavior) : ap (ap (ap (eqOf (.unit v)) e) x) w = I := by
  rw [eqOf]; beta

private theorem eqOf_bool (tv fv e : Behavior) : ap (eqOf (.bool tv fv)) e = eqBool := by
  rw [eqOf]; beta

private theorem eqOf_maybe (nv : Behavior) (r : CodeShape) (e : Behavior) :
    ap (eqOf (.maybe nv r)) e = ap eqMaybeProgram (ap (eqOf r) e) := by
  rw [eqOf]; beta

private theorem eqOf_sum (l r : CodeShape) (e : Behavior) :
    ap (eqOf (.sum l r)) e = ap (ap eqSumProgram (ap (eqOf l) e)) (ap (eqOf r) e) := by
  rw [eqOf]; beta

private theorem eqOf_literal (n : Nat) (basis : LiteralBasis n) (e : Behavior) :
    ap (eqOf (.literal n basis)) e = basis.eq := by
  rw [eqOf]; beta

private theorem eqCode_unfold (root : CodeShape) :
    eqCode root = ap (eqOf root) (eqCode root) := by
  conv_lhs => rw [eqCode, fixed_unfold]
  rfl

private theorem eqBool_k_k : ap (ap eqBool K) K = I := by
  have h : ap (ap eqBool K) K = ap (ap K (ap (ap K I) ⊥)) (ap (ap K ⊥) I) := by unfold eqBool; beta
  rw [h, Behavior.k_apply, Behavior.k_apply]

private theorem eqBool_k_f : ap (ap eqBool K) F = ⊥ := by
  have h : ap (ap eqBool K) F = ap (ap K (ap (ap F I) ⊥)) (ap (ap F ⊥) I) := by unfold eqBool; beta
  rw [h, Behavior.k_apply, Behavior.falseSelector_apply]

private theorem eqBool_f_k : ap (ap eqBool F) K = ⊥ := by
  have h : ap (ap eqBool F) K = ap (ap F (ap (ap K I) ⊥)) (ap (ap K ⊥) I) := by unfold eqBool; beta
  rw [h, Behavior.falseSelector_apply, Behavior.k_apply]

private theorem eqBool_f_f : ap (ap eqBool F) F = I := by
  have h : ap (ap eqBool F) F = ap (ap F (ap (ap F I) ⊥)) (ap (ap F ⊥) I) := by unfold eqBool; beta
  rw [h, Behavior.falseSelector_apply, Behavior.falseSelector_apply]

open Classical in
private theorem eq_val {root s : CodeShape} (t u : Val root s) :
    ap (ap (ap (eqOf s) (eqCode root)) t.code) u.code = if t = u then I else ⊥ := by
  induction t with
  | unit _ =>
    cases u
    rw [eqOf_unit, ite_eq_left rfl]
  | boolT _ _ =>
    cases u
    · simp only [Val.code, eqOf_bool, eqBool_k_k, ite_true]
    · simp only [Val.code, eqOf_bool, eqBool_k_f, reduceCtorEq, ite_false]
  | boolF _ _ =>
    cases u
    · simp only [Val.code, eqOf_bool, eqBool_f_k, reduceCtorEq, ite_false]
    · simp only [Val.code, eqOf_bool, eqBool_f_f, ite_true]
  | none _ _ =>
    cases u
    · simp only [Val.code, eqOf_maybe, eqMaybe_k_k, ite_true]
    · simp only [Val.code, eqOf_maybe, eqMaybe_k_inr, reduceCtorEq, ite_false]
  | some _ x hx =>
    cases u with
    | none _ _ =>
      rw [Val.code, Val.code, eqOf_maybe, eqMaybe_inr_k, ite_eq_right (by intro h; cases h)]
    | some _ w =>
      rw [Val.code, Val.code, eqOf_maybe, eqMaybe_inr_inr, hx w]
      by_cases h : x = w
      · subst h; simp
      · simp [h]
  | inl x hx =>
    cases u with
    | inl w =>
      rw [Val.code, Val.code, eqOf_sum, eqSum_inl_inl, hx w]
      by_cases h : x = w
      · subst h; simp
      · simp [h]
    | inr _ =>
      rw [Val.code, Val.code, eqOf_sum, eqSum_inl_inr, ite_eq_right (by intro h; cases h)]
  | inr x hx =>
    cases u with
    | inl _ =>
      rw [Val.code, Val.code, eqOf_sum, eqSum_inr_inl, ite_eq_right (by intro h; cases h)]
    | inr w =>
      rw [Val.code, Val.code, eqOf_sum, eqSum_inr_inr, hx w]
      by_cases h : x = w
      · subst h; simp
      · simp [h]
  | bin _ l r hl hr =>
    cases u with
    | bin _ l' r' =>
      change ap (ap (ap eqPair (eqCode root)) (Algebra.pair l.code r.code)) (Algebra.pair l'.code r'.code) = _
      rw [eqPair_apply, eqCode_unfold, hl l', hr r']
      split_ifs with h1 h2 <;> simp_all [Behavior.identity_apply, Behavior.bot_apply]
  | literal basis i =>
    cases u with
    | literal _ j =>
      rw [Val.code, Val.code, eqOf_literal, basis.eq_spec i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

open Classical in
theorem eq_code {root : CodeShape} (t u : CodeTerm root) :
    ap (ap (eqCode root) t.code) u.code = if t = u then I else ⊥ := by
  rw [eqCode_unfold]
  exact eq_val t u

/-! ## Generic enumerator -/

def sendWrap (wrap : Behavior) : Behavior :=
  lam3 (v2 ⋆ (cst wrap ⋆ (cst (Algebra.denote .pair) ⋆ v1 ⋆ v0)))

def crossWrap (wrap : Behavior) : Behavior :=
  lam3 (v2 ⋆ (cst (sendWrap wrap) ⋆ v1 ⋆ v0))

def growOf (wrap : Behavior) : CodeShape → Behavior
  | .unit _ => lam2 (v0 ⋆ (cst wrap ⋆ cst I))
  | .bin _ => lam2 (v1 ⋆ (cst (crossWrap wrap) ⋆ v1 ⋆ v0))
  | .bool _ _ => lam2 (cst J ⋆ (v0 ⋆ (cst wrap ⋆ cst K)) ⋆ (v0 ⋆ (cst wrap ⋆ cst F)))
  | .maybe _ r =>
    lam2 (cst J ⋆ (v0 ⋆ (cst wrap ⋆ cst K)) ⋆
      (cst (growOf (Algebra.comp wrap (Algebra.denote .inr)) r) ⋆ v1 ⋆ v0))
  | .sum l r =>
    lam2 (cst J ⋆
      (cst (growOf (Algebra.comp wrap (Algebra.denote .inl)) l) ⋆ v1 ⋆ v0) ⋆
      (cst (growOf (Algebra.comp wrap (Algebra.denote .inr)) r) ⋆ v1 ⋆ v0))
  | .literal _ basis => lam2 (cst basis.enum ⋆ (cst (Algebra.denote .b) ⋆ v0 ⋆ cst wrap))

def enumCode (root : CodeShape) : Behavior := fixed (growOf I root)

private theorem growOf_unit (wrap v r f : Behavior) :
    ap (ap (growOf wrap (.unit v)) r) f = ap f (ap wrap I) := by
  rw [growOf]; beta

private theorem growOf_bin (wrap op r f : Behavior) :
    ap (ap (growOf wrap (.bin op)) r) f = ap r (ap (ap (crossWrap wrap) r) f) := by
  rw [growOf]; beta

private theorem growOf_bool (wrap tv fv r f : Behavior) :
    ap (ap (growOf wrap (.bool tv fv)) r) f = ap f (ap wrap K) ⊔ ap f (ap wrap F) := by
  rw [growOf]; beta_step; exact Behavior.j_apply _ _

private theorem growOf_maybe (wrap nv : Behavior) (s : CodeShape) (r f : Behavior) :
    ap (ap (growOf wrap (.maybe nv s)) r) f =
      ap f (ap wrap K) ⊔ ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inr)) s) r) f := by
  have h : ap (ap (growOf wrap (.maybe nv s)) r) f =
      ap (ap J (ap f (ap wrap K)))
        (ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inr)) s) r) f) := by
    rw [growOf]; beta
  rw [h, Behavior.j_apply]

private theorem growOf_sum (wrap : Behavior) (l s : CodeShape) (r f : Behavior) :
    ap (ap (growOf wrap (.sum l s)) r) f =
      ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inl)) l) r) f ⊔
      ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inr)) s) r) f := by
  have h : ap (ap (growOf wrap (.sum l s)) r) f =
      ap (ap J (ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inl)) l) r) f))
        (ap (ap (growOf (Algebra.comp wrap (Algebra.denote .inr)) s) r) f) := by
    rw [growOf]; beta
  rw [h, Behavior.j_apply]

private theorem growOf_literal (wrap : Behavior) (n : Nat) (basis : LiteralBasis n) (r f : Behavior) :
    ap (ap (growOf wrap (.literal n basis)) r) f = ap basis.enum (Algebra.comp f wrap) := by
  rw [growOf]; beta

private theorem crossWrap_apply (wrap r f x : Behavior) :
    ap (ap (ap (crossWrap wrap) r) f) x = ap r (ap (ap (sendWrap wrap) f) x) := by
  unfold crossWrap; beta

private theorem sendWrap_apply (wrap f x w : Behavior) :
    ap (ap (ap (sendWrap wrap) f) x) w = ap f (ap wrap (Algebra.pair x w)) := by
  unfold sendWrap; beta

private theorem growOf_le_backward (root : CodeShape) (r f : Behavior) (z : Completion)
    (hrec : ∀ g, (∀ t : CodeTerm root, embed (ap g t.code) ≤ z) → embed (ap r g) ≤ z)
    (wrap : Behavior) (s : CodeShape)
    (h : ∀ v : Val root s, embed (ap f (ap wrap v.code)) ≤ z) :
    embed (ap (ap (growOf wrap s) r) f) ≤ z := by
  induction s generalizing wrap with
  | unit v =>
    rw [growOf_unit]; exact h (.unit v)
  | bool tv fv =>
    rw [growOf_bool, embed_sup, sup_le_iff]
    exact ⟨h (.boolT tv fv), h (.boolF tv fv)⟩
  | maybe nv s' ihs =>
    rw [growOf_maybe, embed_sup, sup_le_iff]
    refine ⟨h (.none nv s'), ihs _ fun v => ?_⟩
    rw [Behavior.comp_apply]
    exact h (.some nv v)
  | sum l r' ihl ihr =>
    rw [growOf_sum, embed_sup, sup_le_iff]
    refine ⟨ihl _ fun v => ?_, ihr _ fun v => ?_⟩
    · rw [Behavior.comp_apply]; exact h (.inl v)
    · rw [Behavior.comp_apply]; exact h (.inr v)
  | bin op =>
    rw [growOf_bin]
    refine hrec _ fun l => ?_
    rw [crossWrap_apply]
    refine hrec _ fun r' => ?_
    rw [sendWrap_apply]
    exact h (.bin op l r')
  | literal n basis =>
    rw [growOf_literal]
    let s : Behavior := Oracle.BohmSeparation.foldJoin
      (List.ofFn fun i : Fin n => ap (Algebra.comp f wrap) (basis.testable.encode i))
    have hle_s : ap basis.enum (Algebra.comp f wrap) ≤ s :=
      (basis.enum_spec (Algebra.comp f wrap)).2 s fun i =>
        Oracle.BohmSeparation.le_foldJoin (List.mem_ofFn.mpr ⟨i, rfl⟩)
    refine ((Completion.embed_le_iff _ _).mpr hle_s).trans ?_
    have hfold : ∀ l : List Behavior, (∀ a ∈ l, embed a ≤ z) →
        embed (Oracle.BohmSeparation.foldJoin l) ≤ z := by
      intro l hl
      induction l with
      | nil => exact embed_bot_le z
      | cons a as iha =>
        rw [Oracle.BohmSeparation.foldJoin, embed_sup, sup_le_iff]
        exact ⟨hl a (List.mem_cons_self ..), iha fun b hb => hl b (List.mem_cons_of_mem _ hb)⟩
    apply hfold
    intro a ha
    simp only [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    rw [Behavior.comp_apply]
    exact h (.literal basis i)

private theorem enum_le_val (root : CodeShape) (z : Completion) :
    ∀ {s : CodeShape} (v : Val root s) (wrap f : Behavior),
      embed (ap (ap (growOf wrap s) (enumCode root)) f) ≤ z →
      embed (ap f (ap wrap v.code)) ≤ z := by
  intro s v
  induction v with
  | unit _ =>
    intro wrap f h
    rw [growOf_unit] at h; exact h
  | boolT _ _ =>
    intro wrap f h
    rw [growOf_bool, embed_sup, sup_le_iff] at h; exact h.1
  | boolF _ _ =>
    intro wrap f h
    rw [growOf_bool, embed_sup, sup_le_iff] at h; exact h.2
  | none _ _ =>
    intro wrap f h
    rw [growOf_maybe, embed_sup, sup_le_iff] at h; exact h.1
  | some _ x hx =>
    intro wrap f h
    rw [growOf_maybe, embed_sup, sup_le_iff] at h
    have h' := hx _ _ h.2
    rw [Behavior.comp_apply] at h'; exact h'
  | inl x hx =>
    intro wrap f h
    rw [growOf_sum, embed_sup, sup_le_iff] at h
    have h' := hx _ _ h.1
    rw [Behavior.comp_apply] at h'; exact h'
  | inr x hx =>
    intro wrap f h
    rw [growOf_sum, embed_sup, sup_le_iff] at h
    have h' := hx _ _ h.2
    rw [Behavior.comp_apply] at h'; exact h'
  | bin _ l r hl hr =>
    intro wrap f h
    rw [growOf_bin] at h
    have he : ap (enumCode root) (ap (ap (crossWrap wrap) (enumCode root)) f) =
        ap (ap (growOf I root) (enumCode root)) (ap (ap (crossWrap wrap) (enumCode root)) f) := by
      exact congrFun (congrArg ap (fixed_unfold (growOf I root))) _
    rw [he] at h
    have h1 := hl I _ h
    rw [Behavior.identity_apply, crossWrap_apply] at h1
    have he2 : ap (enumCode root) (ap (ap (sendWrap wrap) f) l.code) =
        ap (ap (growOf I root) (enumCode root)) (ap (ap (sendWrap wrap) f) l.code) := by
      exact congrFun (congrArg ap (fixed_unfold (growOf I root))) _
    rw [he2] at h1
    have h2 := hr I _ h1
    rw [Behavior.identity_apply, sendWrap_apply] at h2
    exact h2
  | literal basis i =>
    intro wrap f h
    rw [growOf_literal] at h
    have hle := (basis.enum_spec (Algebra.comp f wrap)).1 i
    rw [Behavior.comp_apply] at hle
    exact ((Completion.embed_le_iff _ _).mpr hle).trans h

theorem enum_le (root : CodeShape) (f : Behavior) (z : Completion) :
    embed (ap (enumCode root) f) ≤ z ↔ ∀ t : CodeTerm root, embed (ap f t.code) ≤ z := by
  constructor
  · intro h t
    conv_lhs at h => rw [enumCode, fixed_unfold]
    have h' := enum_le_val root z t I f h
    rwa [Behavior.identity_apply] at h'
  · intro h
    rw [← app_embed, enumCode, embed_fixed, iSup_app_embed]
    apply iSup_le
    intro n
    rw [app_embed]
    induction n generalizing f with
    | zero => rw [unfold, bot_apply]; exact embed_bot_le _
    | succ n ih =>
      rw [unfold]
      refine growOf_le_backward root _ f z (fun g hg => ih g hg) I root fun t => ?_
      rw [Behavior.identity_apply]
      exact h t

/-! ## Sum-root disambiguation and bottom preservation -/

private theorem app_le_intersection_left (a d x : Behavior) :
    ap a x ≤ ap (intersection a d) x :=
  (Behavior.app_mono le_rfl (intersection_extensive a d x)).trans (intersection_left a d x)

private theorem app_le_intersection_right (a d x : Behavior) :
    ap d x ≤ ap (intersection a d) x :=
  (Behavior.app_mono le_rfl (intersection_extensive a d x)).trans (intersection_right a d x)

theorem sumCast_le_CODE (l r : CodeShape) : sumCast ≤ CODE (.sum l r) := by
  apply Algebra.le_of_app_le
  intro x
  have h1 : ap sumCast x ≤ ap (shape (.sum l r)) x := by
    rw [shape_unfold, layerOf_sum, sumType]
    exact app_le_intersection_left _ _ _
  exact h1.trans (app_le_intersection_left _ _ _)

theorem code_join_inl_inr (l r : CodeShape) (x w : Behavior) :
    ap (CODE (.sum l r)) (Behavior.inl x ⊔ Behavior.inr w) = TOP := by
  apply le_antisymm le_top
  have hdis : TOP ≤ ap sumCast (Behavior.inl x ⊔ Behavior.inr w) := by
    have h1 : ap sumDisambiguator (Behavior.inl x ⊔ Behavior.inr w) ≤
        ap sumCast (Behavior.inl x ⊔ Behavior.inr w) := by
      rw [sumCast_eq_intersection]
      exact app_le_intersection_right _ _ _
    refine le_trans ?_ h1
    rw [sumDisambiguator_apply, sup_app, sup_app, Behavior.inl_apply, Behavior.inr_apply,
      sumLeftHandler_apply, sup_app, sup_app, Behavior.inr_apply, top_apply]
    exact le_sup_of_le_left le_sup_right
  exact hdis.trans (Behavior.app_mono (sumCast_le_CODE l r) le_rfl)

theorem code_bot_sum (l r : CodeShape) : ap (CODE (.sum l r)) ⊥ = ⊥ := by
  rw [cast_iff, shape_unfold, layerOf_sum,
    sumType_fixed_iff (layerOf_isClosure l _) (layerOf_isClosure r _), test_bot, bot_apply]
  exact ⟨.inr (.inl rfl), le_rfl⟩

/-! ## Definable fixed-point upper bound `CODES` on all canonical codes -/

/-- Pure combinator building one layer of the definable code upper bound, with wrapper `wrap`
pushed to the leaves so the root unfolding is a flat join of constructors. -/
def codesWrap (wrap : Behavior) : CodeShape → Behavior
  | .unit _ => lam1 (cst wrap ⋆ cst I)
  | .bin _ => lam1 (cst wrap ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ v0))
  | .bool _ _ => lam1 (cst J ⋆ (cst wrap ⋆ cst K) ⋆ (cst wrap ⋆ cst F))
  | .maybe _ r =>
    lam1 (cst J ⋆ (cst wrap ⋆ cst K) ⋆
      (cst (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) ⋆ v0))
  | .sum l r =>
    lam1 (cst J ⋆
      (cst (codesWrap (Algebra.comp wrap (Algebra.denote .inl)) l) ⋆ v0) ⋆
      (cst (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) ⋆ v0))
  | .literal _ basis => lam1 (cst wrap ⋆ cst (Oracle.BohmSeparation.basisJoin basis))

/-- Definable fixed-point upper bound on all canonical `CodeTerm root` encodings. -/
def CODES (root : CodeShape) : Behavior := fixed (codesWrap I root)

theorem codesWrap_unit (wrap v c : Behavior) :
    ap (codesWrap wrap (.unit v)) c = ap wrap I := by
  rw [codesWrap]; beta

theorem codesWrap_bin (wrap op c : Behavior) :
    ap (codesWrap wrap (.bin op)) c = ap wrap (Algebra.pair c c) := by
  rw [codesWrap]; beta

theorem codesWrap_bool (wrap tv fv c : Behavior) :
    ap (codesWrap wrap (.bool tv fv)) c = ap wrap K ⊔ ap wrap F := by
  rw [codesWrap]; beta_step; exact Behavior.j_apply _ _

theorem codesWrap_maybe (wrap nv : Behavior) (r : CodeShape) (c : Behavior) :
    ap (codesWrap wrap (.maybe nv r)) c =
      ap wrap K ⊔ ap (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) c := by
  have h : ap (codesWrap wrap (.maybe nv r)) c =
      ap (ap J (ap wrap K)) (ap (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) c) := by
    rw [codesWrap]; beta
  rw [h, Behavior.j_apply]

theorem codesWrap_sum (wrap : Behavior) (l r : CodeShape) (c : Behavior) :
    ap (codesWrap wrap (.sum l r)) c =
      ap (codesWrap (Algebra.comp wrap (Algebra.denote .inl)) l) c ⊔
      ap (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) c := by
  have h : ap (codesWrap wrap (.sum l r)) c =
      ap (ap J (ap (codesWrap (Algebra.comp wrap (Algebra.denote .inl)) l) c))
        (ap (codesWrap (Algebra.comp wrap (Algebra.denote .inr)) r) c) := by
    rw [codesWrap]; beta
  rw [h, Behavior.j_apply]

theorem codesWrap_literal (wrap : Behavior) (n : Nat) (basis : LiteralBasis n) (c : Behavior) :
    ap (codesWrap wrap (.literal n basis)) c = ap wrap (Oracle.BohmSeparation.basisJoin basis) := by
  rw [codesWrap]; beta

theorem CODES_unfold (root : CodeShape) :
    CODES root = ap (codesWrap I root) (CODES root) :=
  fixed_unfold (codesWrap I root)

private theorem val_code_le_codesWrap {root : CodeShape} :
    ∀ {s : CodeShape} (v : Val root s) (wrap : Behavior),
      ap wrap v.code ≤ ap (codesWrap wrap s) (CODES root) := by
  intro s v
  induction v with
  | unit _ =>
    intro wrap; rw [Val.code, codesWrap_unit]
  | bin _ l r hl hr =>
    intro wrap
    rw [Val.code, codesWrap_bin]
    have hl' : l.code ≤ CODES root := by
      have h := hl I
      rw [Behavior.identity_apply, ← CODES_unfold] at h; exact h
    have hr' : r.code ≤ CODES root := by
      have h := hr I
      rw [Behavior.identity_apply, ← CODES_unfold] at h; exact h
    exact Behavior.app_mono le_rfl (Behavior.app_mono (Behavior.app_mono le_rfl hl') hr')
  | boolT _ _ =>
    intro wrap; rw [Val.code, codesWrap_bool]; exact le_sup_left
  | boolF _ _ =>
    intro wrap; rw [Val.code, codesWrap_bool]; exact le_sup_right
  | none _ _ =>
    intro wrap; rw [Val.code, codesWrap_maybe]; exact le_sup_left
  | some _ _ hx =>
    intro wrap
    rw [Val.code, codesWrap_maybe]
    have h := hx (Algebra.comp wrap (Algebra.denote .inr))
    rw [Behavior.comp_apply] at h
    exact h.trans le_sup_right
  | inl _ hx =>
    intro wrap
    rw [Val.code, codesWrap_sum]
    have h := hx (Algebra.comp wrap (Algebra.denote .inl))
    rw [Behavior.comp_apply] at h
    exact h.trans le_sup_left
  | inr _ hx =>
    intro wrap
    rw [Val.code, codesWrap_sum]
    have h := hx (Algebra.comp wrap (Algebra.denote .inr))
    rw [Behavior.comp_apply] at h
    exact h.trans le_sup_right
  | literal basis i =>
    intro wrap
    rw [Val.code, codesWrap_literal]
    exact Behavior.app_mono le_rfl (Oracle.BohmSeparation.encode_le_basisJoin basis i)

theorem val_code_le_CODES {root : CodeShape} (t : CodeTerm root) : t.code ≤ CODES root := by
  have h := val_code_le_codesWrap t I
  rwa [Behavior.identity_apply, ← CODES_unfold] at h

theorem codesWrap_le_wrap_top (wrap : Behavior) (s : CodeShape) (c : Behavior) :
    ap (codesWrap wrap s) c ≤ ap wrap TOP := by
  induction s generalizing wrap with
  | unit _ => rw [codesWrap_unit]; exact Behavior.app_mono le_rfl le_top
  | bin _ => rw [codesWrap_bin]; exact Behavior.app_mono le_rfl le_top
  | bool _ _ =>
    rw [codesWrap_bool, sup_le_iff]
    exact ⟨Behavior.app_mono le_rfl le_top, Behavior.app_mono le_rfl le_top⟩
  | maybe _ r ihr =>
    rw [codesWrap_maybe, sup_le_iff]
    refine ⟨Behavior.app_mono le_rfl le_top, (ihr _).trans ?_⟩
    rw [Behavior.comp_apply]; exact Behavior.app_mono le_rfl le_top
  | sum l r ihl ihr =>
    rw [codesWrap_sum, sup_le_iff]
    refine ⟨(ihl _).trans ?_, (ihr _).trans ?_⟩
    · rw [Behavior.comp_apply]; exact Behavior.app_mono le_rfl le_top
    · rw [Behavior.comp_apply]; exact Behavior.app_mono le_rfl le_top
  | literal _ _ => rw [codesWrap_literal]; exact Behavior.app_mono le_rfl le_top

theorem CODES_sum_le_inl_inr_top (l r : CodeShape) :
    CODES (.sum l r) ≤ Behavior.inl TOP ⊔ Behavior.inr TOP := by
  rw [CODES_unfold, codesWrap_sum, sup_le_iff]
  constructor
  · refine (codesWrap_le_wrap_top _ l _).trans ?_
    rw [Behavior.comp_apply, Behavior.identity_apply]; exact le_sup_left
  · refine (codesWrap_le_wrap_top _ r _).trans ?_
    rw [Behavior.comp_apply, Behavior.identity_apply]; exact le_sup_right

theorem not_inl_top_le_CODES (l1 l2 r : CodeShape) :
    ¬ Behavior.inl TOP ≤ CODES (.sum (.sum l1 l2) r) := by
  intro hle
  have hbound : CODES (.sum (.sum l1 l2) r) ≤
      Behavior.inl (Behavior.inl TOP) ⊔ Behavior.inl (Behavior.inr TOP) ⊔ Behavior.inr TOP := by
    rw [CODES_unfold, codesWrap_sum, codesWrap_sum, sup_le_iff]
    refine ⟨sup_le ?_ ?_, ?_⟩
    · refine (codesWrap_le_wrap_top _ l1 _).trans ?_
      rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.identity_apply]
      exact le_sup_of_le_left le_sup_left
    · refine (codesWrap_le_wrap_top _ l2 _).trans ?_
      rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.identity_apply]
      exact le_sup_of_le_left le_sup_right
    · refine (codesWrap_le_wrap_top _ r _).trans ?_
      rw [Behavior.comp_apply, Behavior.identity_apply]
      exact le_sup_right
  have h1 := hle.trans hbound
  have h2 := Behavior.app_mono
    (Behavior.app_mono (Behavior.app_mono (Behavior.app_mono h1 (le_refl I)) (le_refl ⊥)) (le_refl ⊥))
    (le_refl ⊥)
  simp only [sup_app, Behavior.inl_apply, Behavior.inr_apply, Behavior.identity_apply,
    bot_apply, top_apply, sup_idem] at h2
  exact Plotkin.idB_ne_bot (le_bot_iff.mp (le_top.trans h2))

theorem not_inr_top_le_CODES (l : CodeShape) (n : Nat) (basis : LiteralBasis n)
    (hnt : ¬ TOP ≤ Oracle.BohmSeparation.basisJoin basis) :
    ¬ Behavior.inr TOP ≤ CODES (.sum l (.literal n basis)) := by
  intro hle
  have hbound : CODES (.sum l (.literal n basis)) ≤
      Behavior.inl TOP ⊔ Behavior.inr (Oracle.BohmSeparation.basisJoin basis) := by
    rw [CODES_unfold, codesWrap_sum, codesWrap_literal, Behavior.comp_apply, Behavior.identity_apply,
      sup_le_iff]
    refine ⟨(codesWrap_le_wrap_top _ l _).trans ?_, le_sup_right⟩
    rw [Behavior.comp_apply, Behavior.identity_apply]; exact le_sup_left
  have h1 := hle.trans hbound
  have h2 := Behavior.app_mono (Behavior.app_mono h1 (le_refl ⊥)) (le_refl I)
  simp only [sup_app, Behavior.inl_apply, Behavior.inr_apply, Behavior.identity_apply,
    bot_apply, bot_sup_eq] at h2
  exact hnt h2

theorem code_CODES_eq_top {l r : CodeShape}
    (tL : Val (.sum l r) l) (tR : Val (.sum l r) r) :
    ap (CODE (.sum l r)) (CODES (.sum l r)) = TOP := by
  apply le_antisymm le_top
  have hle : Behavior.inl tL.code ⊔ Behavior.inr tR.code ≤ CODES (.sum l r) :=
    sup_le (val_code_le_CODES (.inl tL)) (val_code_le_CODES (.inr tR))
  rw [← code_join_inl_inr l r tL.code tR.code]
  exact Behavior.app_mono le_rfl hle

theorem testcode_CODES_eq_top {l r : CodeShape}
    (tL : Val (.sum l r) l) (tR : Val (.sum l r) r) :
    ap (TESTCODE (.sum l r)) (CODES (.sum l r)) = TOP := by
  rw [TESTCODE, Behavior.comp_apply, code_CODES_eq_top tL tR]
  exact test_top (root := .sum l r) trivial

theorem eval_CODES_eq_top {root : CodeShape} (t : CodeTerm root) (ht : t.denote = TOP) :
    ap (eval root) (CODES root) = TOP := by
  apply le_antisymm le_top
  rw [← ht, ← execute t]
  exact Behavior.app_mono le_rfl (val_code_le_CODES t)

end Hstar.HuffmanCode
