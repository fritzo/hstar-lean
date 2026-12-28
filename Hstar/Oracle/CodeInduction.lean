module

public import Hstar.Oracle.RestrictedDomain
public import Hstar.Pomagma.CompletedHybridCodes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Domain guards, `WFIX SUBTERM_CODE`, and `PARA_CODE` on structural codes

Instantiates the `DomainGuard` / `RestrictedDomain` algebra on the 5-constructor
hybrid structural code `CompletedHybridCodes.codeShape` (`QBOT`, `QTOP`, `QJOIN`,
`QAPP`, and finite literal normal forms `INR x`). Proves localized `WFIX`
induction on the direct subterm relation `SubtermCode`, defines the 2-variable
functorial paramorphism `paraMap`, factors `codeGuard_para_induct` through
`WFIX subtermFilter`, and derives 5-constructor structural induction on `CODE`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic
open Hstar.HuffmanCode (CodeShape CodeTerm Val eqCode eq_code)
open Hstar.Pomagma.CompletedHybridCodes (codeShape QBOT QTOP QAPP QJOIN CODE)
open Restricted

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "PAIR" => embed (Algebra.denote Term.pair)

/-! ## Discrete testable base and guard for `CODE` -/

/-- The discrete testable base type for `CompletedHybridCodes.codeShape`. -/
def codeBase : DiscreteTestable (CodeTerm codeShape) :=
  DiscreteTestable.huffman trivial

/-- `codeBase.testOn` coincides with `CompletedHybridCodes.TESTCODE`. -/
theorem codeBase_testOn_eq : codeBase.testOn = Hstar.Pomagma.CompletedHybridCodes.TESTCODE := rfl

/-- The full domain guard on structural codes `CODE`. -/
def codeGuard : Completion :=
  guardOp codeBase.cast (embed codeBase.testOn)

theorem codeGuard_eq : codeGuard = guardOp CODE (embed Hstar.Pomagma.CompletedHybridCodes.TESTCODE) := rfl

theorem classifies_code :
    Classifies codeBase.toTestable (fun _ => True) (embed codeBase.testOn) :=
  classifies_testOn codeBase.toTestable

theorem codeGuard_le_iff {a b : Completion} :
    app codeGuard a ≤ app codeGuard b ↔
      ∀ t : CodeTerm codeShape, app a (embed t.code) ≤ app b (embed t.code) := by
  exact (classifies_code.guard_le_iff (a := a) (b := b)).trans
    ⟨fun h t => h t trivial, fun h t _ => h t⟩

theorem codeGuard_idem : comp codeGuard codeGuard = codeGuard :=
  classifies_code.guard_idem

theorem codeGuard_apply_code (f : Completion) (t : CodeTerm codeShape) :
    app (app codeGuard f) (embed t.code) = app f (embed t.code) :=
  classifies_code.guard_apply_encode f (x := t) trivial

/-! ## Exhaustive 5-constructor classification of `CodeTerm codeShape` -/

/-- Every structural code term of `codeShape` is one of the 5 constructors. -/
theorem codeTerm_cases (t : CodeTerm codeShape) :
    (t = .inl (.inl (.inl (.boolT (Bot.bot : Behavior) (Top.top : Behavior)))) ∧ t.code = QBOT) ∨
    (t = .inl (.inl (.inl (.boolF (Bot.bot : Behavior) (Top.top : Behavior)))) ∧ t.code = QTOP) ∨
    (∃ l r : CodeTerm codeShape, t = .inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r))) ∧
      t.code = Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code)))) ∨
    (∃ l r : CodeTerm codeShape, t = .inl (.inr (.bin (Algebra.denote .identity : Behavior) l r)) ∧
      t.code = Behavior.inl (Behavior.inr (Algebra.pair l.code r.code))) ∨
    (∃ i : Fin 3, t = .inr (.literal Hstar.Oracle.BohmSeparation.ikfLiteralBasis i) ∧
      t.code = Behavior.inr (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)) := by
  cases t with
  | inl x =>
    cases x with
    | inl y =>
      cases y with
      | inl z =>
        cases z with
        | boolT => exact .inl ⟨rfl, rfl⟩
        | boolF => exact .inr (.inl ⟨rfl, rfl⟩)
      | inr z =>
        cases z with
        | bin _ l r => exact .inr (.inr (.inl ⟨l, r, rfl, rfl⟩))
    | inr y =>
      cases y with
      | bin _ l r => exact .inr (.inr (.inr (.inl ⟨l, r, rfl, rfl⟩)))
  | inr x =>
    cases x with
    | literal _ i => exact .inr (.inr (.inr (.inr ⟨i, rfl, rfl⟩)))

/-! ## Direct subterm relation `SubtermCode` and `WFIX SUBTERM_CODE` -/

/-- Structural size of a `Val root s`. -/
def valSize {root : CodeShape} : {s : CodeShape} → Val root s → ℕ
  | _, .unit _ => 1
  | _, .bin _ l r => 1 + valSize l + valSize r
  | _, .boolT _ _ => 1
  | _, .boolF _ _ => 1
  | _, .none _ _ => 1
  | _, .some _ x => 1 + valSize x
  | _, .inl x => 1 + valSize x
  | _, .inr x => 1 + valSize x
  | _, .literal _ _ => 1

/-- Direct recursive subterm relation for any `HuffmanCode.Val`. -/
def SubtermVal {root : CodeShape} (y : CodeTerm root) : {s : CodeShape} → Val root s → Prop
  | _, .bin _ l r => y = l ∨ y = r
  | _, .some _ x => SubtermVal y x
  | _, .inl x => SubtermVal y x
  | _, .inr x => SubtermVal y x
  | _, _ => False

/-- Direct subterm relation on `CodeTerm codeShape`. -/
abbrev SubtermCode (y x : CodeTerm codeShape) : Prop := SubtermVal y x

theorem subtermVal_size_lt {root s : CodeShape} {y : CodeTerm root} {x : Val root s}
    (h : SubtermVal y x) : valSize y < valSize x := by
  induction x with
  | bin _ l r _ _ =>
    rcases h with rfl | rfl <;> simp only [valSize] <;> omega
  | some _ x ih =>
    have := ih h; simp only [valSize]; omega
  | inl x ih =>
    have := ih h; simp only [valSize]; omega
  | inr x ih =>
    have := ih h; simp only [valSize]; omega
  | unit _ | boolT _ _ | boolF _ _ | none _ _ | literal _ _ => exact h.elim

theorem wf_subtermCode : WellFounded SubtermCode :=
  Subrelation.wf (r := InvImage (· < ·) valSize) (fun h => subtermVal_size_lt h)
    (InvImage.wf valSize wellFounded_lt)

/-- Pure SKJ helper testing whether `y` equals either field of pair `p`. -/
def subtermPairCheck : Behavior :=
  lam2 (cst (Algebra.denote .j) ⋆
    (cst (eqCode codeShape) ⋆ v1 ⋆ (v0 ⋆ cst (Algebra.denote .k))) ⋆
    (cst (eqCode codeShape) ⋆ v1 ⋆ (v0 ⋆ cst Behavior.falseSelector)))

def subtermInlInl : Behavior :=
  lam2 (v0 ⋆ (cst (Algebra.denote .k) ⋆ cst ⊥) ⋆ (cst subtermPairCheck ⋆ v1))

def subtermInl : Behavior :=
  lam2 (v0 ⋆ (cst subtermInlInl ⋆ v1) ⋆ (cst subtermPairCheck ⋆ v1))

/-- Pure SKJ semiboolean relation `y x ↦ SubtermCode y x`. -/
def subtermCodeRel : Behavior :=
  lam2 (v0 ⋆ (cst subtermInl ⋆ v1) ⋆ (cst (Algebra.denote .k) ⋆ cst ⊥))

private theorem subtermPairCheck_apply (y l r : Behavior) :
    ap (ap subtermPairCheck y) (Algebra.pair l r) =
      ap (ap (eqCode codeShape) y) l ⊔ ap (ap (eqCode codeShape) y) r := by
  have h (a p : Behavior) :
      ap (ap subtermPairCheck a) p =
        ap (ap (eqCode codeShape) a) (ap p (Algebra.denote .k)) ⊔
          ap (ap (eqCode codeShape) a) (ap p Behavior.falseSelector) := by
    unfold subtermPairCheck; beta
  rw [h, Behavior.pair_k_apply, Behavior.pair_false_apply]

theorem representsRel_subtermCode :
    RepresentsRel codeBase.toTestable SubtermCode (embed subtermCodeRel) := by
  have htop (y x : Behavior) :
      ap (ap subtermCodeRel y) x =
        ap (ap x (ap subtermInl y)) (ap (Algebra.denote .k) ⊥) := by
    unfold subtermCodeRel; beta
  have h1 (y x : Behavior) :
      ap (ap subtermInl y) x =
        ap (ap x (ap subtermInlInl y)) (ap subtermPairCheck y) := by
    unfold subtermInl; beta
  have h2 (y x : Behavior) :
      ap (ap subtermInlInl y) x =
        ap (ap x (ap (Algebra.denote .k) ⊥)) (ap subtermPairCheck y) := by
    unfold subtermInlInl; beta
  intro y x
  rw [app_embed, app_embed]
  change embed (ap (ap subtermCodeRel y.code) x.code) =
    @ite _ (SubtermCode y x) (Classical.propDecidable _) I BOT
  rcases codeTerm_cases x with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨l, r, rfl, h⟩ | ⟨l, r, rfl, h⟩ | ⟨i, rfl, h⟩
  · rw [h, QBOT, htop, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inl_apply,
      Behavior.k_apply]
    exact (ite_eq_right (show ¬ SubtermCode y _ from id)).symm
  · rw [h, QTOP, htop, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inl_apply,
      Behavior.k_apply]
    exact (ite_eq_right (show ¬ SubtermCode y _ from id)).symm
  · rw [h, htop, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inr_apply,
      subtermPairCheck_apply, eq_code, eq_code, embed_sup]
    let node : CodeTerm codeShape := .inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r)))
    by_cases hl : y = l <;> by_cases hr : y = r
    · rw [ite_eq_left hl, ite_eq_left hr, sup_idem]
      exact (ite_eq_left (show SubtermCode y node from Or.inl hl)).symm
    · rw [ite_eq_left hl, ite_eq_right hr, sup_eq_left.mpr (embed_bot_le _)]
      exact (ite_eq_left (show SubtermCode y node from Or.inl hl)).symm
    · rw [ite_eq_right hl, ite_eq_left hr, sup_eq_right.mpr (embed_bot_le _)]
      exact (ite_eq_left (show SubtermCode y node from Or.inr hr)).symm
    · rw [ite_eq_right hl, ite_eq_right hr, sup_idem]
      exact (ite_eq_right (show ¬ SubtermCode y node from fun hc => Or.elim hc hl hr)).symm
  · rw [h, htop, Behavior.inl_apply, h1, Behavior.inr_apply,
      subtermPairCheck_apply, eq_code, eq_code, embed_sup]
    let node : CodeTerm codeShape := .inl (.inr (.bin (Algebra.denote .identity : Behavior) l r))
    by_cases hl : y = l <;> by_cases hr : y = r
    · rw [ite_eq_left hl, ite_eq_left hr, sup_idem]
      exact (ite_eq_left (show SubtermCode y node from Or.inl hl)).symm
    · rw [ite_eq_left hl, ite_eq_right hr, sup_eq_left.mpr (embed_bot_le _)]
      exact (ite_eq_left (show SubtermCode y node from Or.inl hl)).symm
    · rw [ite_eq_right hl, ite_eq_left hr, sup_eq_right.mpr (embed_bot_le _)]
      exact (ite_eq_left (show SubtermCode y node from Or.inr hr)).symm
    · rw [ite_eq_right hl, ite_eq_right hr, sup_idem]
      exact (ite_eq_right (show ¬ SubtermCode y node from fun hc => Or.elim hc hl hr)).symm
  · rw [h, htop, Behavior.inr_apply, Behavior.k_apply]
    exact (ite_eq_right (show ¬ SubtermCode y _ from id)).symm

/-- Filtered subterm call relation on `CODE` for `Restricted.fix`. -/
def subtermFilter : Completion :=
  filterRel codeBase.toTestable (embed subtermCodeRel)

/-- Localized `WFIX` lower bound on `CODE`. -/
theorem codeGuard_fix_le {s b : Completion}
    (hb : app codeGuard (app (op subtermFilter s) (app codeGuard b)) ≤ app codeGuard b) :
    fix subtermFilter (app codeGuard s) ≤ app codeGuard b :=
  guard_fix_le classifies_code hb

/-- Localized `WFIX` upper bound on `CODE`. -/
theorem le_codeGuard_fix {s a : Completion}
    (ha : app codeGuard a ≤ app codeGuard (app (op subtermFilter s) (app codeGuard a))) :
    app codeGuard a ≤ fix subtermFilter (app codeGuard s) :=
  le_guard_fix classifies_code representsRel_subtermCode (fun t _ => wf_subtermCode.apply t) ha

/-- Localized `WFIX` comparison rule on `CODE`. -/
theorem codeGuard_compare_via_fix {s a b : Completion}
    (ha : app codeGuard a ≤ app codeGuard (app (op subtermFilter s) (app codeGuard a)))
    (hb : app codeGuard (app (op subtermFilter s) (app codeGuard b)) ≤ app codeGuard b) :
    app codeGuard a ≤ app codeGuard b :=
  (le_codeGuard_fix ha).trans (codeGuard_fix_le hb)

/-! ## 2-variable functorial paramorphism `PARA_CODE` -/

/-- Pair each subterm in a binary node with its recursive value:
`f p ↦ PAIR (PAIR (p K) (f (p K))) (PAIR (p F) (f (p F)))`. -/
def paraPair : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆
    (cst (Algebra.denote .pair) ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
      (v1 ⋆ (v0 ⋆ cst (Algebra.denote .k)))) ⋆
    (cst (Algebra.denote .pair) ⋆ (v0 ⋆ cst Behavior.falseSelector) ⋆
      (v1 ⋆ (v0 ⋆ cst Behavior.falseSelector))))

def paraLeaf3 : Behavior :=
  lam1 (cst (Algebra.denote .inl) ⋆ (cst (Algebra.denote .inl) ⋆ (cst (Algebra.denote .inl) ⋆ v0)))

def paraJoinNode : Behavior :=
  lam2 (cst (Algebra.denote .inl) ⋆ (cst (Algebra.denote .inl) ⋆
    (cst (Algebra.denote .inr) ⋆ (cst paraPair ⋆ v1 ⋆ v0))))

def paraAppNode : Behavior :=
  lam2 (cst (Algebra.denote .inl) ⋆ (cst (Algebra.denote .inr) ⋆
    (cst paraPair ⋆ v1 ⋆ v0)))

def paraInlInl : Behavior :=
  lam2 (v0 ⋆ cst paraLeaf3 ⋆ (cst paraJoinNode ⋆ v1))

def paraInl : Behavior :=
  lam2 (v0 ⋆ (cst paraInlInl ⋆ v1) ⋆ (cst paraAppNode ⋆ v1))

/-- Functorial paramorphism map on `CODE`: leaves are unchanged; `QAPP l r` and
`QJOIN l r` map to `QAPP ⟨l, f l⟩ ⟨r, f r⟩` and `QJOIN ⟨l, f l⟩ ⟨r, f r⟩`. -/
def paraMapProg : Behavior :=
  lam2 (v0 ⋆ (cst paraInl ⋆ v1) ⋆ cst (Algebra.denote .inr))

/-- Completed functorial paramorphism map `paraMap f`. -/
def paraMap (f : Completion) : Completion :=
  app (embed paraMapProg) f

private theorem paraMap_qbot_pure (u : Behavior) :
    ap (ap paraMapProg u) QBOT = QBOT := by
  have h0 (x : Behavior) :
      ap (ap paraMapProg u) x = ap (ap x (ap paraInl u)) (Algebra.denote .inr) := by
    unfold paraMapProg; beta
  have h1 (x : Behavior) :
      ap (ap paraInl u) x = ap (ap x (ap paraInlInl u)) (ap paraAppNode u) := by
    unfold paraInl; beta
  have h2 (x : Behavior) :
      ap (ap paraInlInl u) x = ap (ap x paraLeaf3) (ap paraJoinNode u) := by
    unfold paraInlInl; beta
  have h3 (z : Behavior) :
      ap paraLeaf3 z = Behavior.inl (Behavior.inl (Behavior.inl z)) := by
    unfold paraLeaf3; beta
  rw [QBOT, h0, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inl_apply, h3]

theorem paraMap_qbot (f : Completion) : app (paraMap f) (embed QBOT) = embed QBOT := by
  unfold paraMap
  approximate_completion
  exact paraMap_qbot_pure _

theorem paraMap_qtop (f : Completion) : app (paraMap f) (embed QTOP) = embed QTOP := by
  unfold paraMap
  approximate_completion
  have h0 (u x : Behavior) :
      ap (ap paraMapProg u) x = ap (ap x (ap paraInl u)) (Algebra.denote .inr) := by
    unfold paraMapProg; beta
  have h1 (u x : Behavior) :
      ap (ap paraInl u) x = ap (ap x (ap paraInlInl u)) (ap paraAppNode u) := by
    unfold paraInl; beta
  have h2 (u x : Behavior) :
      ap (ap paraInlInl u) x = ap (ap x paraLeaf3) (ap paraJoinNode u) := by
    unfold paraInlInl; beta
  have h3 (z : Behavior) :
      ap paraLeaf3 z = Behavior.inl (Behavior.inl (Behavior.inl z)) := by
    unfold paraLeaf3; beta
  rw [QTOP, h0, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inl_apply, h3]

theorem paraMap_inr (f : Completion) (x : Behavior) :
    app (paraMap f) (embed (Behavior.inr x)) = embed (Behavior.inr x) := by
  unfold paraMap
  approximate_completion
  have h0 (u y : Behavior) :
      ap (ap paraMapProg u) y = ap (ap y (ap paraInl u)) (Algebra.denote .inr) := by
    unfold paraMapProg; beta
  rw [h0, Behavior.inr_apply]; rfl

theorem paraMap_qapp (f : Completion) (l r : Behavior) :
    app (paraMap f) (embed (Behavior.inl (Behavior.inr (Algebra.pair l r)))) =
      app INL (app INR (pair (pair (embed l) (app f (embed l)))
        (pair (embed r) (app f (embed r))))) := by
  unfold paraMap pair
  approximate_completion
  have h0 (u x : Behavior) :
      ap (ap paraMapProg u) x = ap (ap x (ap paraInl u)) (Algebra.denote .inr) := by
    unfold paraMapProg; beta
  have h1 (u x : Behavior) :
      ap (ap paraInl u) x = ap (ap x (ap paraInlInl u)) (ap paraAppNode u) := by
    unfold paraInl; beta
  have h2 (u p : Behavior) :
      ap (ap paraAppNode u) p = Behavior.inl (Behavior.inr (ap (ap paraPair u) p)) := by
    unfold paraAppNode; beta
  have h3 (u p : Behavior) :
      ap (ap paraPair u) p =
        Algebra.pair
          (Algebra.pair (ap p (Algebra.denote .k)) (ap u (ap p (Algebra.denote .k))))
          (Algebra.pair (ap p Behavior.falseSelector) (ap u (ap p Behavior.falseSelector))) := by
    unfold paraPair; beta
  rw [h0, Behavior.inl_apply, h1, Behavior.inr_apply, h2, h3, Behavior.pair_k_apply,
    Behavior.pair_false_apply]; rfl

theorem paraMap_qjoin (f : Completion) (l r : Behavior) :
    app (paraMap f) (embed (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair l r))))) =
      app INL (app INL (app INR (pair (pair (embed l) (app f (embed l)))
        (pair (embed r) (app f (embed r)))))) := by
  unfold paraMap pair
  approximate_completion
  have h0 (u x : Behavior) :
      ap (ap paraMapProg u) x = ap (ap x (ap paraInl u)) (Algebra.denote .inr) := by
    unfold paraMapProg; beta
  have h1 (u x : Behavior) :
      ap (ap paraInl u) x = ap (ap x (ap paraInlInl u)) (ap paraAppNode u) := by
    unfold paraInl; beta
  have h2 (u x : Behavior) :
      ap (ap paraInlInl u) x = ap (ap x paraLeaf3) (ap paraJoinNode u) := by
    unfold paraInlInl; beta
  have h3 (u p : Behavior) :
      ap (ap paraJoinNode u) p =
        Behavior.inl (Behavior.inl (Behavior.inr (ap (ap paraPair u) p))) := by
    unfold paraJoinNode; beta
  have h4 (u p : Behavior) :
      ap (ap paraPair u) p =
        Algebra.pair
          (Algebra.pair (ap p (Algebra.denote .k)) (ap u (ap p (Algebra.denote .k))))
          (Algebra.pair (ap p Behavior.falseSelector) (ap u (ap p Behavior.falseSelector))) := by
    unfold paraPair; beta
  rw [h0, Behavior.inl_apply, h1, Behavior.inl_apply, h2, Behavior.inr_apply, h3, h4,
    Behavior.pair_k_apply, Behavior.pair_false_apply]; rfl

/-- Converting a 2-variable `PARA_CODE` algebra `s` into a `Restricted.op` step
`x t ↦ s (paraMap t x)`. -/
def paraStepProg : Behavior := lam3 (v2 ⋆ (cst paraMapProg ⋆ v0 ⋆ v1))

def paraStep (s : Completion) : Completion := app (embed paraStepProg) s

theorem paraStep_apply (s x t : Completion) :
    app (app (paraStep s) x) t = app s (app (paraMap t) x) := by
  unfold paraStep paraMap
  approximate_completion
  unfold paraStepProg; beta

/-- On every canonical code `t`, `op subtermFilter (paraStep s) f` evaluates
exactly to `comp s (paraMap f)` (no `table` overhead on leaves, exact subterm
calls on binary nodes). -/
theorem op_paraStep_eq_comp_paraMap (s f : Completion) (t : CodeTerm codeShape) :
    app (app (op subtermFilter (paraStep s)) f) (embed t.code) =
      app (comp s (paraMap f)) (embed t.code) := by
  rw [op_apply, paraStep_apply, comp_apply]
  rcases codeTerm_cases t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨l, r, rfl, h⟩ | ⟨l, r, rfl, h⟩ | ⟨i, rfl, h⟩
  · rw [h, paraMap_qbot, paraMap_qbot]
  · rw [h, paraMap_qtop, paraMap_qtop]
  · rw [h, paraMap_qjoin, paraMap_qjoin, table_apply, table_apply]
    have hL : app (app subtermFilter (embed l.code))
        (embed (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code))))) = I := by
      have hr := filterRel_encode representsRel_subtermCode l
        (.inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r))))
      rw [ite_eq_left (show SubtermCode l
        (.inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r)))) from Or.inl rfl)] at hr
      exact hr
    have hR : app (app subtermFilter (embed r.code))
        (embed (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code))))) = I := by
      have hr := filterRel_encode representsRel_subtermCode r
        (.inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r))))
      rw [ite_eq_left (show SubtermCode r
        (.inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) l r)))) from Or.inr rfl)] at hr
      exact hr
    rw [hL, hR, identity_apply, identity_apply]
  · rw [h, paraMap_qapp, paraMap_qapp, table_apply, table_apply]
    have hL : app (app subtermFilter (embed l.code))
        (embed (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code)))) = I := by
      have hr := filterRel_encode representsRel_subtermCode l
        (.inl (.inr (.bin (Algebra.denote .identity : Behavior) l r)))
      rw [ite_eq_left (show SubtermCode l
        (.inl (.inr (.bin (Algebra.denote .identity : Behavior) l r))) from Or.inl rfl)] at hr
      exact hr
    have hR : app (app subtermFilter (embed r.code))
        (embed (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code)))) = I := by
      have hr := filterRel_encode representsRel_subtermCode r
        (.inl (.inr (.bin (Algebra.denote .identity : Behavior) l r)))
      rw [ite_eq_left (show SubtermCode r
        (.inl (.inr (.bin (Algebra.denote .identity : Behavior) l r))) from Or.inr rfl)] at hr
      exact hr
    rw [hL, hR, identity_apply, identity_apply]
  · rw [h, paraMap_inr, paraMap_inr]

/-- `paraMap` respects `codeGuard`:
`codeGuard (comp s (paraMap (codeGuard f))) = codeGuard (comp s (paraMap f))`. -/
theorem codeGuard_paraMap_guard (s f : Completion) :
    app codeGuard (comp s (paraMap (app codeGuard f))) =
      app codeGuard (comp s (paraMap f)) := by
  refine le_antisymm ?_ ?_ <;> rw [codeGuard_le_iff] <;> intro t <;>
    rw [comp_apply, comp_apply] <;>
    rcases codeTerm_cases t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨l, r, rfl, h⟩ | ⟨l, r, rfl, h⟩ | ⟨i, rfl, h⟩
  · rw [h, paraMap_qbot, paraMap_qbot]
  · rw [h, paraMap_qtop, paraMap_qtop]
  · rw [h, paraMap_qjoin, paraMap_qjoin, codeGuard_apply_code f l, codeGuard_apply_code f r]
  · rw [h, paraMap_qapp, paraMap_qapp, codeGuard_apply_code f l, codeGuard_apply_code f r]
  · rw [h, paraMap_inr, paraMap_inr]
  · rw [h, paraMap_qbot, paraMap_qbot]
  · rw [h, paraMap_qtop, paraMap_qtop]
  · rw [h, paraMap_qjoin, paraMap_qjoin, codeGuard_apply_code f l, codeGuard_apply_code f r]
  · rw [h, paraMap_qapp, paraMap_qapp, codeGuard_apply_code f l, codeGuard_apply_code f r]
  · rw [h, paraMap_inr, paraMap_inr]

/-- Upper half of 2-variable `PARA_CODE` induction (2 variables `a, s`), factored
directly through `fix subtermFilter (codeGuard (paraStep s))`. -/
theorem le_paraCode_fix {a s : Completion}
    (ha : app codeGuard a ≤ app codeGuard (comp s (paraMap a))) :
    app codeGuard a ≤ fix subtermFilter (app codeGuard (paraStep s)) := by
  apply le_codeGuard_fix
  rw [← codeGuard_paraMap_guard s a] at ha
  refine ha.trans ?_
  rw [codeGuard_le_iff]
  intro t
  rw [op_paraStep_eq_comp_paraMap]

/-- Lower half of 2-variable `PARA_CODE` induction (2 variables `b, s`), factored
directly through `fix subtermFilter (codeGuard (paraStep s))`. -/
theorem paraCode_fix_le {b s : Completion}
    (hb : app codeGuard (comp s (paraMap b)) ≤ app codeGuard b) :
    fix subtermFilter (app codeGuard (paraStep s)) ≤ app codeGuard b := by
  apply codeGuard_fix_le
  rw [← codeGuard_paraMap_guard s b] at hb
  refine le_trans ?_ hb
  rw [codeGuard_le_iff]
  intro t
  rw [op_paraStep_eq_comp_paraMap]

/-- 3-variable functorial paramorphism induction on `CODE`, factored through
`WFIX subtermFilter`:
`G a ≤ G (s ∘ paraMap a) ∧ G (s ∘ paraMap b) ≤ G b → G a ≤ G b`. -/
theorem codeGuard_para_induct {a b s : Completion}
    (ha : app codeGuard a ≤ app codeGuard (comp s (paraMap a)))
    (hb : app codeGuard (comp s (paraMap b)) ≤ app codeGuard b) :
    app codeGuard a ≤ app codeGuard b :=
  (le_paraCode_fix ha).trans (paraCode_fix_le hb)

/-- 5-constructor structural induction on `CODE` for arbitrary completed `a, b`. -/
theorem codeGuard_struct_induct {a b : Completion}
    (hqbot : app a (embed QBOT) ≤ app b (embed QBOT))
    (hqtop : app a (embed QTOP) ≤ app b (embed QTOP))
    (hlit : ∀ i : Fin 3,
      app a (embed (Behavior.inr (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i))) ≤
        app b (embed (Behavior.inr (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i))))
    (hqjoin : ∀ l r : CodeTerm codeShape,
      app a (embed l.code) ≤ app b (embed l.code) →
      app a (embed r.code) ≤ app b (embed r.code) →
      app a (app (app (embed QJOIN) (embed l.code)) (embed r.code)) ≤
        app b (app (app (embed QJOIN) (embed l.code)) (embed r.code)))
    (hqapp : ∀ l r : CodeTerm codeShape,
      app a (embed l.code) ≤ app b (embed l.code) →
      app a (embed r.code) ≤ app b (embed r.code) →
      app a (app (app (embed QAPP) (embed l.code)) (embed r.code)) ≤
        app b (app (app (embed QAPP) (embed l.code)) (embed r.code))) :
    app codeGuard a ≤ app codeGuard b := by
  rw [codeGuard_le_iff]
  intro t
  induction wf_subtermCode.apply t with
  | intro t _ ih =>
    rcases codeTerm_cases t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨l, r, rfl, h⟩ | ⟨l, r, rfl, h⟩ | ⟨i, rfl, h⟩
    · rw [h]; exact hqbot
    · rw [h]; exact hqtop
    · rw [h]
      have hq : app (app (embed QJOIN) (embed l.code)) (embed r.code) =
          embed (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code)))) := by
        rw [Hstar.Pomagma.CompletedHybridCodes.qjoin_apply, app_embed, app_embed, app_embed,
          app_embed, app_embed]; rfl
      rw [← hq]
      exact hqjoin l r (ih l (Or.inl rfl)) (ih r (Or.inr rfl))
    · rw [h]
      have hq : app (app (embed QAPP) (embed l.code)) (embed r.code) =
          embed (Behavior.inl (Behavior.inr (Algebra.pair l.code r.code))) := by
        rw [Hstar.Pomagma.CompletedHybridCodes.qapp_apply, app_embed, app_embed, app_embed,
          app_embed]; rfl
      rw [← hq]
      exact hqapp l r (ih l (Or.inl rfl)) (ih r (Or.inr rfl))
    · rw [h]; exact hlit i

end Hstar.Observation.Completion
