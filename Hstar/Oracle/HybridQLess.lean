module

public import Hstar.Oracle.HuffmanCode
public import Hstar.Pomagma.Completed
import Hstar.Oracle.CompletedLimits

/-! # Stratified comparison oracle OLESS over shape-agnostic hybrid Huffman codes

Constructs the recursive stratified comparison oracle `OLESS` directly on any
sum-rooted `HuffmanCode.CodeShape` (including static Hybrid Literal-Huffman
codes with `APP INR x` normal-form literals) by conjugating `QLess`'s completed
oracle through a pure structural translator `toFree` and Kleene's second
recursion theorem (`Quoting.denote_fixTerm`).

Because every canonical `CodeTerm` evaluates to an oracle-free `Behavior`, the
contravariant left argument requires no `SKJDEFINABLE` guard, and `Closed OLESS`
follows immediately from `Completed.closed_app`.
-/

@[expose] public noncomputable section

namespace Hstar.Oracle.HybridQLess

open Observation Observation.Behavior HuffmanCode
open Hstar.ClosedLambda
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.TestingLogic (IsSemi rawSemi_fixed_iff)
open Hstar.Oracle.BohmSeparation (LiteralBasis foldJoin foldJoin_le_iff)
open Completion (embed app)

local notation "ap" => Behavior.app
local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "SEMI" => embed Behavior.rawSemi

/-! ## Pure translation from `CodeTerm` to free `PlotkinFlat` codes -/

/-- Exact closed `Term` spelling of a `CodeTerm`, matching `Val.denote`. -/
def toTerm {root s : CodeShape} : Val root s → Term
  | .unit v => termOf v
  | .bin op l r => .app (.app (termOf op) (toTerm l)) (toTerm r)
  | .boolT tv _ => termOf tv
  | .boolF _ fv => termOf fv
  | .none v _ => termOf v
  | .some _ x => toTerm x
  | .inl x => toTerm x
  | .inr x => toTerm x
  | .literal basis i => termOf (basis.testable.encode i)

theorem denote_toTerm {root s : CodeShape} (t : Val root s) :
    (Algebra.denote (toTerm t) : Behavior) = t.denote := by
  induction t with
  | unit v => exact denote_termOf v
  | bin op l r ihl ihr =>
      change ap (ap (Algebra.denote (termOf op)) (Algebra.denote (toTerm l)))
        (Algebra.denote (toTerm r)) = _
      rw [denote_termOf, ihl, ihr]; rfl
  | boolT tv _ => exact denote_termOf tv
  | boolF _ fv => exact denote_termOf fv
  | none v _ => exact denote_termOf v
  | some _ _ ih => exact ih
  | inl _ ih => exact ih
  | inr _ ih => exact ih
  | literal basis i => exact denote_termOf (basis.testable.encode i)

/-- Pure behavior mapping each literal `basis.testable.encode i` to its free code. -/
def toFreeLiteral {n : Nat} (basis : LiteralBasis n) : Behavior :=
  foldJoin ((List.finRange n).map fun i =>
    lam1 (cst basis.eq ⋆ cst (basis.testable.encode i) ⋆ v0 ⋆
      cst (PlotkinFlat.quote (termOf (basis.testable.encode i)))))

private theorem foldJoin_app (ls : List Behavior) (x : Behavior) :
    ap (foldJoin ls) x = foldJoin (ls.map fun f => ap f x) := by
  induction ls with
  | nil => exact Behavior.bot_apply x
  | cons f fs ih =>
      simp only [foldJoin, List.map_cons, Behavior.sup_app, ih]

theorem toFreeLiteral_encode {n : Nat} (basis : LiteralBasis n) (j : Fin n) :
    ap (toFreeLiteral basis) (basis.testable.encode j) =
      PlotkinFlat.quote (termOf (basis.testable.encode j)) := by
  unfold toFreeLiteral
  rw [foldJoin_app]
  apply le_antisymm
  · rw [foldJoin_le_iff]
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    rw [List.mem_map] at hf
    obtain ⟨i, _, rfl⟩ := hf
    have hb : ap (lam1 (cst basis.eq ⋆ cst (basis.testable.encode i) ⋆ v0 ⋆
        cst (PlotkinFlat.quote (termOf (basis.testable.encode i))))) (basis.testable.encode j) =
        ap (ap (ap basis.eq (basis.testable.encode i)) (basis.testable.encode j))
          (PlotkinFlat.quote (termOf (basis.testable.encode i))) := by beta
    rw [hb, basis.eq_spec i j]
    split_ifs with hij
    · subst hij; rw [Behavior.identity_apply]
    · rw [Behavior.bot_apply]; exact bot_le
  · have hmem : ap (lam1 (cst basis.eq ⋆ cst (basis.testable.encode j) ⋆ v0 ⋆
        cst (PlotkinFlat.quote (termOf (basis.testable.encode j))))) (basis.testable.encode j) ∈
        (((List.finRange n).map fun i =>
          lam1 (cst basis.eq ⋆ cst (basis.testable.encode i) ⋆ v0 ⋆
            cst (PlotkinFlat.quote (termOf (basis.testable.encode i))))).map
          fun f => ap f (basis.testable.encode j)) :=
      List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange j))
    have hle : ap (lam1 (cst basis.eq ⋆ cst (basis.testable.encode j) ⋆ v0 ⋆
        cst (PlotkinFlat.quote (termOf (basis.testable.encode j))))) (basis.testable.encode j) ≤
        foldJoin _ := (foldJoin_le_iff.mp le_rfl) _ hmem
    have hb : ap (lam1 (cst basis.eq ⋆ cst (basis.testable.encode j) ⋆ v0 ⋆
        cst (PlotkinFlat.quote (termOf (basis.testable.encode j))))) (basis.testable.encode j) =
        PlotkinFlat.quote (termOf (basis.testable.encode j)) := by
      have h1 : ap (lam1 (cst basis.eq ⋆ cst (basis.testable.encode j) ⋆ v0 ⋆
          cst (PlotkinFlat.quote (termOf (basis.testable.encode j))))) (basis.testable.encode j) =
          ap (ap (ap basis.eq (basis.testable.encode j)) (basis.testable.encode j))
            (PlotkinFlat.quote (termOf (basis.testable.encode j))) := by beta
      rw [h1, basis.eq_spec j j, ite_eq_left rfl, Behavior.identity_apply]
    rwa [hb] at hle

/-- Pair step for translating binary code nodes into `Quoting.QAPP` trees. -/
def toFreePair (op : Behavior) : Behavior :=
  lam2 (cst Quoting.QAPP ⋆
    (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote (termOf op)) ⋆ (v1 ⋆ (v0 ⋆ .const .k))) ⋆
    (v1 ⋆ (v0 ⋆ cst falseSelector)))

theorem toFreePair_apply (op e x y : Behavior) :
    ap (ap (toFreePair op) e) (Algebra.pair x y) =
      ap (ap Quoting.QAPP (ap (ap Quoting.QAPP (PlotkinFlat.quote (termOf op))) (ap e x))) (ap e y) := by
  unfold toFreePair
  have h1 : ap (ap (lam2 (cst Quoting.QAPP ⋆
      (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote (termOf op)) ⋆ (v1 ⋆ (v0 ⋆ .const .k))) ⋆
      (v1 ⋆ (v0 ⋆ cst falseSelector)))) e) (Algebra.pair x y) =
      ap (ap Quoting.QAPP (ap (ap Quoting.QAPP (PlotkinFlat.quote (termOf op)))
        (ap e (ap (Algebra.pair x y) (Algebra.denote .k)))))
        (ap e (ap (Algebra.pair x y) falseSelector)) := by beta
  rw [h1, Behavior.pair_k_apply, Behavior.pair_false_apply]

/-- Generic recursive translator from a `CodeShape` encoding to free `PlotkinFlat` codes. -/
def toFreeOf : CodeShape → Behavior
  | .unit v => lam2 (cst (PlotkinFlat.quote (termOf v)))
  | .bin op => toFreePair op
  | .bool tv fv => lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf tv)) ⋆ cst (PlotkinFlat.quote (termOf fv)))
  | .maybe nv r => lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf nv)) ⋆ (cst (toFreeOf r) ⋆ v1))
  | .sum l r => lam2 (v0 ⋆ (cst (toFreeOf l) ⋆ v1) ⋆ (cst (toFreeOf r) ⋆ v1))
  | .literal _ basis => lam2 (cst (toFreeLiteral basis) ⋆ v0)

def toFree (root : CodeShape) : Behavior := fixed (toFreeOf root)

theorem toFree_unfold (root : CodeShape) (x : Behavior) :
    ap (toFree root) x = ap (ap (toFreeOf root) (toFree root)) x := by
  conv_lhs => rw [toFree, fixed_unfold]
  rfl

private theorem toFree_val {root s : CodeShape} (t : Val root s) :
    ap (ap (toFreeOf s) (toFree root)) t.code = PlotkinFlat.quote (toTerm t) := by
  induction t with
  | unit v => unfold toFreeOf; beta
  | bin op l r ihl ihr =>
      rw [Val.code, toFreeOf, toFreePair_apply, toFree_unfold, toFree_unfold, ihl, ihr]
      rw [Quoting.QAPP_quote, Quoting.QAPP_quote]; rfl
  | boolT tv fv =>
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf tv)) ⋆ cst (PlotkinFlat.quote (termOf fv)))) (toFree root))
          (Algebra.denote .k) =
          ap (ap (Algebra.denote .k) (PlotkinFlat.quote (termOf tv))) (PlotkinFlat.quote (termOf fv)) := by beta
      rw [h, Behavior.k_apply]; rfl
  | boolF tv fv =>
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf tv)) ⋆ cst (PlotkinFlat.quote (termOf fv)))) (toFree root))
          falseSelector =
          ap (ap falseSelector (PlotkinFlat.quote (termOf tv))) (PlotkinFlat.quote (termOf fv)) := by beta
      rw [h, falseSelector_apply]; rfl
  | none nv r =>
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf nv)) ⋆ (cst (toFreeOf r) ⋆ v1))) (toFree root))
          (Algebra.denote .k) =
          ap (ap (Algebra.denote .k) (PlotkinFlat.quote (termOf nv))) (ap (toFreeOf r) (toFree root)) := by beta
      rw [h, Behavior.k_apply]; rfl
  | some nv x ih =>
      rename_i r
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ cst (PlotkinFlat.quote (termOf nv)) ⋆ (cst (toFreeOf r) ⋆ v1))) (toFree root))
          (Behavior.inr x.code) =
          ap (ap (Behavior.inr x.code) (PlotkinFlat.quote (termOf nv))) (ap (toFreeOf r) (toFree root)) := by beta
      rw [h, Behavior.inr_apply, ih]; rfl
  | inl x ih =>
      rename_i l r
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ (cst (toFreeOf l) ⋆ v1) ⋆ (cst (toFreeOf r) ⋆ v1))) (toFree root))
          (Behavior.inl x.code) =
          ap (ap (Behavior.inl x.code) (ap (toFreeOf l) (toFree root)))
            (ap (toFreeOf r) (toFree root)) := by beta
      rw [h, Behavior.inl_apply, ih]; rfl
  | inr x ih =>
      rename_i l r
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (v0 ⋆ (cst (toFreeOf l) ⋆ v1) ⋆ (cst (toFreeOf r) ⋆ v1))) (toFree root))
          (Behavior.inr x.code) =
          ap (ap (Behavior.inr x.code) (ap (toFreeOf l) (toFree root)))
            (ap (toFreeOf r) (toFree root)) := by beta
      rw [h, Behavior.inr_apply, ih]; rfl
  | literal basis i =>
      rw [Val.code, toFreeOf]
      have h : ap (ap (lam2 (cst (toFreeLiteral basis) ⋆ v0)) (toFree root))
          (basis.testable.encode i) = ap (toFreeLiteral basis) (basis.testable.encode i) := by beta
      rw [h, toFreeLiteral_encode]; rfl

theorem toFree_code {root : CodeShape} (t : CodeTerm root) :
    ap (toFree root) t.code = PlotkinFlat.quote (toTerm t) := by
  rw [toFree_unfold]
  exact toFree_val t

/-! ## Kleene-conjugated stratified oracle `OLESS` -/

/-- Pure wrapper: given `dCode`, free oracle `o`, and hybrid codes `x, y`,
guards with `TESTCODE`, translates via `toFree ∘ CODE`, and queries `o`. -/
def wrapGen (s : CodeShape) : Behavior :=
  lam4 (cst rawSemi ⋆
    ((cst (TESTCODE s) ⋆ v1) ⋆
      ((cst (TESTCODE s) ⋆ v0) ⋆
        (v2 ⋆ (cst (toFree s) ⋆ (cst (CODE s) ⋆ v1))
            ⋆ (cst Quoting.QAPP ⋆ v3 ⋆ (cst (toFree s) ⋆ (cst (CODE s) ⋆ v0)))))))

theorem wrapGen_apply (s : CodeShape) (d o x y : Behavior) :
    ap (ap (ap (ap (wrapGen s) d) o) x) y =
      ap rawSemi (ap (ap (TESTCODE s) x) (ap (ap (TESTCODE s) y)
        (ap (ap o (ap (toFree s) (ap (CODE s) x)))
          (ap (ap Quoting.QAPP d) (ap (toFree s) (ap (CODE s) y)))))) := by
  unfold wrapGen; beta

/-- `transGen s d m o = m (wrapGen s d o)`. -/
def transGen (s : CodeShape) : Behavior :=
  lam3 (v1 ⋆ (cst (wrapGen s) ⋆ v2 ⋆ v0))

theorem transGen_apply (s : CodeShape) (d m o : Behavior) :
    ap (ap (ap (transGen s) d) m) o = ap m (ap (ap (wrapGen s) d) o) := by
  unfold transGen; beta

/-- Kleene fixed point `d` satisfying `d m o = m (wrapGen s {d} o)`. -/
def transTerm (s : CodeShape) : Term := Quoting.fixTerm (transGen s)

def olessWrap (s : CodeShape) : Behavior := ap (wrapGen s) (PlotkinFlat.quote (transTerm s))

theorem olessWrap_apply (s : CodeShape) (o x y : Behavior) :
    ap (ap (ap (olessWrap s) o) x) y =
      ap rawSemi (ap (ap (TESTCODE s) x) (ap (ap (TESTCODE s) y)
        (ap (ap o (ap (toFree s) (ap (CODE s) x)))
          (ap (ap Quoting.QAPP (PlotkinFlat.quote (transTerm s))) (ap (toFree s) (ap (CODE s) y)))))) := by
  exact wrapGen_apply s (PlotkinFlat.quote (transTerm s)) o x y

theorem denote_transTerm_apply (s : CodeShape) (m o : Behavior) :
    ap (ap (Algebra.denote (transTerm s)) m) o = ap m (ap (olessWrap s) o) := by
  rw [transTerm, Quoting.denote_fixTerm]
  exact transGen_apply s (PlotkinFlat.quote (transTerm s)) m o

/-- The completed stratified comparison oracle `OLESS` on `CodeShape`. -/
def OLESS (s : CodeShape) : Completion :=
  app (embed (olessWrap s)) (Semiset.sem .oracle)

theorem closed_oless (s : CodeShape) : Hstar.Pomagma.Completed.Closed (OLESS s) :=
  Hstar.Pomagma.Completed.closed_app
    (Hstar.Pomagma.Completed.closed_embed (olessWrap s))
    ⟨.oracle, rfl⟩

/-! ## Laws for sum-rooted `CodeShape` in `Completion` -/

section SumShape

variable (l r : CodeShape)
local notation "S" => CodeShape.sum l r
local notation "CODE'" => embed (CODE S)
local notation "TESTCODE'" => embed (TESTCODE S)
local notation "EVAL'" => embed (eval S)

private theorem nonBin_sum : (CodeShape.sum l r).NonBin := trivial

private theorem rawSemi_bot' : ap rawSemi ⊥ = ⊥ :=
  (rawSemi_fixed_iff _).mpr (.inl rfl)

private theorem rawSemi_id' : ap rawSemi idB = idB :=
  (rawSemi_fixed_iff _).mpr (.inr (.inl rfl))

private theorem rawSemi_top' : ap rawSemi (Top.top : Behavior) = Top.top :=
  (rawSemi_fixed_iff _).mpr (.inr (.inr rfl))

private theorem rawSemi_idem' (x : Behavior) : ap rawSemi (ap rawSemi x) = ap rawSemi x :=
  (rawSemi_fixed_iff _).mpr (TestingLogic.isSemi_rawSemi x)

private theorem code_top_pure : ap (CODE S) (Top.top : Behavior) = Top.top :=
  le_antisymm le_top ((data (nonBin_sum l r)).isClosure.extensive _)

private theorem testcode_bot_pure : ap (TESTCODE S) ⊥ = ⊥ := by
  rw [TESTCODE, Behavior.comp_apply, code_bot_sum, test_bot]

private theorem testcode_top_pure : ap (TESTCODE S) (Top.top : Behavior) = Top.top := by
  rw [TESTCODE, Behavior.comp_apply, code_top_pure, test_top (nonBin_sum l r)]

private theorem code_idem_pure (x : Behavior) : ap (CODE S) (ap (CODE S) x) = ap (CODE S) x :=
  (data (nonBin_sum l r)).isClosure.idempotent x

private theorem testcode_code_pure (x : Behavior) :
    ap (TESTCODE S) (ap (CODE S) x) = ap (TESTCODE S) x := by
  rw [TESTCODE, Behavior.comp_apply, Behavior.comp_apply, code_idem_pure]

private theorem cast_code_pure (a : CodeTerm S) : ap (CODE S) a.code = a.code :=
  ((data (nonBin_sum l r)).total_encode a).1

private theorem testcode_code_val_pure (a : CodeTerm S) : ap (TESTCODE S) a.code = idB := by
  rw [TESTCODE, Behavior.comp_apply, cast_code_pure]
  exact ((data (nonBin_sum l r)).total_encode a).2

theorem oless_semi (x y : Completion) :
    app SEMI (app (app (OLESS S) x) y) = app (app (OLESS S) x) y := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  rw [olessWrap_apply, rawSemi_idem']

theorem oless_code_invar (x y : Completion) :
    app (app (OLESS S) (app CODE' x)) (app CODE' y) = app (app (OLESS S) x) y := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  rw [olessWrap_apply, olessWrap_apply, code_idem_pure, code_idem_pure,
    testcode_code_pure, testcode_code_pure]

theorem oless_bot_left : app (OLESS S) BOT = BOT := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  apply Behavior.ext; intro y
  rw [olessWrap_apply, testcode_bot_pure, Behavior.bot_apply, rawSemi_bot', Behavior.bot_apply]

theorem oless_top_left : app (OLESS S) TOP = TOP := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  apply Behavior.ext; intro y
  rw [olessWrap_apply, testcode_top_pure, Behavior.top_apply, rawSemi_top', Behavior.top_apply]

theorem oless_code_top_left {x : Completion} (hx : app CODE' x = TOP) :
    app (OLESS S) x = TOP := by
  have hcode1 : ∀ z : Completion, app (OLESS S) (app CODE' z) = app (OLESS S) z := by
    intro z
    unfold OLESS
    generalize Semiset.sem .oracle = o
    approximate_completion
    apply Behavior.ext; intro y
    rw [olessWrap_apply, olessWrap_apply, code_idem_pure, testcode_code_pure]
  rw [← hcode1 x, hx]
  exact oless_top_left l r

theorem oless_bot_right (a : CodeTerm S) :
    app (app (OLESS S) (embed a.code)) BOT = BOT := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  rw [olessWrap_apply, testcode_bot_pure, Behavior.bot_apply,
    testcode_code_val_pure, id_app, rawSemi_bot']

theorem oless_top_right (a : CodeTerm S) :
    app (app (OLESS S) (embed a.code)) TOP = TOP := by
  unfold OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  rw [olessWrap_apply, testcode_top_pure, Behavior.top_apply,
    testcode_code_val_pure, id_app, rawSemi_top']

theorem oless_code_top_right (a : CodeTerm S) {y : Completion} (hy : app CODE' y = TOP) :
    app (app (OLESS S) (embed a.code)) y = TOP := by
  rw [← oless_code_invar l r (embed a.code) y, hy]
  have ha : app CODE' (embed a.code) = embed a.code := by
    rw [Completion.app_embed, cast_code_pure]
  rw [ha]
  exact oless_top_right l r a

/-- Core reflection theorem: on canonical codes `a, m`, `OLESS a m` decides
`embed a.denote ≤ app (embed m.denote) (OLESS S)` as a `SEMI` verdict (`I` or `BOT`). -/
theorem oless_eval (a m : CodeTerm S) :
    app (app (OLESS S) (embed a.code)) (embed m.code) =
      QLess.verdict (embed a.denote ≤ app (embed m.denote) (OLESS S)) := by
  have hred : app (app (OLESS S) (embed a.code)) (embed m.code) =
      app SEMI (QLess.QLESS (PlotkinFlat.quote (toTerm a))
        (PlotkinFlat.quote (.app (transTerm S) (toTerm m)))) := by
    have hq : QLess.QLESS (PlotkinFlat.quote (toTerm a))
          (PlotkinFlat.quote (.app (transTerm S) (toTerm m))) =
        app (app (Semiset.sem .oracle) (embed (PlotkinFlat.quote (toTerm a))))
          (embed (PlotkinFlat.quote (.app (transTerm S) (toTerm m)))) := by
      change Semiset.sem (.app (.app .oracle (.const (PlotkinFlat.quote (toTerm a))))
        (.const (PlotkinFlat.quote (.app (transTerm S) (toTerm m))))) = _
      have hconst (b : Behavior) : Semiset.sem (.const b) = embed b := OTerm.osem_const b
      rw [Semiset.sem_app, Semiset.sem_app, hconst, hconst]
    rw [hq, OLESS]
    generalize Semiset.sem .oracle = o
    approximate_completion
    rw [olessWrap_apply, testcode_code_val_pure, testcode_code_val_pure,
      cast_code_pure, cast_code_pure, id_app, id_app,
      toFree_code, toFree_code, Quoting.QAPP_quote]
  rw [hred, QLess.QLESS_eq, denote_toTerm]
  have hsem : QLess.sem QLess.qlessTable (.app (transTerm S) (toTerm m)) =
      app (embed m.denote) (OLESS S) := by
    rw [QLess.sem, QLess.meaning,
      ← Completion.app_osem (QLess.directed_approx QLess.qlessTable),
      OTerm.osem_const, OLESS]
    change app (embed (ap (Algebra.denote (transTerm S)) (Algebra.denote (toTerm m))))
        (Semiset.sem .oracle) =
      app (embed m.denote) (app (embed (olessWrap S)) (Semiset.sem .oracle))
    rw [denote_toTerm]
    generalize Semiset.sem .oracle = o
    approximate_completion
    exact denote_transTerm_apply S m.denote _
  rw [hsem]
  unfold QLess.verdict
  split_ifs
  · rw [Completion.app_embed, rawSemi_id']
  · rw [Completion.app_embed, rawSemi_bot']

theorem oless_le_identity (a m : CodeTerm S) :
    app (app (OLESS S) (embed a.code)) (embed m.code) ≤ I := by
  rw [oless_eval]
  unfold QLess.verdict
  split_ifs
  · exact le_rfl
  · exact Completion.embed_bot_le _

end SumShape

end Hstar.Oracle.HybridQLess
