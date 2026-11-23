module

public import Hstar.Bool
public import Hstar.TypeClosure
public import Mathlib.Data.Fin.VecNotation
import Hstar.TopSequential

/-!
# The AND table on BOOL

An inhabitant of `BOOL -> BOOL -> BOOL` is determined by a table on the four
elements BOT, K, F, TOP. Every such table is monotone and sequential with
TOP as the error value. Exactly ten tables extend the classical truth table
of AND, and each of the ten has an explicit closed SKJ witness.
-/

@[expose] public section

set_option maxRecDepth 100000

namespace Hstar.BoolTables

open Observation Observation.Behavior TypeConstruction

inductive BoolVal
  | bot | tt | ff | top
  deriving DecidableEq, Repr

namespace BoolVal

def toB : BoolVal → Behavior
  | bot => ⊥
  | tt => Algebra.denote .k
  | ff => falseSelector
  | top => ⊤

def term : BoolVal → Term
  | bot => .bottom
  | tt => .k
  | ff => .app .k .identity
  | top => .top

theorem denote_term (a : BoolVal) : (Algebra.denote a.term : Behavior) = a.toB := by
  cases a
  · exact denote_bottom
  · rfl
  · rfl
  · exact denote_top

def le (a b : BoolVal) : Bool := a == b || a == bot || b == top

def join (a b : BoolVal) : BoolVal :=
  if a = bot then b else if b = bot then a else if a = b then a else top

def fst : BoolVal → Bool
  | tt | top => true
  | _ => false

def snd : BoolVal → Bool
  | ff | top => true
  | _ => false

theorem le_iff_signature : ∀ a b : BoolVal,
    le a b = true ↔ (a.fst = true → b.fst = true) ∧ (a.snd = true → b.snd = true) := by
  intro a b
  cases a <;> cases b <;> decide

theorem toB_fst (a : BoolVal) :
    app (app a.toB ⊤) ⊥ = if a.fst then ⊤ else ⊥ := by
  cases a <;> simp [toB, fst, bot_apply, top_apply, k_apply, falseSelector_apply]

theorem toB_snd (a : BoolVal) :
    app (app a.toB ⊥) ⊤ = if a.snd then ⊤ else ⊥ := by
  cases a <;> simp [toB, snd, bot_apply, top_apply, k_apply, falseSelector_apply]

theorem fst_iff (a : BoolVal) : a.fst = true ↔ app (app a.toB ⊤) ⊥ ≠ ⊥ := by
  rw [toB_fst]
  cases a <;> simp [fst, Behavior.bot_ne_top.symm]

theorem snd_iff (a : BoolVal) : a.snd = true ↔ app (app a.toB ⊥) ⊤ ≠ ⊥ := by
  rw [toB_snd]
  cases a <;> simp [snd, Behavior.bot_ne_top.symm]

theorem toB_le_of_le {a b : BoolVal} (h : le a b = true) : a.toB ≤ b.toB := by
  revert h
  cases a <;> cases b <;> simp [le, toB]

theorem le_of_toB_le {a b : BoolVal} (h : a.toB ≤ b.toB) : le a b = true := by
  rw [le_iff_signature, fst_iff, fst_iff, snd_iff, snd_iff]
  refine ⟨fun ha hb => ha (le_bot_iff.mp ?_), fun ha hb => ha (le_bot_iff.mp ?_)⟩
  · exact (app_mono (app_mono h le_rfl) le_rfl).trans hb.le
  · exact (app_mono (app_mono h le_rfl) le_rfl).trans hb.le

theorem eq_top_of_apply_bot (a : BoolVal) (h : app (app a.toB ⊥) ⊥ = ⊤) : a = top := by
  cases a
  · simp [toB, bot_apply] at h
  · simp [toB, k_apply] at h
  · simp [toB, falseSelector_apply] at h
  · rfl

theorem boolCast_toB (a : BoolVal) : app boolCast a.toB = a.toB := by
  cases a
  · exact boolCast_bot
  · exact boolCast_k
  · exact boolCast_false
  · exact boolCast_top

theorem exists_boolCast_eq (x : Behavior) : ∃ a : BoolVal, app boolCast x = a.toB := by
  rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with h | h | h | h
  · exact ⟨bot, h⟩
  · exact ⟨tt, h⟩
  · exact ⟨ff, h⟩
  · exact ⟨top, h⟩

theorem boolCast_sup (a b : BoolVal) : app boolCast (a.toB ⊔ b.toB) = (join a b).toB := by
  have hkf : (Algebra.denote .k : Behavior) ⊔ falseSelector = Algebra.denote .j := k_sup_false
  have hfk : falseSelector ⊔ (Algebra.denote .k : Behavior) = Algebra.denote .j := by
    rw [sup_comm, hkf]
  cases a <;> cases b <;>
    simp [join, toB, hkf, hfk, boolCast_join, boolCast_bot, boolCast_k, boolCast_false,
      boolCast_top]

end BoolVal

open BoolVal

/-- The closure `BOOL -> BOOL -> BOOL`. -/
def binCast : Behavior := arrow boolCast (arrow boolCast boolCast)

theorem isClosure_boolCast : IsClosure boolCast := closure_boolCast

theorem isClosure_binCast : IsClosure binCast :=
  isClosure_boolCast.arrow (isClosure_boolCast.arrow isClosure_boolCast)

theorem binCast_apply (f x y : Behavior) :
    app (app (app binCast f) x) y = app boolCast (app (app f (app boolCast x)) (app boolCast y)) := by
  rw [binCast, arrow_apply, arrow_apply]

/-- `f` acts on the four elements of BOOL by the table `g`. -/
def HasTable (f : Behavior) (g : BoolVal → BoolVal → BoolVal) : Prop :=
  ∀ u v, app (app f u.toB) v.toB = (g u v).toB

theorem exists_table {f : Behavior} (hf : app binCast f = f) : ∃ g, HasTable f g := by
  have h (u v : BoolVal) : ∃ w : BoolVal, app (app f u.toB) v.toB = w.toB := by
    obtain ⟨w, hw⟩ := exists_boolCast_eq (app (app f (app boolCast u.toB)) (app boolCast v.toB))
    refine ⟨w, ?_⟩
    rw [← hf, binCast_apply, hw]
  choose g hg using h
  exact ⟨g, hg⟩

/-- An inhabitant of `BOOL -> BOOL -> BOOL` is determined by its table. -/
theorem inhabitant_ext {f f' : Behavior} {g : BoolVal → BoolVal → BoolVal}
    (hf : app binCast f = f) (hf' : app binCast f' = f')
    (h : HasTable f g) (h' : HasTable f' g) : f = f' := by
  apply Behavior.ext
  intro x
  apply Behavior.ext
  intro y
  obtain ⟨u, hu⟩ := exists_boolCast_eq x
  obtain ⟨v, hv⟩ := exists_boolCast_eq y
  rw [← hf, ← hf', binCast_apply, binCast_apply, hu, hv, h u v, h' u v]

theorem table_mono {f : Behavior} {g : BoolVal → BoolVal → BoolVal} (h : HasTable f g)
    (x y x' y' : BoolVal) (hx : le x x' = true) (hy : le y y' = true) :
    le (g x y) (g x' y') = true := by
  apply le_of_toB_le
  rw [← h, ← h]
  exact app_mono (app_mono le_rfl (toB_le_of_le hx)) (toB_le_of_le hy)

/-- Every table is sequential, with TOP as the error value. -/
theorem table_sequential {f : Behavior} {g : BoolVal → BoolVal → BoolVal} (h : HasTable f g)
    (x y x' y' : BoolVal) :
    le (g x y) (g x' y') = true ∨ (x ≠ x' ∧ g top y' = top) ∨ (y ≠ y' ∧ g x' top = top) := by
  have step (a b : Behavior) (ha : a = ⊥ ∨ a = ⊤) (hb : b = ⊥ ∨ b = ⊤)
      (hne : app (app (g x y).toB a) b ≠ ⊥) :
      app (app (g x' y').toB a) b ≠ ⊥ ∨ (x ≠ x' ∧ g top y' = top) ∨ (y ≠ y' ∧ g x' top = top) := by
    have hs := top_sequential f x.toB y.toB x'.toB y'.toB a b ha hb (by
      change app (app (app (app f x.toB) y.toB) a) b ≠ ⊥
      rwa [h])
    rcases hs with hs | ⟨hne', hs⟩ | ⟨hne', hs⟩
    · left
      change app (app (app (app f x'.toB) y'.toB) a) b ≠ ⊥ at hs
      rwa [h] at hs
    · refine Or.inr (Or.inl ⟨fun he => hne' (he ▸ rfl), ?_⟩)
      change app (app (app (app f (⊤ : Behavior)) y'.toB) ⊥) ⊥ = ⊤ at hs
      have ht := h top y'
      change app (app f (⊤ : Behavior)) y'.toB = _ at ht
      rw [ht] at hs
      exact eq_top_of_apply_bot _ hs
    · refine Or.inr (Or.inr ⟨fun he => hne' (he ▸ rfl), ?_⟩)
      change app (app (app (app f x'.toB) (⊤ : Behavior)) ⊥) ⊥ = ⊤ at hs
      have ht := h x' top
      change app (app f x'.toB) (⊤ : Behavior) = _ at ht
      rw [ht] at hs
      exact eq_top_of_apply_bot _ hs
  by_cases halt : (x ≠ x' ∧ g top y' = top) ∨ (y ≠ y' ∧ g x' top = top)
  · exact Or.inr halt
  left
  rw [le_iff_signature, fst_iff, fst_iff, snd_iff, snd_iff]
  constructor
  · intro hne
    exact (step ⊤ ⊥ (Or.inr rfl) (Or.inl rfl) hne).resolve_right halt
  · intro hne
    exact (step ⊥ ⊤ (Or.inl rfl) (Or.inr rfl) hne).resolve_right halt

/-! ## The ten tables -/

abbrev Params := BoolVal × BoolVal × BoolVal × BoolVal × BoolVal × BoolVal

/-- The parameters are the entries at `(BOT,F)`, `(BOT,TOP)`, `(F,BOT)`,
`(F,TOP)`, `(TOP,BOT)` and `(TOP,F)`; monotonicity forces the others. -/
def tableOf (p : Params) : BoolVal → BoolVal → BoolVal
  | .bot, .bot => .bot
  | .bot, .tt => .bot
  | .bot, .ff => p.1
  | .bot, .top => p.2.1
  | .tt, .bot => .bot
  | .tt, .tt => .tt
  | .tt, .ff => .ff
  | .tt, .top => .top
  | .ff, .bot => p.2.2.1
  | .ff, .tt => .ff
  | .ff, .ff => .ff
  | .ff, .top => p.2.2.2.1
  | .top, .bot => p.2.2.2.2.1
  | .top, .tt => .top
  | .top, .ff => p.2.2.2.2.2
  | .top, .top => .top

inductive Tree
  | leaf (c : BoolVal)
  | qx (a b : Tree)
  | qy (a b : Tree)

def Tree.run : Tree → BoolVal → BoolVal → BoolVal
  | .leaf c, _, _ => c
  | .qx a b, u, v => match u with
    | .bot => .bot
    | .tt => a.run u v
    | .ff => b.run u v
    | .top => .top
  | .qy a b, u, v => match v with
    | .bot => .bot
    | .tt => a.run u v
    | .ff => b.run u v
    | .top => .top

def Tree.expr : Tree → Expr (Fin 2)
  | .leaf c => .const c.term
  | .qx a b => .app (.app (.var 1) a.expr) b.expr
  | .qy a b => .app (.app (.var 0) a.expr) b.expr

open Tree in
/-- Each AND table with a join of two decision trees realizing it. -/
def witnesses : List (Params × Tree × Tree) :=
  [ ((.bot, .bot, .bot, .top, .top, .top),
      qx (qy (leaf .tt) (leaf .ff)) (qy (leaf .ff) (leaf .ff)), leaf .bot),
    ((.bot, .bot, .ff, .ff, .top, .top),
      qx (qy (leaf .tt) (leaf .ff)) (leaf .ff), leaf .bot),
    ((.bot, .bot, .ff, .top, .top, .top),
      qx (leaf .bot) (leaf .ff), qx (qy (leaf .tt) (leaf .ff)) (qy (leaf .bot) (leaf .bot))),
    ((.bot, .top, .bot, .top, .bot, .top),
      qy (qx (leaf .tt) (leaf .ff)) (qx (leaf .ff) (leaf .ff)), leaf .bot),
    ((.bot, .top, .bot, .top, .top, .top),
      qx (leaf .bot) (leaf .bot), qy (qx (leaf .tt) (leaf .ff)) (qx (leaf .ff) (leaf .ff))),
    ((.bot, .top, .ff, .top, .top, .top),
      qy (leaf .bot) (leaf .bot), qx (qy (leaf .tt) (leaf .ff)) (leaf .ff)),
    ((.ff, .top, .bot, .top, .bot, .ff),
      qy (qx (leaf .tt) (leaf .ff)) (leaf .ff), leaf .bot),
    ((.ff, .top, .bot, .top, .bot, .top),
      qy (leaf .bot) (leaf .ff), qy (qx (leaf .tt) (leaf .ff)) (qx (leaf .bot) (leaf .bot))),
    ((.ff, .top, .bot, .top, .top, .top),
      qx (leaf .bot) (leaf .bot), qy (qx (leaf .tt) (leaf .ff)) (leaf .ff)),
    ((.ff, .top, .ff, .top, .top, .top),
      qx (leaf .bot) (leaf .ff), qy (qx (leaf .tt) (leaf .bot)) (leaf .ff)) ]

def andParams : List Params := witnesses.map Prod.fst

theorem andParams_length : andParams.length = 10 := rfl

theorem andParams_nodup : andParams.Nodup := by decide

def vals : List BoolVal := [.bot, .tt, .ff, .top]

theorem mem_vals (a : BoolVal) : a ∈ vals := by cases a <;> simp [vals]

def monoOK (g : BoolVal → BoolVal → BoolVal) : Bool :=
  vals.all fun x => vals.all fun y => vals.all fun x' => vals.all fun y' =>
    !(le x x' && le y y') || le (g x y) (g x' y')

def seqOK (g : BoolVal → BoolVal → BoolVal) : Bool :=
  vals.all fun x => vals.all fun y => vals.all fun x' => vals.all fun y' =>
    le (g x y) (g x' y') || (x != x' && g .top y' == .top) || (y != y' && g x' .top == .top)

theorem params_check :
    (vals.all fun a => vals.all fun b => vals.all fun c => vals.all fun d =>
      vals.all fun e => vals.all fun h =>
        !(monoOK (tableOf (a, b, c, d, e, h)) && seqOK (tableOf (a, b, c, d, e, h))) ||
          decide ((a, b, c, d, e, h) ∈ andParams)) = true := by
  decide +kernel

theorem witnesses_check :
    (witnesses.all fun w => vals.all fun u => vals.all fun v =>
      join (w.2.1.run u v) (w.2.2.run u v) == tableOf w.1 u v) = true := by
  decide +kernel

/-- `f` is an AND: it extends the classical truth table. -/
def ExtendsAnd (g : BoolVal → BoolVal → BoolVal) : Prop :=
  g .tt .tt = .tt ∧ g .tt .ff = .ff ∧ g .ff .tt = .ff ∧ g .ff .ff = .ff

private theorem bot_of_le : ∀ w : BoolVal, le w .tt = true → le w .ff = true → w = .bot := by
  intro w; cases w <;> decide

private theorem top_of_le : ∀ w : BoolVal, le .tt w = true → le .ff w = true → w = .top := by
  intro w; cases w <;> decide

private theorem top_of_top_le : ∀ w : BoolVal, le .top w = true → w = .top := by
  intro w; cases w <;> decide

/-- Every inhabitant extending the truth table has one of the ten tables. -/
theorem and_table_mem {f : Behavior} {g : BoolVal → BoolVal → BoolVal}
    (h : HasTable f g) (hand : ExtendsAnd g) :
    ∃ p ∈ andParams, g = tableOf p := by
  obtain ⟨tt_tt, tt_ff, ff_tt, ff_ff⟩ := hand
  have m := table_mono h
  have up (x y x' y' : BoolVal) (w : BoolVal) (hw : g x' y' = w)
      (hx : le x x' = true) (hy : le y y' = true) : le (g x y) w = true :=
    hw ▸ m x y x' y' hx hy
  have dn (x y x' y' : BoolVal) (w : BoolVal) (hw : g x y = w)
      (hx : le x x' = true) (hy : le y y' = true) : le w (g x' y') = true :=
    hw ▸ m x y x' y' hx hy
  have bb : g .bot .bot = .bot := bot_of_le _
    (up _ _ .tt .tt _ tt_tt rfl rfl) (up _ _ .ff .ff _ ff_ff rfl rfl)
  have bt : g .bot .tt = .bot := bot_of_le _
    (up _ _ .tt .tt _ tt_tt rfl rfl) (up _ _ .ff .tt _ ff_tt rfl rfl)
  have tb : g .tt .bot = .bot := bot_of_le _
    (up _ _ .tt .tt _ tt_tt rfl rfl) (up _ _ .tt .ff _ tt_ff rfl rfl)
  have tx : g .tt .top = .top := top_of_le _
    (dn .tt .tt _ _ _ tt_tt rfl rfl) (dn .tt .ff _ _ _ tt_ff rfl rfl)
  have xt : g .top .tt = .top := top_of_le _
    (dn .tt .tt _ _ _ tt_tt rfl rfl) (dn .ff .tt _ _ _ ff_tt rfl rfl)
  have xx : g .top .top = .top := top_of_top_le _
    (dn .tt .top _ _ _ tx rfl rfl)
  let p : Params := (g .bot .ff, g .bot .top, g .ff .bot, g .ff .top, g .top .bot, g .top .ff)
  have hg : g = tableOf p := by
    funext u v
    cases u <;> cases v <;> simp [tableOf, p, *]
  refine ⟨p, ?_, hg⟩
  have hm : monoOK (tableOf p) = true := by
    rw [← hg]
    simp only [monoOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    intro x _ y _ x' _ y' _
    by_cases hx : le x x' = true
    · by_cases hy : le y y' = true
      · exact Or.inr (m _ _ _ _ hx hy)
      · exact Or.inl (Or.inr (by simpa using hy))
    · exact Or.inl (Or.inl (by simpa using hx))
  have hs : seqOK (tableOf p) = true := by
    rw [← hg]
    simp only [seqOK, List.all_eq_true]
    intro x _ y _ x' _ y' _
    rcases table_sequential h x y x' y' with hl | ⟨hx, ht⟩ | ⟨hy, ht⟩
    · simp [hl]
    · simp [hx, ht]
    · simp [hy, ht]
  have hc := params_check
  simp only [List.all_eq_true] at hc
  have := hc _ (mem_vals p.1) _ (mem_vals p.2.1) _ (mem_vals p.2.2.1) _ (mem_vals p.2.2.2.1) _
    (mem_vals p.2.2.2.2.1) _ (mem_vals p.2.2.2.2.2)
  simpa [hm, hs] using this

/-! ## Definability -/

theorem Tree.eval_expr (t : Tree) (u v : BoolVal) :
    Algebra.eval (![v.toB, u.toB] : Fin 2 → Behavior) t.expr = (t.run u v).toB := by
  induction t with
  | leaf c =>
    change (Algebra.denote c.term : Behavior) = c.toB
    exact denote_term c
  | qx a b iha ihb =>
    change app (app u.toB (Algebra.eval _ a.expr)) (Algebra.eval _ b.expr) = _
    rw [iha, ihb]
    cases u <;> simp [Tree.run, toB, bot_apply, top_apply, k_apply, falseSelector_apply]
  | qy a b iha ihb =>
    change app (app v.toB (Algebra.eval _ a.expr)) (Algebra.eval _ b.expr) = _
    rw [iha, ihb]
    cases v <;> simp [Tree.run, toB, bot_apply, top_apply, k_apply, falseSelector_apply]

def rawTerm (a b : Tree) : Term :=
  Expr.abstractAll (n := 2) (.app (.app (.const .j) a.expr) b.expr)

theorem rawTerm_apply (a b : Tree) (u v : BoolVal) :
    app (app (Algebra.denote (rawTerm a b)) u.toB) v.toB =
      (a.run u v).toB ⊔ (b.run u v).toB := by
  have h := Expr.abstractAll_apply (n := 2)
    (.app (.app (.const .j) a.expr) b.expr) (![v.toB, u.toB] : Fin 2 → Behavior)
  have hl : (List.ofFn (![v.toB, u.toB] : Fin 2 → Behavior)).reverse = [u.toB, v.toB] := by
    simp [List.ofFn_succ]
  rw [hl] at h
  change app (app (Algebra.denote (rawTerm a b)) u.toB) v.toB =
    app (app (Algebra.denote .j) (Algebra.eval _ a.expr)) (Algebra.eval _ b.expr) at h
  rw [h, Tree.eval_expr, Tree.eval_expr, j_apply]

def binCastTerm : Term :=
  .app (.app .typeArrow .boolCast) (.app (.app .typeArrow .boolCast) .boolCast)

theorem denote_binCastTerm : (Algebra.denote binCastTerm : Behavior) = binCast := rfl

/-- The closed SKJ term of a witness. -/
def witnessTerm (a b : Tree) : Term := .app binCastTerm (rawTerm a b)

theorem witnessTerm_fixed (a b : Tree) :
    app binCast (Algebra.denote (witnessTerm a b)) = Algebra.denote (witnessTerm a b) := by
  change app binCast (app binCast _) = app binCast _
  exact isClosure_binCast.idempotent _

theorem witnessTerm_table (a b : Tree) :
    HasTable (Algebra.denote (witnessTerm a b)) (fun u v => join (a.run u v) (b.run u v)) := by
  intro u v
  change app (app (app binCast (Algebra.denote (rawTerm a b))) u.toB) v.toB = _
  rw [binCast_apply, boolCast_toB, boolCast_toB, rawTerm_apply, boolCast_sup]

/-- Each of the ten tables is realized by a closed SKJ inhabitant. -/
theorem and_table_definable {p : Params} (hp : p ∈ andParams) :
    ∃ t : Term, app binCast (Algebra.denote t) = Algebra.denote t ∧
      HasTable (Algebra.denote t) (tableOf p) := by
  obtain ⟨⟨q, a, b⟩, hw, rfl⟩ := List.mem_map.mp hp
  refine ⟨witnessTerm a b, witnessTerm_fixed a b, ?_⟩
  have hc := witnesses_check
  simp only [List.all_eq_true, beq_iff_eq] at hc
  intro u v
  rw [witnessTerm_table a b u v]
  exact congrArg toB (hc _ hw u (mem_vals u) v (mem_vals v))

/-- The AND table: the inhabitants of `BOOL -> BOOL -> BOOL` that extend the
classical truth table have exactly the ten listed tables, and an inhabitant
is determined by its table. -/
theorem and_classification :
    andParams.length = 10 ∧ andParams.Nodup ∧
    (∀ f, app binCast f = f → ∀ g, HasTable f g → ExtendsAnd g →
      ∃ p ∈ andParams, g = tableOf p) ∧
    (∀ p ∈ andParams, ExtendsAnd (tableOf p) ∧
      ∃ t : Term, app binCast (Algebra.denote t) = Algebra.denote t ∧
        HasTable (Algebra.denote t) (tableOf p)) := by
  refine ⟨andParams_length, andParams_nodup, fun f _ g h hand => and_table_mem h hand,
    fun p hp => ⟨⟨rfl, rfl, rfl, rfl⟩, and_table_definable hp⟩⟩

end Hstar.BoolTables
