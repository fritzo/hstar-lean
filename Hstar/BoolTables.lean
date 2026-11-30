module

public import Hstar.Bool
public import Hstar.PureRange
public import Hstar.TypeClosure
public import Mathlib.Data.Fin.VecNotation
import Hstar.TopSequential
import Hstar.PureSequential

/-!
# The OR table on BOOL

An inhabitant of `BOOL -> BOOL -> BOOL` is determined by a table on the four
elements BOT, K, F, TOP. Every such table is monotone and sequential with
TOP as the error value. Exactly ten tables extend the classical truth table
of OR, and each of the ten has an explicit closed SKJ witness. The greatest is
the BOOL cast of Plotkin's parallel-or, `\x y. x K y | y K x`, and it lies
above every program, typed or untyped, that computes OR on K and F.
-/

@[expose] public section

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

def le : BoolVal → BoolVal → Bool
  | bot, _ | _, top | tt, tt | ff, ff => true
  | _, _ => false

def join : BoolVal → BoolVal → BoolVal
  | bot, b => b
  | a, bot => a
  | tt, tt => tt
  | ff, ff => ff
  | _, _ => top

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

/-- The parameters are the entries at `(BOT,K)`, `(BOT,TOP)`, `(K,BOT)`,
`(K,TOP)`, `(TOP,BOT)` and `(TOP,K)`; monotonicity forces the others. -/
def tableOf (p : Params) : BoolVal → BoolVal → BoolVal
  | .bot, .bot => .bot
  | .bot, .ff => .bot
  | .bot, .tt => p.1
  | .bot, .top => p.2.1
  | .ff, .bot => .bot
  | .ff, .ff => .ff
  | .ff, .tt => .tt
  | .ff, .top => .top
  | .tt, .bot => p.2.2.1
  | .tt, .ff => .tt
  | .tt, .tt => .tt
  | .tt, .top => p.2.2.2.1
  | .top, .bot => p.2.2.2.2.1
  | .top, .ff => .top
  | .top, .tt => p.2.2.2.2.2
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
/-- Each OR table with a join of two decision trees realizing it. -/
def witnesses : List (Params × Tree × Tree) :=
  [ ((.bot, .bot, .bot, .top, .top, .top),
      qx (qy (leaf .tt) (leaf .tt)) (qy (leaf .tt) (leaf .ff)), leaf .bot),
    ((.bot, .bot, .tt, .tt, .top, .top),
      qx (leaf .tt) (qy (leaf .tt) (leaf .ff)), leaf .bot),
    ((.bot, .bot, .tt, .top, .top, .top),
      qx (leaf .tt) (leaf .bot), qx (qy (leaf .bot) (leaf .bot)) (qy (leaf .tt) (leaf .ff))),
    ((.bot, .top, .bot, .top, .bot, .top),
      qy (qx (leaf .tt) (leaf .tt)) (qx (leaf .tt) (leaf .ff)), leaf .bot),
    ((.bot, .top, .bot, .top, .top, .top),
      qx (leaf .bot) (leaf .bot), qy (qx (leaf .tt) (leaf .tt)) (qx (leaf .tt) (leaf .ff))),
    ((.bot, .top, .tt, .top, .top, .top),
      qy (leaf .bot) (leaf .bot), qx (leaf .tt) (qy (leaf .tt) (leaf .ff))),
    ((.tt, .top, .bot, .top, .bot, .tt),
      qy (leaf .tt) (qx (leaf .tt) (leaf .ff)), leaf .bot),
    ((.tt, .top, .bot, .top, .bot, .top),
      qy (leaf .tt) (leaf .bot), qy (qx (leaf .bot) (leaf .bot)) (qx (leaf .tt) (leaf .ff))),
    ((.tt, .top, .bot, .top, .top, .top),
      qx (leaf .bot) (leaf .bot), qy (leaf .tt) (qx (leaf .tt) (leaf .ff))),
    ((.tt, .top, .tt, .top, .top, .top),
      qx (leaf .tt) (qy (leaf .tt) (leaf .ff)), qy (leaf .tt) (qx (leaf .tt) (leaf .ff))) ]

def orParams : List Params := witnesses.map Prod.fst

theorem orParams_length : orParams.length = 10 := rfl

theorem orParams_nodup : orParams.Nodup := by decide

def vals : List BoolVal := [.bot, .tt, .ff, .top]

theorem mem_vals (a : BoolVal) : a ∈ vals := by cases a <;> simp [vals]

/-- The covering pairs of the four-element order: `BOT` is below `K` and `F`,
which are below `TOP`. -/
def covers : List (BoolVal × BoolVal) := [(.bot, .tt), (.bot, .ff), (.tt, .top), (.ff, .top)]

/-- Monotonicity in each argument along covering pairs. By transitivity of `le` this
is equivalent to monotonicity in the product order, with 32 checks instead of 256. -/
def monoOK (g : BoolVal → BoolVal → BoolVal) : Bool :=
  vals.all fun x => covers.all fun c => le (g x c.1) (g x c.2) && le (g c.1 x) (g c.2 x)

def seqOK (g : BoolVal → BoolVal → BoolVal) : Bool :=
  vals.all fun x => vals.all fun y => vals.all fun x' => vals.all fun y' =>
    le (g x y) (g x' y') || (x != x' && g .top y' == .top) || (y != y' && g x' .top == .top)

theorem params_check :
    (vals.all fun a => vals.all fun b => vals.all fun c => vals.all fun d =>
      vals.all fun e => vals.all fun h =>
        !(monoOK (tableOf (a, b, c, d, e, h)) && seqOK (tableOf (a, b, c, d, e, h))) ||
          decide ((a, b, c, d, e, h) ∈ orParams)) = true := by
  decide +kernel

theorem witnesses_check :
    (witnesses.all fun w => vals.all fun u => vals.all fun v =>
      join (w.2.1.run u v) (w.2.2.run u v) == tableOf w.1 u v) = true := by
  decide +kernel

/-- `f` is an OR: it extends the classical truth table. -/
def ExtendsOr (g : BoolVal → BoolVal → BoolVal) : Prop :=
  g .tt .tt = .tt ∧ g .tt .ff = .tt ∧ g .ff .tt = .tt ∧ g .ff .ff = .ff

private theorem bot_of_le : ∀ w : BoolVal, le w .ff = true → le w .tt = true → w = .bot := by
  intro w; cases w <;> decide

private theorem top_of_le : ∀ w : BoolVal, le .ff w = true → le .tt w = true → w = .top := by
  intro w; cases w <;> decide

private theorem top_of_top_le : ∀ w : BoolVal, le .top w = true → w = .top := by
  intro w; cases w <;> decide

/-- Every inhabitant extending the truth table has one of the ten tables. -/
theorem or_table_mem {f : Behavior} {g : BoolVal → BoolVal → BoolVal}
    (h : HasTable f g) (hor : ExtendsOr g) :
    ∃ p ∈ orParams, g = tableOf p := by
  obtain ⟨tt_tt, tt_ff, ff_tt, ff_ff⟩ := hor
  have m := table_mono h
  have up (x y x' y' : BoolVal) (w : BoolVal) (hw : g x' y' = w)
      (hx : le x x' = true) (hy : le y y' = true) : le (g x y) w = true :=
    hw ▸ m x y x' y' hx hy
  have dn (x y x' y' : BoolVal) (w : BoolVal) (hw : g x y = w)
      (hx : le x x' = true) (hy : le y y' = true) : le w (g x' y') = true :=
    hw ▸ m x y x' y' hx hy
  have bb : g .bot .bot = .bot := bot_of_le _
    (up _ _ .ff .ff _ ff_ff rfl rfl) (up _ _ .tt .tt _ tt_tt rfl rfl)
  have bt : g .bot .ff = .bot := bot_of_le _
    (up _ _ .ff .ff _ ff_ff rfl rfl) (up _ _ .tt .ff _ tt_ff rfl rfl)
  have tb : g .ff .bot = .bot := bot_of_le _
    (up _ _ .ff .ff _ ff_ff rfl rfl) (up _ _ .ff .tt _ ff_tt rfl rfl)
  have tx : g .ff .top = .top := top_of_le _
    (dn .ff .ff _ _ _ ff_ff rfl rfl) (dn .ff .tt _ _ _ ff_tt rfl rfl)
  have xt : g .top .ff = .top := top_of_le _
    (dn .ff .ff _ _ _ ff_ff rfl rfl) (dn .tt .ff _ _ _ tt_ff rfl rfl)
  have xx : g .top .top = .top := top_of_top_le _
    (dn .ff .top _ _ _ tx rfl rfl)
  let p : Params := (g .bot .tt, g .bot .top, g .tt .bot, g .tt .top, g .top .bot, g .top .tt)
  have hg : g = tableOf p := by
    funext u v
    cases u <;> cases v <;> simp [tableOf, p, *]
  refine ⟨p, ?_, hg⟩
  have hm : monoOK (tableOf p) = true := by
    rw [← hg]
    simp only [monoOK, List.all_eq_true, Bool.and_eq_true]
    intro x _ c hc
    have hle : le c.1 c.2 = true := by
      simp only [covers, List.mem_cons] at hc
      rcases hc with h | h | h | h | h <;> simp_all [le]
    have hrefl : le x x = true := by cases x <;> rfl
    exact ⟨m _ _ _ _ hrefl hle, m _ _ _ _ hle hrefl⟩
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
theorem or_table_definable {p : Params} (hp : p ∈ orParams) :
    ∃ t : Term, app binCast (Algebra.denote t) = Algebra.denote t ∧
      HasTable (Algebra.denote t) (tableOf p) := by
  obtain ⟨⟨q, a, b⟩, hw, rfl⟩ := List.mem_map.mp hp
  refine ⟨witnessTerm a b, witnessTerm_fixed a b, ?_⟩
  have hc := witnesses_check
  simp only [List.all_eq_true, beq_iff_eq] at hc
  intro u v
  rw [witnessTerm_table a b u v]
  exact congrArg toB (hc _ hw u (mem_vals u) v (mem_vals v))

/-- The OR table: the inhabitants of `BOOL -> BOOL -> BOOL` that extend the
classical truth table have exactly the ten listed tables, and an inhabitant
is determined by its table. -/
theorem or_classification :
    orParams.length = 10 ∧ orParams.Nodup ∧
    (∀ f, app binCast f = f → ∀ g, HasTable f g → ExtendsOr g →
      ∃ p ∈ orParams, g = tableOf p) ∧
    (∀ p ∈ orParams, ExtendsOr (tableOf p) ∧
      ∃ t : Term, app binCast (Algebra.denote t) = Algebra.denote t ∧
        HasTable (Algebra.denote t) (tableOf p)) := by
  refine ⟨orParams_length, orParams_nodup, fun f _ g h hor => or_table_mem h hor,
    fun p hp => ⟨⟨rfl, rfl, rfl, rfl⟩, or_table_definable hp⟩⟩

/-! ## The greatest OR -/

/-- An untyped program that computes OR on the two classical booleans. -/
def ComputesOr (f : Behavior) : Prop :=
  app (app f tt.toB) tt.toB = tt.toB ∧ app (app f tt.toB) ff.toB = tt.toB ∧
    app (app f ff.toB) tt.toB = tt.toB ∧ app (app f ff.toB) ff.toB = ff.toB

/-- The table of parallel-or, returning TOP if either argument is TOP,
otherwise K if either is K, otherwise BOT if either is BOT, and otherwise F. -/
def greatestOrParams : Params := (.tt, .top, .tt, .top, .top, .top)

/-- Plotkin's parallel-or as an untyped join: `\x y. x K y | y K x`. -/
def parallelOrExpr : Expr (Fin 2) :=
  .app (.app (.const .j) (.app (.app (.var 1) (.const .k)) (.var 0)))
    (.app (.app (.var 0) (.const .k)) (.var 1))

def parallelOr : Term := Expr.abstractAll (n := 2) parallelOrExpr

theorem parallelOr_table : HasTable (Algebra.denote parallelOr) (tableOf greatestOrParams) := by
  intro u v
  have h := Expr.abstractAll_apply (n := 2) parallelOrExpr (![v.toB, u.toB] : Fin 2 → Behavior)
  have hl : (List.ofFn (![v.toB, u.toB] : Fin 2 → Behavior)).reverse = [u.toB, v.toB] := by
    simp [List.ofFn_succ]
  rw [hl] at h
  change app (app (Algebra.denote parallelOr) u.toB) v.toB =
    app (app (Algebra.denote .j) (app (app u.toB (Algebra.denote .k)) v.toB))
      (app (app v.toB (Algebra.denote .k)) u.toB) at h
  rw [h, j_apply]
  cases u <;> cases v <;>
    simp [tableOf, greatestOrParams, toB, bot_apply, top_apply, k_apply, falseSelector_apply]

/-- The BOOL cast of parallel-or. -/
def greatestOr : Term := .app binCastTerm parallelOr

theorem greatestOr_fixed :
    app binCast (Algebra.denote greatestOr) = Algebra.denote greatestOr := by
  change app binCast (app binCast _) = app binCast _
  exact isClosure_binCast.idempotent _

theorem greatestOr_table : HasTable (Algebra.denote greatestOr) (tableOf greatestOrParams) := by
  intro u v
  change app (app (app binCast (Algebra.denote parallelOr)) u.toB) v.toB = _
  rw [binCast_apply, boolCast_toB, boolCast_toB, parallelOr_table, boolCast_toB]

theorem eq_bot_of_le_tt_ff {w : Behavior} (ht : w ≤ tt.toB) (hf : w ≤ ff.toB) : w = ⊥ := by
  obtain ⟨a, ha⟩ := exists_boolCast_eq w
  have hat : le a .tt = true := le_of_toB_le (by
    rw [← ha, ← boolCast_toB tt]
    exact app_mono le_rfl ht)
  have haf : le a .ff = true := le_of_toB_le (by
    rw [← ha, ← boolCast_toB ff]
    exact app_mono le_rfl hf)
  have hbot : a = .bot := by
    revert hat haf
    cases a <;> decide
  apply le_bot_iff.mp
  have hw := isClosure_boolCast.extensive w
  rw [ha, hbot] at hw
  exact hw

private theorem computesOr_le_table {f : Behavior} (hf : ComputesOr f) (u v : BoolVal) :
    app (app f u.toB) v.toB ≤ (tableOf greatestOrParams u v).toB := by
  obtain ⟨h11, h12, h21, h22⟩ := hf
  have mono (u v u' v' : BoolVal) (hu : le u u' = true) (hv : le v v' = true) :
      app (app f u.toB) v.toB ≤ app (app f u'.toB) v'.toB :=
    app_mono (app_mono le_rfl (toB_le_of_le hu)) (toB_le_of_le hv)
  have below (u v a b c d : BoolVal) (hua : le u a = true) (hvb : le v b = true)
      (huc : le u c = true) (hvd : le v d = true)
      (hab : app (app f a.toB) b.toB = tt.toB) (hcd : app (app f c.toB) d.toB = ff.toB) :
      app (app f u.toB) v.toB = ⊥ :=
    eq_bot_of_le_tt_ff ((mono u v a b hua hvb).trans hab.le) ((mono u v c d huc hvd).trans hcd.le)
  cases u <;> cases v
  · exact (below .bot .bot .tt .tt .ff .ff rfl rfl rfl rfl h11 h22).le
  · exact (mono .bot .tt .tt .tt rfl rfl).trans h11.le
  · exact (below .bot .ff .tt .ff .ff .ff rfl rfl rfl rfl h12 h22).le
  · exact le_top
  · exact (mono .tt .bot .tt .tt rfl rfl).trans h11.le
  · exact h11.le
  · exact h12.le
  · exact le_top
  · exact (below .ff .bot .ff .tt .ff .ff rfl rfl rfl rfl h21 h22).le
  · exact h21.le
  · exact h22.le
  · exact le_top
  · exact le_top
  · exact le_top
  · exact le_top
  · exact le_top

/-- The BOOL cast of parallel-or is the greatest program computing OR on the
classical booleans. It lies above every untyped program that agrees with OR
on K and F. -/
theorem or_greatest :
    app binCast (Algebra.denote greatestOr) = Algebra.denote greatestOr ∧
      HasTable (Algebra.denote greatestOr) (tableOf greatestOrParams) ∧
      ComputesOr (Algebra.denote greatestOr) ∧
      ∀ f, ComputesOr f → f ≤ Algebra.denote greatestOr := by
  have hm := greatestOr_table
  refine ⟨greatestOr_fixed, hm, ⟨hm .tt .tt, hm .tt .ff, hm .ff .tt, hm .ff .ff⟩, fun f hf => ?_⟩
  apply le_of_app_le
  intro x
  apply le_of_app_le
  intro y
  obtain ⟨u, hu⟩ := exists_boolCast_eq x
  obtain ⟨v, hv⟩ := exists_boolCast_eq y
  have hx : x ≤ u.toB := hu ▸ isClosure_boolCast.extensive x
  have hy : y ≤ v.toB := hv ▸ isClosure_boolCast.extensive y
  have hmxy : app (app (Algebra.denote greatestOr) x) y = (tableOf greatestOrParams u v).toB := by
    rw [← greatestOr_fixed, binCast_apply, hu, hv, hm u v, boolCast_toB]
  rw [hmxy]
  exact (app_mono (app_mono le_rfl hx) hy).trans (computesOr_le_table hf u v)

/-! ## No greatest pure OR -/

/-- The left-first OR, `\x y. x K y`, as the pure term `S I (K K)`. -/
def leftOr : Term := .app (.app .s .identity) (.app .k .k)

/-- The right-first OR, `\x y. y K x`. -/
def rightOr : Term := .app (.app .s (.app .k (.app .s leftOr))) .k

theorem leftOr_apply (x y : Behavior) :
    app (app (Algebra.denote leftOr) x) y = app (app x (Algebra.denote .k)) y := by
  change app (app (app (app (Algebra.denote .s) (Algebra.denote .identity))
    (app (Algebra.denote .k) (Algebra.denote .k))) x) y = _
  have hs (f g x : Behavior) : app (app (app (Algebra.denote .s) f) g) x =
      app (app f x) (app g x) := Algebra.s_apply f g x
  rw [hs, Observation.Behavior.identity_apply, k_apply]

theorem rightOr_apply (x y : Behavior) :
    app (app (Algebra.denote rightOr) x) y = app (app y (Algebra.denote .k)) x := by
  change app (app (app (app (Algebra.denote .s) (app (Algebra.denote .k)
    (app (Algebra.denote .s) (Algebra.denote leftOr)))) (Algebra.denote .k)) x) y = _
  have hs (f g x : Behavior) : app (app (app (Algebra.denote .s) f) g) x =
      app (app f x) (app g x) := Algebra.s_apply f g x
  rw [hs, k_apply, hs, k_apply, leftOr_apply]

theorem leftOr_isPure : leftOr.IsPure :=
  ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial, trivial⟩

theorem rightOr_isPure : rightOr.IsPure :=
  ⟨⟨trivial, trivial, trivial, leftOr_isPure⟩, trivial⟩

theorem leftOr_computesOr : ComputesOr (Algebra.denote leftOr) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [leftOr_apply, toB, k_apply, falseSelector_apply]

theorem rightOr_computesOr : ComputesOr (Algebra.denote rightOr) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rightOr_apply, toB, k_apply, falseSelector_apply]

/-- No pure program computing OR lies above both classical ORs, so pure OR
has no greatest implementation. Join supplies one, by `or_greatest`. -/
theorem no_pure_or_above_both (t : Term) (ht : t.IsPure)
    (hc : ComputesOr (Algebra.denote t))
    (hl : Algebra.denote leftOr ≤ (Algebra.denote t : Behavior))
    (hr : Algebra.denote rightOr ≤ (Algebra.denote t : Behavior)) : False := by
  obtain ⟨h11, -, -, h22⟩ := hc
  have hbot : app (app (Algebra.denote t) ⊥) ⊥ = ⊥ := by
    apply eq_bot_of_le_tt_ff
    · rw [← h11]
      exact app_mono (app_mono le_rfl (toB_le_of_le (a := bot) rfl)) (toB_le_of_le (a := bot) rfl)
    · rw [← h22]
      exact app_mono (app_mono le_rfl (toB_le_of_le (a := bot) rfl)) (toB_le_of_le (a := bot) rfl)
  have hk : (Algebra.denote .k : Behavior) ≠ ⊥ := by
    intro h
    have := le_of_toB_le (a := tt) (b := bot) h.le
    simp [le] at this
  rcases pure_sequential t ht hbot with h | h
  · have hle := app_mono (app_mono hr (le_refl (⊥ : Behavior))) (le_refl (Algebra.denote .k : Behavior))
    rw [rightOr_apply, k_apply, h] at hle
    exact hk (le_bot_iff.mp hle)
  · have hle := app_mono (app_mono hl (le_refl (Algebra.denote .k : Behavior))) (le_refl (⊥ : Behavior))
    rw [leftOr_apply, k_apply, h] at hle
    exact hk (le_bot_iff.mp hle)

end Hstar.BoolTables
