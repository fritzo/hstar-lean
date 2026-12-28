module

public import Hstar.SystemF.Totality
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder

/-! # Untyped type families for relational certificates

A family reads a stack of types. Composition with the tail weakens it,
and composition with a push substitutes for its newest variable. A binder
packages a function of the next token. Only the semantic argument uses
atomic tokens for arbitrary binary relations on pure behaviors.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Family

open Observation
open Completion (embed app comp pair)
open SystemF.Certificate (Rel val headT tailT bindT arrow)
open PartrecCompiler (num natTest natTest_num encodeTerm encodeTerm_injective)
open ClosedLambda (termOf denote_termOf)

local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "BIND" => embed (val bindT)
local notation "HD" => embed (val headT)
local notation "TL" => embed (val tailT)
local notation "S" => embed (Algebra.denote Term.s)
local notation "I" => embed (Algebra.denote Term.identity)

theorem hd_pair (x y : Completion) : app HD (pair x y) = x := by
  unfold pair
  approximate_completion
  exact SystemF.Certificate.head_pair _ _

theorem tl_pair (x y : Completion) : app TL (pair x y) = y := by
  unfold pair
  approximate_completion
  exact SystemF.Certificate.tail_pair _ _

theorem pair_eq {x y u v : Completion} : pair x y = pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by rw [← hd_pair x y, h, hd_pair], by rw [← tl_pair x y, h, tl_pair]⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem bind_apply (f e x : Completion) :
    app (app (app BIND f) e) x = app f (pair x e) := by
  unfold pair
  approximate_completion
  exact SystemF.Certificate.bind_apply _ _ _

def index (x : Behavior) := encodeTerm (termOf x)

private theorem index_injective : Function.Injective index := by
  intro x y h
  exact (denote_termOf x).symm.trans
    ((congrArg (Algebra.denote (D := Behavior)) (encodeTerm_injective h)).trans (denote_termOf y))

/-- Encode a relation by its graph on the countable set of pairs of pure behaviors. -/
def table (r : Rel) : Completion :=
  ⨆ x, ⨆ y, ⨆ (_ : r x y), embed (Behavior.box (num (Nat.pair (index x) (index y))))

private theorem table_mem (r : Rel) (x y : Behavior) :
    embed (Behavior.box (num (Nat.pair (index x) (index y)))) ≤ table r ↔ r x y := by
  constructor
  · intro h
    by_contra hn
    let k := natTest (Nat.pair (index x) (index y))
    have ht : app (table r) (embed k) ≤ embed (⊥ : Behavior) := by
      simp only [table, Completion.iSup_app_left]
      refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
      have ne : Nat.pair (index x) (index y) ≠ Nat.pair (index u) (index v) := by
        intro he
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
        obtain rfl := index_injective h1
        obtain rfl := index_injective h2
        exact hn huv
      dsimp only [k]
      rw [Completion.app_embed, Behavior.box_apply, natTest_num,
        ite_eq_right ne]
    have hf := (Completion.app_mono h le_rfl).trans ht
    dsimp only [k] at hf
    rw [Completion.app_embed, Behavior.box_apply, natTest_num, ite_eq_left rfl,
      Completion.embed_le_iff] at hf
    exact Plotkin.idB_ne_bot (le_antisymm hf _root_.bot_le)
  intro h
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl))

private theorem table_injective : Function.Injective table := by
  intro r s h
  funext x y
  exact propext (by rw [← table_mem r, h, table_mem])

def tag (i : Nat) (x : Completion) := pair (embed (num i)) x

theorem tag_eq {i j : Nat} {x y : Completion} : tag i x = tag j y ↔ i = j ∧ x = y := by
  rw [tag, tag, pair_eq]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨?_, he⟩
    by_contra ne
    have ht := congrArg (Behavior.app (natTest i)) (Completion.embedding.injective h)
    rw [natTest_num, natTest_num, ite_eq_left rfl, ite_eq_right ne] at ht
    exact Plotkin.idB_ne_bot ht
  rintro ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

def atom (r : Rel) := tag 0 (table r)

def product (a b : Rel) : Rel := fun x y =>
  a (Behavior.app (val headT) x) (Behavior.app (val headT) y) ∧
  b (Behavior.app (val tailT) x) (Behavior.app (val tailT) y)

def inter (b : Rel → Rel) : Rel := fun x y => ∀ r, b r x y

/-- Decoding a quantified body tests only atomic tokens, keeping this inductive.
Substitution of compound types will use uniformity of the family. -/
inductive Reads : Completion → Rel → Prop
  | atomR (r : Rel) : Reads (atom r) r
  | arr {x y a b} : Reads x a → Reads y b → Reads (tag 1 (pair x y)) (arrow a b)
  | prod {x y a b} : Reads x a → Reads y b → Reads (tag 2 (pair x y)) (product a b)
  | all {f : Completion} {b : Rel → Rel} :
      (∀ r, Reads (app f (atom r)) (b r)) → Reads (tag 3 f) (inter b)

theorem Reads.unique {x a b} (h : Reads x a) (k : Reads x b) : a = b := by
  induction h generalizing b with
  | atomR r =>
    generalize he : atom r = u at k
    cases k <;> simp only [atom, tag_eq, Nat.reduceEqDiff, false_and, true_and] at he
    exact table_injective he
  | arr _ _ hl hr =>
    generalize he : tag 1 _ = u at k
    cases k <;> simp only [atom, tag_eq, pair_eq, Nat.reduceEqDiff, false_and, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact congrArg₂ arrow (hl (by assumption)) (hr (by assumption))
  | prod _ _ hl hr =>
    generalize he : tag 2 _ = u at k
    cases k <;> simp only [atom, tag_eq, pair_eq, Nat.reduceEqDiff, false_and, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact congrArg₂ product (hl (by assumption)) (hr (by assumption))
  | all _ ih =>
    generalize he : tag 3 _ = u at k
    cases k with
    | all hb =>
      have he' := (tag_eq.mp he).2
      subst_vars
      exact congrArg inter (funext fun r => ih r (hb r))
    | _ => simp only [atom, tag_eq, Nat.reduceEqDiff, false_and] at he

abbrev Env := Nat → Rel
abbrev Meaning := Env → Rel

def lookup (e : Completion) : Nat → Completion
  | 0 => app HD e
  | i + 1 => lookup (app TL e) i

def Stack (e : Completion) (ρ : Env) := ∀ i, Reads (lookup e i) (ρ i)

def cons (r : Rel) (ρ : Env) : Env
  | 0 => r
  | i + 1 => ρ i

theorem Stack.cons {e ρ x r} (h : Stack e ρ) (hx : Reads x r) :
    Stack (pair x e) (cons r ρ) := by
  rintro (_ | i)
  · rw [lookup, hd_pair]; exact hx
  rw [lookup, tl_pair]; exact h i

theorem Stack.tail {e ρ} (h : Stack e ρ) : Stack (app TL e) (fun i => ρ (i + 1)) :=
  fun i => h (i + 1)

theorem stack_exists : ∃ e ρ, Stack e ρ := by
  let r : Rel := fun _ _ => False
  let f := app PAIR (atom r)
  let e := app (embed (Algebra.denote Term.leastFixedPoint)) f
  have hy (g : Completion) : app (embed (Algebra.denote Term.leastFixedPoint)) g =
      app g (app (embed (Algebra.denote Term.leastFixedPoint)) g) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  have he : e = pair (atom r) e := hy f
  refine ⟨e, fun _ => r, fun i => ?_⟩
  induction i with
  | zero => rw [lookup, he, hd_pair]; exact .atomR _
  | succ i ih => rw [lookup, he, tl_pair]; exact ih

/-- The same family must work on every representation of a semantic environment. -/
def Rep (a : Completion) (A : Meaning) : Prop :=
  ∀ e ρ, Stack e ρ → Reads (app a e) (A ρ)

def IsType (a : Completion) := ∃ A, Rep a A

open ClosedLambda in
def binary (i : Nat) : Behavior :=
  lam3 (cst (val .pair) ⋆ cst (num i) ⋆
    (cst (val .pair) ⋆ (v2 ⋆ v0) ⋆ (v1 ⋆ v0)))

open ClosedLambda in
def universal : Behavior :=
  lam2 (cst (val .pair) ⋆ cst (num 3) ⋆ (cst (val bindT) ⋆ v1 ⋆ v0))

def arr (a b : Completion) := app (app (embed (binary 1)) a) b
def prod (a b : Completion) := app (app (embed (binary 2)) a) b
def all (a : Completion) := app (embed universal) a

/-- Pointwise pairing with the old stack. -/
def push (a : Completion) := app (app S (comp PAIR a)) I

theorem binary_apply (i : Nat) (a b e : Completion) :
    app (app (app (embed (binary i)) a) b) e = tag i (pair (app a e) (app b e)) := by
  unfold tag pair
  approximate_completion
  unfold binary
  beta

theorem all_apply (a e : Completion) : app (all a) e = tag 3 (app (app BIND a) e) := by
  unfold all tag pair
  approximate_completion
  unfold universal
  beta

theorem push_apply (a e : Completion) : app (push a) e = pair (app a e) e := by
  rw [push, Completion.subs_apply, Completion.comp_apply, Completion.identity_apply]
  rfl

theorem head_rep : Rep HD (fun ρ => ρ 0) := fun _ _ h => h 0

variable {a b c : Completion} {A B C : Meaning}

theorem Rep.arr (ha : Rep a A) (hb : Rep b B) :
    Rep (arr a b) (fun ρ => arrow (A ρ) (B ρ)) := by
  intro e ρ h
  rw [Hstar.Pomagma.Family.arr, binary_apply]
  exact .arr (ha e ρ h) (hb e ρ h)

theorem Rep.prod (ha : Rep a A) (hb : Rep b B) :
    Rep (prod a b) (fun ρ => product (A ρ) (B ρ)) := by
  intro e ρ h
  rw [Hstar.Pomagma.Family.prod, binary_apply]
  exact .prod (ha e ρ h) (hb e ρ h)

theorem Rep.all (hb : Rep b B) :
    Rep (all b) (fun ρ => inter (fun r => B (cons r ρ))) := by
  intro e ρ h
  rw [all_apply]
  apply Reads.all
  intro r
  rw [bind_apply]
  exact hb _ _ (h.cons (.atomR r))

theorem Rep.shift (ha : Rep a A) :
    Rep (comp a TL) (fun ρ => A (fun i => ρ (i + 1))) := by
  intro e ρ h
  rw [Completion.comp_apply]
  exact ha _ _ h.tail

theorem Rep.inst (hb : Rep b B) (ha : Rep a A) :
    Rep (comp b (push a)) (fun ρ => B (cons (A ρ) ρ)) := by
  intro e ρ h
  rw [Completion.comp_apply, push_apply]
  exact hb _ _ (h.cons (ha _ _ h))

theorem type_head : IsType HD := ⟨_, head_rep⟩
theorem type_shift (ha : IsType a) : IsType (comp a TL) :=
  ha.elim fun _ h => ⟨_, h.shift⟩
theorem type_arr (ha : IsType a) (hb : IsType b) : IsType (arr a b) :=
  ha.elim fun _ h => hb.elim fun _ k => ⟨_, h.arr k⟩
theorem type_prod (ha : IsType a) (hb : IsType b) : IsType (prod a b) :=
  ha.elim fun _ h => hb.elim fun _ k => ⟨_, h.prod k⟩
theorem type_all (ha : IsType a) : IsType (all a) :=
  ha.elim fun _ h => ⟨_, h.all⟩
theorem type_inst (hb : IsType b) (ha : IsType a) : IsType (comp b (push a)) :=
  hb.elim fun _ h => ha.elim fun _ k => ⟨_, h.inst k⟩

/-- A single unary fact ties the type family to a pure realizer.
Pair injectivity prevents exchanging labels across equalities. -/
def Real (z : Completion) : Prop :=
  ∃ a p, z = pair a (embed p) ∧ ∀ e ρ, Stack e ρ → ∃ r, Reads (app a e) r ∧ r p p

def Holds (A : Meaning) (p : Behavior) := ∀ e ρ, Stack e ρ → A ρ p p

variable {p q : Completion}

theorem Rep.real (ha : Rep a A) :
    Real (pair a p) ↔ ∃ f, p = embed f ∧ Holds A f := by
  constructor
  · rintro ⟨u, f, he, hf⟩
    obtain ⟨rfl, hp⟩ := pair_eq.mp he
    refine ⟨f, hp, fun e ρ h => ?_⟩
    obtain ⟨r, hr, ht⟩ := hf e ρ h
    rw [(ha e ρ h).unique hr]
    exact ht
  rintro ⟨f, rfl, hf⟩
  exact ⟨a, f, rfl, fun e ρ h => ⟨_, ha e ρ h, hf e ρ h⟩⟩

theorem real_id (ha : IsType a) : Real (pair (arr a a) I) := by
  obtain ⟨A, h⟩ := ha
  refine (h.arr h).real.mpr ⟨_, rfl, fun _ _ _ x y hxy => ?_⟩
  rwa [Behavior.identity_apply, Behavior.identity_apply]

theorem real_head (ha : IsType a) (hb : IsType b) : Real (pair (arr (prod a b) a) HD) := by
  obtain ⟨A, h⟩ := ha
  obtain ⟨B, k⟩ := hb
  exact ((h.prod k).arr h).real.mpr ⟨_, rfl, fun _ _ _ _ _ hxy => hxy.1⟩

theorem real_drop (ha : IsType a) (hb : IsType b) (hc : IsType c)
    (hp : Real (pair (arr b c) p)) : Real (pair (arr (prod a b) c) (comp p TL)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  obtain ⟨f, rfl, hf⟩ := (hb.arr hc).real.mp hp
  unfold comp
  rw [Completion.app_embed, Completion.app_embed]
  refine ((ha.prod hb).arr hc).real.mpr ⟨_, rfl, fun e ρ h x y hxy => ?_⟩
  change C ρ (Behavior.app (Algebra.comp f _) x) (Behavior.app (Algebra.comp f _) y)
  rw [Behavior.comp_apply, Behavior.comp_apply]
  exact hf e ρ h _ _ hxy.2

theorem real_bind (ha : IsType a) (hb : IsType b) (hc : IsType c)
    (hp : Real (pair (arr (prod a b) c) p)) : Real (pair (arr b (arr a c)) (app BIND p)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  obtain ⟨f, rfl, hf⟩ := ((ha.prod hb).arr hc).real.mp hp
  rw [Completion.app_embed]
  refine (hb.arr (ha.arr hc)).real.mpr ⟨_, rfl, fun e ρ h x y hxy u v huv => ?_⟩
  rw [SystemF.Certificate.bind_apply, SystemF.Certificate.bind_apply]
  apply hf e ρ h
  unfold product
  rw [SystemF.Certificate.head_pair, SystemF.Certificate.head_pair,
    SystemF.Certificate.tail_pair, SystemF.Certificate.tail_pair]
  exact ⟨huv, hxy⟩

theorem real_subs (ha : IsType a) (hb : IsType b) (hc : IsType c)
    (hp : Real (pair (arr a (arr b c)) p)) (hq : Real (pair (arr a b) q)) :
    Real (pair (arr a c) (app (app S p) q)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  obtain ⟨f, rfl, hf⟩ := (ha.arr (hb.arr hc)).real.mp hp
  obtain ⟨g, rfl, hg⟩ := (ha.arr hb).real.mp hq
  rw [Completion.app_embed, Completion.app_embed]
  refine (ha.arr hc).real.mpr ⟨_, rfl, fun e ρ h x y hxy => ?_⟩
  have hs (z : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) f) g) z =
        Behavior.app (Behavior.app f z) (Behavior.app g z) := Algebra.s_apply _ _ _
  rw [hs, hs]
  exact hf e ρ h _ _ hxy _ _ (hg e ρ h _ _ hxy)

theorem real_gen (ha : IsType a) (hb : IsType b)
    (hp : Real (pair (arr (comp a TL) b) p)) : Real (pair (arr a (all b)) p) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨f, rfl, hf⟩ := (ha.shift.arr hb).real.mp hp
  exact (ha.arr hb.all).real.mpr ⟨_, rfl, fun _ _ h x y hxy r =>
    hf _ _ (h.cons (.atomR r)) x y hxy⟩

theorem real_inst (ha : IsType a) (hb : IsType b) (hc : IsType c)
    (hp : Real (pair (arr a (all b)) p)) : Real (pair (arr a (comp b (push c))) p) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  obtain ⟨f, rfl, hf⟩ := (ha.arr hb.all).real.mp hp
  exact (ha.arr (hb.inst hc)).real.mpr ⟨_, rfl, fun e ρ h x y hxy =>
    hf e ρ h x y hxy (C ρ)⟩

theorem real_app (ha : IsType a) (hb : IsType b)
    (hp : Real (pair (arr a b) p)) (hq : Real (pair a q)) : Real (pair b (app p q)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨f, rfl, hf⟩ := (ha.arr hb).real.mp hp
  obtain ⟨g, rfl, hg⟩ := ha.real.mp hq
  rw [Completion.app_embed]
  exact hb.real.mpr ⟨_, rfl, fun e ρ h => hf e ρ h g g (hg e ρ h)⟩

theorem real_all (ha : IsType a) (hp : Real (pair a p)) : Real (pair (all a) p) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨f, rfl, hf⟩ := ha.real.mp hp
  exact ha.all.real.mpr ⟨_, rfl, fun _ _ h r => hf _ _ (h.cons (.atomR r))⟩

theorem real_spec (ha : IsType a) (hb : IsType b) (hp : Real (pair (all a) p)) :
    Real (pair (comp a (push b)) p) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨f, rfl, hf⟩ := ha.all.real.mp hp
  exact (ha.inst hb).real.mpr ⟨_, rfl, fun e ρ h => hf e ρ h (B ρ)⟩

/-- Substitutions compose. Under a binder the newest variable stays in place. -/
def keep (f : Completion) := app (app S (comp PAIR HD)) (comp f TL)

private theorem ext {x y : Completion} (h : ∀ z, app x z = app y z) : x = y :=
  le_antisymm (Completion.le_of_app_le fun z => (h z).le)
    (Completion.le_of_app_le fun z => (h z).ge)

theorem keep_apply (f e : Completion) :
    app (keep f) e = pair (app HD e) (app f (app TL e)) := by
  rw [keep, Completion.subs_apply, Completion.comp_apply, Completion.comp_apply]
  rfl

theorem head_push (a : Completion) : comp HD (push a) = a := by
  apply ext
  intro e
  rw [Completion.comp_apply, push_apply, hd_pair]

theorem tail_push (a : Completion) : comp TL (push a) = I := by
  apply ext
  intro e
  rw [Completion.comp_apply, push_apply, tl_pair, Completion.identity_apply]

theorem head_keep (f : Completion) : comp HD (keep f) = HD := by
  apply ext
  intro e
  rw [Completion.comp_apply, keep_apply, hd_pair]

theorem tail_keep (f : Completion) : comp TL (keep f) = comp f TL := by
  apply ext
  intro e
  rw [Completion.comp_apply, keep_apply, tl_pair, Completion.comp_apply]

theorem comp_arr (a b f : Completion) : comp (arr a b) f = arr (comp a f) (comp b f) := by
  apply ext
  intro e
  rw [arr, arr, Completion.comp_apply, binary_apply, binary_apply, Completion.comp_apply,
    Completion.comp_apply]

theorem comp_prod (a b f : Completion) : comp (prod a b) f = prod (comp a f) (comp b f) := by
  apply ext
  intro e
  rw [prod, prod, Completion.comp_apply, binary_apply, binary_apply, Completion.comp_apply,
    Completion.comp_apply]

theorem comp_all (b f : Completion) : comp (all b) f = all (comp b (keep f)) := by
  apply ext
  intro e
  rw [Completion.comp_apply, all_apply, all_apply]
  apply congrArg (tag 3)
  apply ext
  intro x
  rw [bind_apply, bind_apply, Completion.comp_apply, keep_apply, hd_pair, tl_pair]

open SystemF.Certificate (interp natTy natural_iff church_related church)

def nat := all (arr (arr HD HD) (arr HD HD))

theorem rep_nat : Rep nat (fun _ => interp Fin.elim0 natTy) :=
  ((head_rep.arr head_rep).arr (head_rep.arr head_rep)).all

theorem real_numeral (hp : Real (pair nat p)) : ∃ n, p = embed (church n) := by
  obtain ⟨f, rfl, hf⟩ := rep_nat.real.mp hp
  obtain ⟨e, ρ, h⟩ := stack_exists
  obtain ⟨n, he, _⟩ := (natural_iff _ _).mp (hf e ρ h)
  exact ⟨n, congrArg embed he⟩

theorem real_iter (hp : Real (pair nat p)) : app (app p I) I = I := by
  obtain ⟨n, rfl⟩ := real_numeral hp
  rw [Completion.app_embed, Completion.app_embed]
  apply congrArg embed
  clear hp
  change SystemF.Certificate.run (church n) _ _ = _
  induction n with
  | zero => exact SystemF.Certificate.run_zero _ _
  | succ n ih => rw [SystemF.Certificate.run_succ, Behavior.identity_apply, ih]

theorem real_numeric (hp : Real (pair (arr nat nat) p)) :
    ∃ f, p = embed f ∧ SystemF.Certificate.Numeric (SystemF.Certificate.adapt f) := by
  obtain ⟨f, rfl, hf⟩ := (rep_nat.arr rep_nat).real.mp hp
  obtain ⟨e, ρ, h⟩ := stack_exists
  refine ⟨f, rfl, fun n => ?_⟩
  obtain ⟨m, hm, _⟩ := (natural_iff _ _).mp (hf e ρ h _ _ (church_related n))
  exact ⟨m, SystemF.Certificate.adapt_num hm⟩

open SystemF.Certificate (toChurch toChurch_num)
open QLess.Trees (rows embed_rows_le)

local notation "CI" => embed (Algebra.denote Term.box)
local notation "SWAP" => embed (Algebra.denote Term.c)

/-- Enumerate Church numerals with a callback, keeping the inputs distinguishable. -/
def nums := Algebra.comp rows
  (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .b)) toChurch)

private theorem nums_le (f : Behavior) (z : Completion) :
    embed (Behavior.app nums f) ≤ z ↔ ∀ n, embed (Behavior.app f (church n)) ≤ z := by
  have he : Behavior.app nums f = Behavior.app rows (Algebra.comp f toChurch) := by
    rw [nums, Behavior.comp_apply]
    exact congrArg (Behavior.app rows) (Algebra.c_apply _ _ _)
  rw [he, embed_rows_le]
  simp only [Behavior.comp_apply, toChurch_num]

theorem nums_self : app (embed nums) CI = embed nums := by
  rw [Completion.app_embed]
  apply congrArg embed
  apply Behavior.ext
  intro f
  have hn (g : Behavior) : embed (Behavior.app nums g) =
      ⨆ n, embed (Behavior.app g (church n)) := by
    exact le_antisymm ((nums_le g _).mpr fun n => le_iSup (fun i => embed (Behavior.app g (church i))) n)
      (iSup_le ((nums_le g _).mp le_rfl))
  apply Completion.embedding.injective
  change embed (Behavior.app _ f) = embed (Behavior.app nums f)
  rw [← Completion.app_embed, hn, hn, Completion.iSup_app_left]
  apply iSup_congr
  intro n
  rw [Completion.app_embed]
  exact congrArg embed (Behavior.box_apply _ _)

theorem real_box (hp : Real (pair nat p)) : app CI p ≤ embed nums := by
  obtain ⟨n, rfl⟩ := real_numeral hp
  rw [← nums_self, Completion.app_embed, Completion.app_embed]
  exact (nums_le _ _).mp le_rfl n

theorem real_range (hp : Real (pair (arr nat nat) p)) :
    app (embed nums) (comp CI p) ≤ embed nums := by
  obtain ⟨f, rfl, hf⟩ := (rep_nat.arr rep_nat).real.mp hp
  obtain ⟨e, ρ, h⟩ := stack_exists
  unfold comp
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed, nums_le]
  intro n
  obtain ⟨m, hm, _⟩ := (natural_iff _ _).mp (hf e ρ h _ _ (church_related n))
  change embed (Behavior.app (Algebra.comp (Algebra.denote .box) f) (church n)) ≤ _
  rw [Behavior.comp_apply, hm, ← Completion.app_embed]
  exact real_box (rep_nat.real.mpr ⟨_, rfl, fun _ _ _ => church_related m⟩)

theorem real_total (hp : Real (pair (arr nat nat) p)) :
    app (embed nums) (app (app S (app (app SWAP (app (app SWAP p) I)) I)) CI) = embed nums := by
  obtain ⟨f, rfl, hf⟩ := (rep_nat.arr rep_nat).real.mp hp
  obtain ⟨e, ρ, h⟩ := stack_exists
  let g := app (app S (app (app SWAP (app (app SWAP (embed f)) I)) I)) CI
  have ht (n : Nat) : app g (embed (church n)) = app CI (embed (church n)) := by
    obtain ⟨m, hm, _⟩ := (natural_iff _ _).mp (hf e ρ h _ _ (church_related n))
    have hi := real_iter (rep_nat.real.mpr ⟨church m, rfl, fun _ _ _ => church_related m⟩)
    unfold g
    rw [Completion.subs_apply, Completion.tran_apply, Completion.tran_apply,
      Completion.app_embed f, hm, hi, Completion.identity_apply]
  have hg : ∃ u, g = embed u := by
    unfold g
    simp only [Completion.app_embed]
    exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := hg
  change app (embed nums) g = _
  rw [hu]
  conv_rhs => rw [← nums_self]
  rw [Completion.app_embed, Completion.app_embed]
  have he (n : Nat) : embed (Behavior.app u (church n)) =
      embed (Behavior.app (Algebra.denote .box) (church n)) := by
    rw [← Completion.app_embed, ← Completion.app_embed, ← hu, ht]
  apply le_antisymm
  · rw [nums_le]
    intro n
    rw [he]
    exact (nums_le _ _).mp le_rfl n
  rw [nums_le]
  intro n
  rw [← he]
  exact (nums_le _ _).mp le_rfl n

theorem hd_def : app (embed (Algebra.denote .box)) (embed (Algebra.denote .k)) = HD :=
  Completion.app_embed _ _

theorem tl_def : app (embed (Algebra.denote .box)) (embed Behavior.falseSelector) = TL :=
  Completion.app_embed _ _

theorem real_tail (ha : IsType a) (hb : IsType b) : Real (pair (arr (prod a b) b) TL) := by
  obtain ⟨A, h⟩ := ha
  obtain ⟨B, k⟩ := hb
  exact ((h.prod k).arr k).real.mpr ⟨_, rfl, fun _ _ _ _ _ hxy => hxy.2⟩

theorem schema_b (ha : IsType a) (hb : IsType b) (hc : IsType c) :
    Real (pair (arr (arr b c) (arr (arr a b) (arr a c))) (embed (Algebra.denote .b))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  refine ((hb.arr hc).arr ((ha.arr hb).arr (ha.arr hc))).real.mpr
    ⟨_, rfl, fun e ρ h f g hfg i j hij x y hxy => ?_⟩
  change C ρ (Behavior.app (Algebra.comp f i) x) (Behavior.app (Algebra.comp g j) y)
  rw [Behavior.comp_apply, Behavior.comp_apply]
  exact hfg _ _ (hij _ _ hxy)

theorem schema_bind (ha : IsType a) (hb : IsType b) (hc : IsType c) :
    Real (pair (arr (arr (prod a b) c) (arr b (arr a c))) BIND) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  refine (((ha.prod hb).arr hc).arr (hb.arr (ha.arr hc))).real.mpr
    ⟨_, rfl, fun e ρ h f g hfg x y hxy u v huv => ?_⟩
  rw [SystemF.Certificate.bind_apply, SystemF.Certificate.bind_apply]
  apply hfg
  unfold product
  rw [SystemF.Certificate.head_pair, SystemF.Certificate.head_pair,
    SystemF.Certificate.tail_pair, SystemF.Certificate.tail_pair]
  exact ⟨huv, hxy⟩

theorem schema_s (ha : IsType a) (hb : IsType b) (hc : IsType c) :
    Real (pair (arr (arr a (arr b c)) (arr (arr a b) (arr a c))) S) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  refine ((ha.arr (hb.arr hc)).arr ((ha.arr hb).arr (ha.arr hc))).real.mpr
    ⟨_, rfl, fun e ρ h f g hfg i j hij x y hxy => ?_⟩
  have hs (u v z : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) u) v) z =
        Behavior.app (Behavior.app u z) (Behavior.app v z) := Algebra.s_apply _ _ _
  rw [hs, hs]
  exact hfg _ _ hxy _ _ (hij _ _ hxy)

theorem schema_inst (hb : IsType b) (hc : IsType c) :
    Real (pair (arr (all b) (comp b (push c))) I) := by
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  refine (hb.all.arr (hb.inst hc)).real.mpr ⟨_, rfl, fun e ρ h x y hxy => ?_⟩
  rw [Behavior.identity_apply, Behavior.identity_apply]
  exact hxy (C ρ)

local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector

theorem bind_comp (p : Completion) :
    app BIND p = comp (app (embed (Algebra.denote .b)) p) (app SWAP PAIR) := by
  apply ext
  intro e
  rw [Completion.comp_apply]
  apply ext
  intro x
  change _ = app (comp p (app (app SWAP PAIR) e)) x
  rw [bind_apply, Completion.comp_apply, Completion.tran_apply]
  rfl

theorem bind_def :
    comp (app (embed (Behavior.app (Algebra.denote .c) (Algebra.denote .b))) (app SWAP PAIR))
      (embed (Algebra.denote .b)) = BIND := by
  apply ext
  intro p
  rw [Completion.comp_apply, ← Completion.app_embed, Completion.tran_apply, bind_comp]
  rfl

private theorem binary_def (i : Nat) (a b : Completion) :
    app (app (embed (binary i)) a) b =
      comp (app PAIR (embed (num i))) (app (app S (comp PAIR a)) b) := by
  apply ext
  intro e
  rw [binary_apply, Completion.comp_apply, Completion.subs_apply, Completion.comp_apply]
  rfl

local notation "SUCC" => embed (Algebra.denote Term.inr)

theorem arr_def (a b : Completion) :
    arr a b = comp (app PAIR (app SUCC K)) (app (app S (comp PAIR a)) b) := by
  rw [Completion.app_embed]
  exact binary_def 1 a b

theorem prod_def (a b : Completion) :
    prod a b = comp (app PAIR (app SUCC (app SUCC K))) (app (app S (comp PAIR a)) b) := by
  rw [Completion.app_embed, Completion.app_embed]
  exact binary_def 2 a b

theorem all_def (b : Completion) :
    all b = comp (app PAIR (app SUCC (app SUCC (app SUCC K)))) (app BIND b) := by
  apply ext
  intro e
  rw [all_apply, Completion.comp_apply, Completion.app_embed, Completion.app_embed,
    Completion.app_embed]
  rfl

theorem pair_k (a d : Completion) : app (pair a d) K = a := by
  unfold pair
  approximate_completion
  exact (Algebra.pair_apply (D := Behavior) _ _ (Algebra.denote .k)).trans
    (Algebra.k_apply _ _)

theorem pair_f (a d : Completion) : app (pair a d) F = d := by
  unfold pair
  approximate_completion
  exact (Algebra.pair_apply (D := Behavior) _ _ Behavior.falseSelector).trans
    (Behavior.falseSelector_apply _ _)

/-- A packed argument removes one variable from modus ponens. -/
theorem packed_app {x : Completion} (hx : Real x) (ha : IsType (app x K)) (hb : IsType b)
    (hp : Real (pair (arr (app x K) b) p)) : Real (pair b (app p (app x F))) := by
  apply real_app ha hb hp
  obtain ⟨u, f, rfl, hu⟩ := hx
  rw [pair_k, pair_f]
  exact ⟨_, _, rfl, hu⟩

end Hstar.Pomagma.Family
