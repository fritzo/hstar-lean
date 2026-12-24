module

public import Hstar.ExprQuotient
public import Hstar.Pomagma.Completed
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Representation
import Hstar.Oracle.Semi

/-!
# Completed expression quotient model

Instantiates `Hstar.ExprQuotient` with a concrete semantic equivalence relation
`exprRel` and boolean-probe preorder `exprLe` on finite Scott trees, providing
completed-order constants (`LAPP`, `EVALCLASS`, `PROPCLASS`, combinator and
quotient atoms), closedness (`Completed.Closed`), and extensional equational
and order laws.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedExpr

open Hstar
open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.ExprQuotient

/-! ## Atoms and disjoint binary application in `ExprTree` -/

/-- Distinct finite Scott trees indexed by natural numbers. -/
def atomTree : Nat → ExprTree
  | 0 => .leaf
  | n + 1 => .node .leaf (atomTree n)

theorem atomTree_injective : Function.Injective atomTree := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ k => exact congrArg Nat.succ (ih (QuotedTree.node.inj h).2)

/-- Internal binary application constructor, disjoint from all `atomTree n`. -/
def exprApp (l r : ExprTree) : ExprTree :=
  .node (.node .leaf l) r

theorem exprApp_ne_atomTree (l r : ExprTree) (n : Nat) : exprApp l r ≠ atomTree n := by
  cases n <;> intro h <;> cases h

def tI : ExprTree := atomTree 0
def tK : ExprTree := atomTree 1
def tS : ExprTree := atomTree 2
def tB : ExprTree := atomTree 3
def tC : ExprTree := atomTree 4
def tTrue : ExprTree := atomTree 5
def tFalse : ExprTree := atomTree 6
def tLQuot : ExprTree := atomTree 7
def tLQMk : ExprTree := atomTree 8
def tLQLift : ExprTree := atomTree 9
def tLChoice : ExprTree := atomTree 10

/-! ## Semantic evaluator, congruence, and preorder -/

/-- Recover the atom index of an `atomTree n`, returning `none` on other trees. -/
def atomIndex? : ExprTree → Option Nat
  | .leaf => some 0
  | .node .leaf r => (atomIndex? r).map (· + 1)
  | _ => none

/-- Term denotation of an `ExprTree`, mapping `exprApp` to term application. -/
def exprTerm : ExprTree → Term
  | .node (.node .leaf l) r => .app (exprTerm l) (exprTerm r)
  | t =>
    match atomIndex? t with
    | some 0 => .identity
    | some 1 => .k
    | some 2 => .s
    | some 3 => .b
    | some 4 => .c
    | some 5 => .k
    | some 6 => .app .k .identity
    | some 7 => .k
    | some 8 => .identity
    | some 9 => .identity
    | some 10 => .identity
    | _ => .bottom

theorem exprTerm_exprApp (l r : ExprTree) :
    exprTerm (exprApp l r) = .app (exprTerm l) (exprTerm r) := rfl

/-- Behavior denotation of an `ExprTree`. -/
def exprBehavior (t : ExprTree) : Behavior :=
  Algebra.denote (exprTerm t)

/-- Completed semantic evaluator on `ExprTree`. -/
def exprSem (t : ExprTree) : Completion :=
  Completion.embed (exprBehavior t)

theorem exprSem_exprApp (l r : ExprTree) :
    exprSem (exprApp l r) = Completion.app (exprSem l) (exprSem r) := by
  rw [exprSem, exprSem, exprSem, Completion.app_embed]
  rfl

theorem exprSem_tI : exprSem tI = Completion.embed (Algebra.denote .identity) := rfl
theorem exprSem_tK : exprSem tK = Completion.embed (Algebra.denote .k) := rfl
theorem exprSem_tS : exprSem tS = Completion.embed (Algebra.denote .s) := rfl
theorem exprSem_tB : exprSem tB = Completion.embed (Algebra.denote .b) := rfl
theorem exprSem_tC : exprSem tC = Completion.embed (Algebra.denote .c) := rfl
theorem exprSem_tTrue : exprSem tTrue = Completion.embed (Algebra.denote .k) := rfl
theorem exprSem_tFalse : exprSem tFalse = Completion.embed Behavior.falseSelector := rfl
theorem exprSem_tLQuot : exprSem tLQuot = Completion.embed (Algebra.denote .k) := rfl
theorem exprSem_tLQMk : exprSem tLQMk = Completion.embed (Algebra.denote .identity) := rfl
theorem exprSem_tLQLift : exprSem tLQLift = Completion.embed (Algebra.denote .identity) := rfl
theorem exprSem_tLChoice : exprSem tLChoice = Completion.embed (Algebra.denote .identity) := rfl

/-- Semantic equivalence relation on `ExprTree`. -/
def exprRel (a b : ExprTree) : Prop :=
  exprSem a = exprSem b

theorem exprRel_equiv : Equivalence exprRel where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

theorem exprRel_congr {f₁ f₂ x₁ x₂ : ExprTree} (hf : exprRel f₁ f₂) (hx : exprRel x₁ x₂) :
    exprRel (exprApp f₁ x₁) (exprApp f₂ x₂) := by
  unfold exprRel at hf hx ⊢
  rw [exprSem_exprApp, exprSem_exprApp, hf, hx]

/-- Propositional preorder via boolean probing at `(I, ⊥)`. -/
def exprLe (a b : ExprTree) : Prop :=
  Completion.app (Completion.app (exprSem a) (Completion.embed (Algebra.denote .identity))) ⊥ ≤
    Completion.app (Completion.app (exprSem b) (Completion.embed (Algebra.denote .identity))) ⊥

theorem exprLe_refl (a : ExprTree) : exprLe a a := le_rfl

theorem exprLe_trans {a b c : ExprTree} (hab : exprLe a b) (hbc : exprLe b c) : exprLe a c :=
  hab.trans hbc

/-! ## Exported completed constants and predicates -/

def LAPP : Completion :=
  evalClass fun f => evalClass fun x => classOf exprRel (exprApp f x)

def EVALCLASS : Completion :=
  evalClass exprSem

def PROPCLASS : Completion :=
  evalClass (propClassOf exprLe)

def LI : Completion := classOf exprRel tI
def LK : Completion := classOf exprRel tK
def LS : Completion := classOf exprRel tS
def LB : Completion := classOf exprRel tB
def LC : Completion := classOf exprRel tC
def LTRUE : Completion := classOf exprRel tTrue
def LFALSE : Completion := classOf exprRel tFalse
def LQUOT : Completion := classOf exprRel tLQuot
def LQMK : Completion := classOf exprRel tLQMk
def LQLIFT : Completion := classOf exprRel tLQLift
def LCHOICE : Completion := classOf exprRel tLChoice

/-- Membership in the semantic equivalence-class quotient. -/
def IsClass (x : Completion) : Prop :=
  ∃ t : ExprTree, x = classOf exprRel t

/-- Computable/total class predicate (coincides with `IsClass` in this model). -/
def IsComp (x : Completion) : Prop :=
  ∃ t : ExprTree, x = classOf exprRel t

/-! ## Core application, evaluation, and proposition laws -/

theorem lapp_classOf (f x : ExprTree) :
    Completion.app (Completion.app LAPP (classOf exprRel f)) (classOf exprRel x) =
      classOf exprRel (exprApp f x) := by
  have hout : ∀ f₁ f₂, exprRel f₁ f₂ →
      (evalClass fun y => classOf exprRel (exprApp f₁ y)) =
        (evalClass fun y => classOf exprRel (exprApp f₂ y)) := by
    intro f₁ f₂ hf
    congr 1
    funext y
    exact (classOf_eq_iff exprRel_equiv _ _).mpr (exprRel_congr hf (exprRel_equiv.refl y))
  have hin : ∀ x₁ x₂, exprRel x₁ x₂ →
      classOf exprRel (exprApp f x₁) = classOf exprRel (exprApp f x₂) := by
    intro x₁ x₂ hx
    exact (classOf_eq_iff exprRel_equiv _ _).mpr (exprRel_congr (exprRel_equiv.refl f) hx)
  rw [LAPP, evalClass_apply exprRel_equiv hout f, evalClass_apply exprRel_equiv hin x]

theorem evalClass_classOf (t : ExprTree) :
    Completion.app EVALCLASS (classOf exprRel t) = exprSem t :=
  evalClass_apply exprRel_equiv (fun _ _ h => h) t

theorem propClass_classOf (t : ExprTree) :
    Completion.app PROPCLASS (classOf exprRel t) = propClassOf exprLe t := by
  refine evalClass_apply exprRel_equiv (fun a b hab => ?_) t
  unfold exprRel at hab
  unfold propClassOf exprLe
  simp only [hab]

theorem isComp_imp_isClass {x : Completion} (hx : IsComp x) : IsClass x := hx

theorem isClass_lapp {f x : Completion} (hf : IsClass f) (hx : IsClass x) :
    IsClass (Completion.app (Completion.app LAPP f) x) := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tx, rfl⟩ := hx
  exact ⟨exprApp tf tx, lapp_classOf tf tx⟩

theorem isComp_lapp {f x : Completion} (hf : IsComp f) (hx : IsComp x) :
    IsComp (Completion.app (Completion.app LAPP f) x) :=
  isClass_lapp hf hx

theorem isClass_LI : IsClass LI := ⟨tI, rfl⟩
theorem isClass_LK : IsClass LK := ⟨tK, rfl⟩
theorem isClass_LS : IsClass LS := ⟨tS, rfl⟩
theorem isClass_LB : IsClass LB := ⟨tB, rfl⟩
theorem isClass_LC : IsClass LC := ⟨tC, rfl⟩
theorem isClass_LTRUE : IsClass LTRUE := ⟨tTrue, rfl⟩
theorem isClass_LFALSE : IsClass LFALSE := ⟨tFalse, rfl⟩
theorem isClass_LQUOT : IsClass LQUOT := ⟨tLQuot, rfl⟩
theorem isClass_LQMK : IsClass LQMK := ⟨tLQMk, rfl⟩
theorem isClass_LQLIFT : IsClass LQLIFT := ⟨tLQLift, rfl⟩
theorem isClass_LCHOICE : IsClass LCHOICE := ⟨tLChoice, rfl⟩

theorem isComp_LI : IsComp LI := ⟨tI, rfl⟩
theorem isComp_LK : IsComp LK := ⟨tK, rfl⟩
theorem isComp_LS : IsComp LS := ⟨tS, rfl⟩
theorem isComp_LB : IsComp LB := ⟨tB, rfl⟩
theorem isComp_LC : IsComp LC := ⟨tC, rfl⟩
theorem isComp_LTRUE : IsComp LTRUE := ⟨tTrue, rfl⟩
theorem isComp_LFALSE : IsComp LFALSE := ⟨tFalse, rfl⟩

/-! ## Combinator and quotient equations under `LAPP` -/

theorem lapp_LI {x : Completion} (hx : IsClass x) :
    Completion.app (Completion.app LAPP LI) x = x := by
  obtain ⟨tx, rfl⟩ := hx
  rw [LI, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  rw [exprSem_exprApp, exprSem_tI, Completion.identity_apply]

theorem lapp_LK {x y : Completion} (hx : IsClass x) (hy : IsClass y) :
    Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP LK) x)) y = x := by
  obtain ⟨tx, rfl⟩ := hx
  obtain ⟨ty, rfl⟩ := hy
  rw [LK, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  rw [exprSem_exprApp, exprSem_exprApp, exprSem_tK, Completion.k_apply]

theorem lapp_LS {f g x : Completion} (hf : IsClass f) (hg : IsClass g) (hx : IsClass x) :
    Completion.app (Completion.app LAPP
      (Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP LS) f)) g)) x =
      Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP f) x))
        (Completion.app (Completion.app LAPP g) x) := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tg, rfl⟩ := hg
  obtain ⟨tx, rfl⟩ := hx
  rw [LS, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  simp only [exprSem]
  exact congrArg Completion.embed (Algebra.s_apply (D := Behavior) _ _ _)

theorem lapp_LB {f g x : Completion} (hf : IsClass f) (hg : IsClass g) (hx : IsClass x) :
    Completion.app (Completion.app LAPP
      (Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP LB) f)) g)) x =
      Completion.app (Completion.app LAPP f) (Completion.app (Completion.app LAPP g) x) := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tg, rfl⟩ := hg
  obtain ⟨tx, rfl⟩ := hx
  rw [LB, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  simp only [exprSem]
  exact congrArg Completion.embed (Algebra.b_apply (D := Behavior) _ _ _)

theorem lapp_LC {f x y : Completion} (hf : IsClass f) (hx : IsClass x) (hy : IsClass y) :
    Completion.app (Completion.app LAPP
      (Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP LC) f)) x)) y =
      Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP f) y)) x := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tx, rfl⟩ := hx
  obtain ⟨ty, rfl⟩ := hy
  rw [LC, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  simp only [exprSem]
  exact congrArg Completion.embed (Algebra.c_apply (D := Behavior) _ _ _)

theorem lapp_LQLIFT_LQMK {f x : Completion} (hf : IsClass f) (hx : IsClass x) :
    Completion.app (Completion.app LAPP (Completion.app (Completion.app LAPP LQLIFT) f))
      (Completion.app (Completion.app LAPP LQMK) x) =
      Completion.app (Completion.app LAPP f) x := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tx, rfl⟩ := hx
  rw [LQLIFT, LQMK, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff exprRel_equiv _ _).mpr ?_
  unfold exprRel
  simp only [exprSem_exprApp, exprSem_tLQLift, exprSem_tLQMk, Completion.identity_apply]

/-! ## `EVALCLASS` laws -/

theorem evalClass_lapp {f x : Completion} (hf : IsComp f) (hx : IsComp x) :
    Completion.app EVALCLASS (Completion.app (Completion.app LAPP f) x) =
      Completion.app (Completion.app EVALCLASS f) (Completion.app EVALCLASS x) := by
  obtain ⟨tf, rfl⟩ := hf
  obtain ⟨tx, rfl⟩ := hx
  rw [lapp_classOf, evalClass_classOf, evalClass_classOf, evalClass_classOf, exprSem_exprApp]

theorem evalClass_LI : Completion.app EVALCLASS LI = Completion.embed (Algebra.denote .identity) :=
  evalClass_classOf tI

theorem evalClass_LK : Completion.app EVALCLASS LK = Completion.embed (Algebra.denote .k) :=
  evalClass_classOf tK

theorem evalClass_LS : Completion.app EVALCLASS LS = Completion.embed (Algebra.denote .s) :=
  evalClass_classOf tS

theorem evalClass_LB : Completion.app EVALCLASS LB = Completion.embed (Algebra.denote .b) :=
  evalClass_classOf tB

theorem evalClass_LC : Completion.app EVALCLASS LC = Completion.embed (Algebra.denote .c) :=
  evalClass_classOf tC

theorem evalClass_LTRUE : Completion.app EVALCLASS LTRUE = Completion.embed (Algebra.denote .k) :=
  evalClass_classOf tTrue

theorem evalClass_LFALSE :
    Completion.app EVALCLASS LFALSE = Completion.embed Behavior.falseSelector :=
  evalClass_classOf tFalse

/-! ## `PROPCLASS` laws -/

private theorem embed_bot_eq : Completion.embed (⊥ : Behavior) = (⊥ : Completion) :=
  le_antisymm (Completion.embed_bot_le ⊥) _root_.bot_le

private theorem probe_tFalse :
    Completion.app (Completion.app (exprSem tFalse) (Completion.embed (Algebra.denote .identity))) ⊥ =
      ⊥ := by
  rw [exprSem_tFalse, ← embed_bot_eq, Completion.app_embed, Completion.app_embed]
  change Completion.embed (Behavior.app (Behavior.app (Behavior.app (Algebra.denote .k)
    (Algebra.denote .identity)) (Algebra.denote .identity)) ⊥) = Completion.embed ⊥
  rw [Behavior.k_apply, Behavior.identity_apply]

private theorem probe_tTrue :
    Completion.app (Completion.app (exprSem tTrue) (Completion.embed (Algebra.denote .identity))) ⊥ =
      Completion.embed (Algebra.denote .identity) := by
  rw [exprSem_tTrue, ← embed_bot_eq, Completion.app_embed, Completion.app_embed]
  exact congrArg Completion.embed (Behavior.k_apply _ _)

theorem propClass_LFALSE_le {x : Completion} (hx : IsClass x) :
    Completion.app PROPCLASS LFALSE ≤ Completion.app PROPCLASS x := by
  obtain ⟨tx, rfl⟩ := hx
  rw [LFALSE, propClass_classOf, propClass_classOf]
  refine (propClassOf_le_iff exprLe_refl (fun _ _ _ => exprLe_trans) tFalse tx).mpr ?_
  unfold exprLe
  rw [probe_tFalse]
  exact _root_.bot_le

theorem propClass_LFALSE_le_LTRUE :
    Completion.app PROPCLASS LFALSE ≤ Completion.app PROPCLASS LTRUE :=
  propClass_LFALSE_le isClass_LTRUE

theorem propClass_LTRUE_not_le_LFALSE :
    ¬ (Completion.app PROPCLASS LTRUE ≤ Completion.app PROPCLASS LFALSE) := by
  rw [LTRUE, LFALSE, propClass_classOf, propClass_classOf]
  refine propClassOf_not_le exprLe_refl (fun _ _ _ => exprLe_trans) ?_
  unfold exprLe
  rw [probe_tTrue, probe_tFalse, ← embed_bot_eq, Completion.embed_le_iff]
  intro h
  have ht := Behavior.app_mono h (le_refl (Top.top : Behavior))
  rw [Behavior.identity_apply, Behavior.bot_apply] at ht
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le ht)

/-! ## Closedness (`Completed.Closed`) via arithmetical diagrams -/

section Closedness

open Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Hstar.Observation.Completion.Profile

private def encodeTree : ExprTree → ℕ
  | .leaf => 0
  | .node l r => Nat.pair (encodeTree l) (encodeTree r) + 1

private def decodeTree : ℕ → ExprTree
  | 0 => .leaf
  | n + 1 =>
    have _hl : n.unpair.1 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le n)
    have _hr : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    .node (decodeTree n.unpair.1) (decodeTree n.unpair.2)

private theorem decodeTree_zero : decodeTree 0 = .leaf := by
  simp [decodeTree]

private theorem decodeTree_encodeTree (t : ExprTree) : decodeTree (encodeTree t) = t := by
  induction t with
  | leaf => exact decodeTree_zero
  | node l r ihl ihr =>
    simp only [encodeTree, decodeTree, Nat.unpair_pair, ihl, ihr]

private theorem encodeTree_decodeTree (n : ℕ) : encodeTree (decodeTree n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [decodeTree, encodeTree]
    | succ m =>
      have hl : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hr : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      simp only [decodeTree, encodeTree, ih _ hl, ih _ hr, Nat.pair_unpair]

private def exprAppIdx (f x : ℕ) : ℕ :=
  Nat.pair (Nat.pair 0 f + 1) x + 1

private theorem primrec_exprAppIdx : Primrec₂ exprAppIdx :=
  (Primrec.nat_add.comp
    (Primrec₂.natPair.comp
      (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.fst) (Primrec.const 1))
      Primrec.snd)
    (Primrec.const 1)).to₂

private theorem decodeTree_exprAppIdx (f x : ℕ) :
    decodeTree (exprAppIdx f x) = exprApp (decodeTree f) (decodeTree x) := by
  have h : exprAppIdx f x = encodeTree (exprApp (decodeTree f) (decodeTree x)) := by
    simp only [exprAppIdx, exprApp, encodeTree, encodeTree_decodeTree]
  rw [h, decodeTree_encodeTree]

/-- Term index of `encode (decodeTree n)`. -/
private def quoteTreeIdx (n : ℕ) : ℕ :=
  encodeTerm (encode (decodeTree n))

private def quoteTreeStep (h : List ℕ) : ℕ :=
  let n := h.length
  if n = 0 then encodeTerm .k
  else
    let p := (n - 1).unpair
    appIndex (appIndex (encodeTerm .quotedNode) (h[p.1]?.getD 0)) (h[p.2]?.getD 0)

private theorem primrec_quoteTreeStep : Primrec quoteTreeStep := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hp := Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
  have hval {f : List ℕ → ℕ} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const _)
    (primrec_appIndex.comp
      (primrec_appIndex.comp (Primrec.const _) (hval (Primrec.fst.comp hp)))
      (hval (Primrec.snd.comp hp)))

private theorem quoteTreeStep_correct (n : ℕ) :
    quoteTreeStep ((List.range n).map quoteTreeIdx) = quoteTreeIdx n := by
  cases n with
  | zero => simp [quoteTreeStep, quoteTreeIdx, decodeTree_zero, encode, Term.quoteTree]
  | succ m =>
    have hl : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hr : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [quoteTreeStep, quoteTreeIdx, decodeTree, encode, Term.quoteTree,
      List.length_map, List.length_range, hne, ite_false, Nat.add_sub_cancel,
      List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
      Option.map_some, Option.getD_some, encodeTerm, appIndex]

private theorem primrec_quoteTreeIdx : Primrec quoteTreeIdx := by
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) => some (quoteTreeStep h) :=
    (Primrec.option_some.comp (primrec_quoteTreeStep.comp Primrec.snd)).to₂
  exact (Primrec.nat_strong_rec (fun (_ : Unit) => quoteTreeIdx) hs fun _ n => by
    rw [quoteTreeStep_correct]).comp (Primrec.const ()) Primrec.id

private theorem val_quoteTreeIdx (n : ℕ) :
    embed (val (quoteTreeIdx n)) = denote (decodeTree n) := by
  rw [quoteTreeIdx, val_encode, denote]

/-- Closed combinator `\ma mb x. x ⊥ (\l r. ma l (mb r))`. -/
private def mkMatchStep : Term :=
  Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
    (.app (.app (.var none) (.const .bottom))
      (Expr.abstract (Expr.abstract
        (.app (.app (.var (some (some (some (some none))))) (.var (some none)))
          (.app (.var (some (some (some none)))) (.var none)))))))))

private theorem mkMatchStep_matchTerm (a b : ExprTree) :
    Behavior.app (Behavior.app (Algebra.denote mkMatchStep)
      (Algebra.denote (matchTerm a))) (Algebra.denote (matchTerm b)) =
      Algebra.denote (matchTerm (.node a b)) := by
  apply Behavior.ext
  intro x
  have hlhs : Behavior.app (Behavior.app (Behavior.app (Algebra.denote mkMatchStep)
      (Algebra.denote (matchTerm a))) (Algebra.denote (matchTerm b))) x =
      Behavior.app (Behavior.app x ⊥)
        (Algebra.denote (matchNodeTerm (matchTerm a) (matchTerm b))) := by
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote mkMatchStep) _) _) x = _
    simp only [mkMatchStep, Algebra.denote_close, Algebra.abstract_apply,
      Algebra.eval, Algebra.extend, Behavior.denote_bottom]
    congr 1
  have hrhs : Behavior.app (Algebra.denote (matchTerm (.node a b))) x =
      Behavior.app (Behavior.app x ⊥)
        (Algebra.denote (matchNodeTerm (matchTerm a) (matchTerm b))) := by
    change Algebra.app (Algebra.denote (matchTerm (.node a b))) x = _
    simp only [matchTerm, Algebra.denote_close, Algebra.abstract_apply,
      Algebra.eval, Algebra.extend, Behavior.denote_bottom]
    rfl
  exact hlhs.trans hrhs.symm

/-- Term index whose `val` equals `Algebra.denote (matchTerm (decodeTree n))`. -/
private def matchTermIdx : ℕ → ℕ
  | 0 => encodeTerm (matchTerm .leaf)
  | n + 1 =>
    have _hl : n.unpair.1 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le n)
    have _hr : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    appIndex (appIndex (encodeTerm mkMatchStep) (matchTermIdx n.unpair.1)) (matchTermIdx n.unpair.2)

private def matchTermStep (h : List ℕ) : ℕ :=
  let n := h.length
  if n = 0 then encodeTerm (matchTerm .leaf)
  else
    let p := (n - 1).unpair
    appIndex (appIndex (encodeTerm mkMatchStep) (h[p.1]?.getD 0)) (h[p.2]?.getD 0)

private theorem primrec_matchTermStep : Primrec matchTermStep := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hp := Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
  have hval {f : List ℕ → ℕ} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const _)
    (primrec_appIndex.comp
      (primrec_appIndex.comp (Primrec.const _) (hval (Primrec.fst.comp hp)))
      (hval (Primrec.snd.comp hp)))

private theorem matchTermStep_correct (n : ℕ) :
    matchTermStep ((List.range n).map matchTermIdx) = matchTermIdx n := by
  cases n with
  | zero => simp [matchTermStep, matchTermIdx]
  | succ m =>
    have hl : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hr : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [matchTermStep, matchTermIdx, List.length_map, List.length_range, hne, ite_false,
      Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
      Option.map_some, Option.getD_some]

private theorem primrec_matchTermIdx : Primrec matchTermIdx := by
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) => some (matchTermStep h) :=
    (Primrec.option_some.comp (primrec_matchTermStep.comp Primrec.snd)).to₂
  exact (Primrec.nat_strong_rec (fun (_ : Unit) => matchTermIdx) hs fun _ n => by
    rw [matchTermStep_correct]).comp (Primrec.const ()) Primrec.id

private theorem val_matchTermIdx (n : ℕ) :
    val (matchTermIdx n) = Algebra.denote (matchTerm (decodeTree n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [matchTermIdx, decodeTree_zero]
      exact val_encode (matchTerm .leaf)
    | succ m =>
      have hl : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hr : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      simp only [matchTermIdx, decodeTree, val_app, val_encode, ih _ hl, ih _ hr]
      exact mkMatchStep_matchTerm _ _

private def guardHeadIdx (n : ℕ) : ℕ :=
  appIndex (encodeTerm .c) (matchTermIdx n)

private theorem primrec_guardHeadIdx : Primrec guardHeadIdx :=
  primrec_appIndex.comp (Primrec.const _) primrec_matchTermIdx

private theorem guard_eq_app_val (n : ℕ) (v : Completion) :
    ExprQuotient.guard (decodeTree n) v = Completion.app (embed (val (guardHeadIdx n))) v := by
  unfold ExprQuotient.guard
  rw [guardHeadIdx, val_app, val_encode, val_matchTermIdx, Completion.app_embed]

/-- Term index of `exprTerm (decodeTree n)`. -/
private def exprTermIdx (n : ℕ) : ℕ :=
  encodeTerm (exprTerm (decodeTree n))

private def exprAtomTermIdx (n : ℕ) : ℕ :=
  if n = encodeTree tI then encodeTerm .identity
  else if n = encodeTree tK then encodeTerm .k
  else if n = encodeTree tS then encodeTerm .s
  else if n = encodeTree tB then encodeTerm .b
  else if n = encodeTree tC then encodeTerm .c
  else if n = encodeTree tTrue then encodeTerm .k
  else if n = encodeTree tFalse then encodeTerm (.app .k .identity)
  else if n = encodeTree tLQuot then encodeTerm .k
  else if n = encodeTree tLQMk then encodeTerm .identity
  else if n = encodeTree tLQLift then encodeTerm .identity
  else if n = encodeTree tLChoice then encodeTerm .identity
  else encodeTerm .bottom

private theorem primrec_exprAtomTermIdx : Primrec exprAtomTermIdx := by
  have hcase (c v : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
      Primrec fun n => if n = c then v else f n :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const c)) (Primrec.const v) hf
  unfold exprAtomTermIdx
  exact hcase _ _ (hcase _ _ (hcase _ _ (hcase _ _ (hcase _ _ (hcase _ _
    (hcase _ _ (hcase _ _ (hcase _ _ (hcase _ _ (hcase _ _ (Primrec.const _)))))))))))

private def exprTermStep (h : List ℕ) : ℕ :=
  let n := h.length
  if n = 0 then exprAtomTermIdx 0
  else
    let p := (n - 1).unpair
    if p.1 = 0 then exprAtomTermIdx n
    else
      let q := (p.1 - 1).unpair
      if q.1 = 0 then appIndex (h[q.2]?.getD 0) (h[p.2]?.getD 0)
      else exprAtomTermIdx n

private theorem primrec_exprTermStep : Primrec exprTermStep := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hp := Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
  have hp1 := Primrec.fst.comp hp
  have hp2 := Primrec.snd.comp hp
  have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hp1 (Primrec.const 1))
  have hq1 := Primrec.fst.comp hq
  have hq2 := Primrec.snd.comp hq
  have hval {f : List ℕ → ℕ} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp hp1 (Primrec.const 0)) (primrec_exprAtomTermIdx.comp hlen)
      (Primrec.ite (Primrec.eq.comp hq1 (Primrec.const 0))
        (primrec_appIndex.comp (hval hq2) (hval hp2))
        (primrec_exprAtomTermIdx.comp hlen)))

private theorem atomIndex?_eq_some_iff (t : ExprTree) (k : ℕ) :
    atomIndex? t = some k ↔ t = atomTree k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf => simp [atomIndex?, atomTree]
    | node l r =>
      cases l <;> simp [atomIndex?, atomTree]
  | succ k ih =>
    cases t with
    | leaf => simp [atomIndex?, atomTree]
    | node l r =>
      cases l with
      | leaf =>
        simp only [atomIndex?, atomTree, Option.map_eq_some_iff, Nat.succ_inj,
          exists_eq_right, ih, QuotedTree.node.injEq, true_and]
      | node a b => simp [atomIndex?, atomTree]

private theorem exprAtomTermIdx_eq (t : ExprTree)
    (hnot : ∀ l r, t ≠ .node (.node .leaf l) r) :
    exprAtomTermIdx (encodeTree t) = encodeTerm (exprTerm t) := by
  have heq : ∀ k, encodeTree t = encodeTree (atomTree k) ↔ t = atomTree k := fun k =>
    ⟨fun h => by simpa only [decodeTree_encodeTree] using congrArg decodeTree h,
     fun h => congrArg encodeTree h⟩
  have hmatch : exprTerm t =
      match atomIndex? t with
      | some 0 => .identity
      | some 1 => .k
      | some 2 => .s
      | some 3 => .b
      | some 4 => .c
      | some 5 => .k
      | some 6 => .app .k .identity
      | some 7 => .k
      | some 8 => .identity
      | some 9 => .identity
      | some 10 => .identity
      | _ => .bottom := by
    cases t with
    | leaf => rfl
    | node l r =>
      cases l with
      | leaf => rfl
      | node a b =>
        cases a with
        | leaf => exact (hnot b r rfl).elim
        | node _ _ => rfl
  rw [hmatch]
  cases ha : atomIndex? t with
  | none =>
    have hne : ∀ k, encodeTree t ≠ encodeTree (atomTree k) := fun k h => by
      have ht := (heq k).mp h
      rw [(atomIndex?_eq_some_iff t k).mpr ht] at ha
      cases ha
    simp only [exprAtomTermIdx, tI, tK, tS, tB, tC, tTrue, tFalse, tLQuot, tLQMk, tLQLift,
      tLChoice, hne, ite_false]
  | some k =>
    have ht : t = atomTree k := (atomIndex?_eq_some_iff t k).mp ha
    subst ht
    have hne : ∀ j, encodeTree (atomTree k) = encodeTree (atomTree j) ↔ k = j := fun j =>
      (heq j).trans atomTree_injective.eq_iff
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [exprAtomTermIdx, tI, tK, tS, tB, tC, tTrue, tFalse, tLQuot, tLQMk, tLQLift,
        tLChoice, hne]

private theorem exprTermStep_correct (n : ℕ) :
    exprTermStep ((List.range n).map exprTermIdx) = exprTermIdx n := by
  have ht := encodeTree_decodeTree n
  cases n with
  | zero =>
    simp only [exprTermStep, exprTermIdx, List.length_map, List.length_range, ite_true,
      decodeTree_zero]
    exact exprAtomTermIdx_eq .leaf (fun _ _ h => by cases h)
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have h1 : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have h2 : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    simp only [exprTermStep, List.length_map, List.length_range, hne, ite_false,
      Nat.add_sub_cancel]
    by_cases hp1 : m.unpair.1 = 0
    · simp only [hp1, ite_true]
      rw [exprTermIdx]
      conv_lhs => rw [← ht]
      refine exprAtomTermIdx_eq (decodeTree (m + 1)) (fun l r h => ?_)
      simp only [decodeTree, hp1, decodeTree_zero] at h
      cases h
    · simp only [hp1, ite_false]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1
      have hq2 : k.unpair.2 < m + 1 :=
        lt_trans (Nat.lt_succ_of_le (Nat.unpair_right_le k)) (hk ▸ h1)
      by_cases hq1 : k.unpair.1 = 0
      · simp only [hk, Nat.succ_sub_one, hq1, ite_true, List.getElem?_map,
          List.getElem?_range hq2, List.getElem?_range h2, Option.map_some, Option.getD_some]
        have hdec : decodeTree (m + 1) =
            .node (.node .leaf (decodeTree k.unpair.2)) (decodeTree m.unpair.2) := by
          conv_lhs => rw [decodeTree]
          rw [hk]
          conv_lhs => arg 1; rw [decodeTree]
          rw [hq1, decodeTree_zero]
        simp only [exprTermIdx, hdec, exprTerm, encodeTerm, appIndex]
      · simp only [hk, Nat.succ_sub_one, hq1, ite_false]
        rw [exprTermIdx]
        conv_lhs => rw [← ht]
        refine exprAtomTermIdx_eq (decodeTree (m + 1)) (fun l r h => ?_)
        have hdec : decodeTree (m + 1) =
            .node (.node (decodeTree k.unpair.1) (decodeTree k.unpair.2)) (decodeTree m.unpair.2) := by
          conv_lhs => rw [decodeTree]
          rw [hk]
          conv_lhs => arg 1; rw [decodeTree]
        rw [hdec] at h
        have hll := (QuotedTree.node.inj (QuotedTree.node.inj h).1).1
        have he0 : encodeTree (decodeTree k.unpair.1) = 0 := by rw [hll]; rfl
        rw [encodeTree_decodeTree] at he0
        exact hq1 he0

private theorem primrec_exprTermIdx : Primrec exprTermIdx := by
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) => some (exprTermStep h) :=
    (Primrec.option_some.comp (primrec_exprTermStep.comp Primrec.snd)).to₂
  exact (Primrec.nat_strong_rec (fun (_ : Unit) => exprTermIdx) hs fun _ n => by
    rw [exprTermStep_correct]).comp (Primrec.const ()) Primrec.id

private theorem val_exprTermIdx (n : ℕ) :
    embed (val (exprTermIdx n)) = exprSem (decodeTree n) := by
  rw [exprTermIdx, val_encode, exprSem, exprBehavior]

/-! ### Arithmetical diagrams and `Completed.Closed` -/

private def boxedOracle : OTerm := .app (.const (Algebra.denote .box)) .oracle

private theorem sem_const_eq (b : Behavior) : Semiset.sem (.const b) = embed b :=
  OTerm.osem_const b

private theorem answers_boxedOracle {P : ℕ → Prop} (hp : Coanalytic P) :
    Completion.Answers (Semiset.sem boxedOracle) P := by
  classical
  obtain ⟨t, ht⟩ := QLess.semidecide hp
  refine ⟨Algebra.denote t, fun n => ?_⟩
  have hbox : Completion.app (Semiset.sem boxedOracle)
        (embed (Behavior.app (Algebra.denote t) (num n))) =
      Completion.app (embed (Behavior.app (Algebra.denote t) (num n)))
        (Semiset.sem .oracle) := by
    rw [boxedOracle, Semiset.sem_app, sem_const_eq]
    generalize Semiset.sem .oracle = o
    approximate_completion
    exact Behavior.box_apply _ _
  have hsem : QLess.sem QLess.qlessTable (.app t (numTerm n)) =
      Completion.app (embed (Behavior.app (Algebra.denote t) (num n)))
        (Semiset.sem .oracle) := by
    rw [QLess.sem, QLess.meaning,
      ← Completion.app_osem (QLess.directed_approx QLess.qlessTable),
      OTerm.osem_const]
    have harg : Algebra.denote (.app t (numTerm n)) =
        Behavior.app (Algebra.denote t) (num n) := by
      rw [← denote_numTerm]; rfl
    rw [harg]
  rw [hbox, ← hsem, ht n, QLess.verdict]
  split_ifs <;> rfl

private theorem closed_of_diagram {x : Completion} (hx : Completion.Diagram x) :
    Completed.Closed x := by
  obtain ⟨b, hb⟩ := hx.relative (fun _ hp => answers_boxedOracle hp)
  exact ⟨.app (.const b) boxedOracle, by rw [Semiset.sem_app, sem_const_eq, hb]⟩

private def ArithDiagram {α : Type} [Primcodable α] (F : α → Completion) : Prop :=
  Arithmetical fun _ (p : α × ℕ) => embed (val p.2) ≤ F p.1

private theorem val_le_arith {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Arithmetical fun _ a => val (f a) ≤ val (g a) := by
  have h : Arithmetical fun _ a => ∀ xs : List ℕ, hit (f a) xs → hit (g a) xs :=
    ((hit_arith (hf.comp Primrec.fst) Primrec.snd).imp
      (hit_arith (hg.comp Primrec.fst) Primrec.snd)).all
  refine h.congr fun _ a => ?_
  rw [← Completion.embed_le_iff, below_iff]
  constructor
  · intro hh xs hxs
    exact (hit_iff _ _).mp (hh xs ((hit_iff _ _).mpr hxs))
  · intro hh xs hxs
    exact (hit_iff _ _).mpr (hh xs ((hit_iff _ _).mp hxs))

private theorem arithDiagram_embed {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    ArithDiagram fun a => embed (val (f a)) := by
  refine (val_le_arith Primrec.snd (hf.comp Primrec.fst)).congr fun _ p => ?_
  exact (Completion.embed_le_iff _ _).symm

private theorem arithDiagram_app_embed {α : Type} [Primcodable α] [Inhabited α]
    {m : α → ℕ} (hm : Primrec m) {F : α → Completion} (hF : ArithDiagram F) :
    ArithDiagram fun a => Completion.app (embed (val (m a))) (F a) := by
  have hinner : Arithmetical fun _ (q : (α × ℕ) × List ℕ) =>
      ∃ i : ℕ, embed (val i) ≤ F q.1.1 ∧ hit (appIndex (m q.1.1) i) q.2 := by
    have h1 : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) => embed (val r.2) ≤ F r.1.1.1 :=
      hF.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    have h2 : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) =>
        hit (appIndex (m r.1.1.1) r.2) r.1.2 :=
      hit_arith
        (primrec_appIndex.comp (hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)
        (Primrec.snd.comp Primrec.fst)
    exact (h1.conj h2).ex
  have hall : Arithmetical fun _ (p : α × ℕ) =>
      ∀ xs : List ℕ, hit p.2 xs →
        ∃ i : ℕ, embed (val i) ≤ F p.1 ∧ hit (appIndex (m p.1) i) xs :=
    ((hit_arith (Primrec.snd.comp Primrec.fst) Primrec.snd).imp hinner).all
  refine hall.congr fun _ p => ?_
  dsimp only
  rw [below_iff]
  constructor
  · intro hh xs hxs
    obtain ⟨i, hi, hhit⟩ := hh xs ((hit_iff _ _).mpr hxs)
    rw [hit_iff, val_app] at hhit
    exact Completion.embed_app_le le_rfl hi hhit
  · intro hh xs hxs
    have hmem := hh xs ((hit_iff _ _).mp hxs)
    rw [Completion.app_right, Completion.mem_iSup] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨i, hi⟩ := onto b.val
    refine ⟨i, by rw [hi]; exact b.property, ?_⟩
    rw [hit_iff, val_app, hi]
    exact hb

private theorem arithDiagram_iSup {α : Type} [Primcodable α] [Inhabited α]
    {P : α × ℕ → Prop} (hP : Arithmetical fun _ q => P q)
    {F : α × ℕ → Completion} (hF : ArithDiagram F) :
    ArithDiagram fun a => ⨆ k : ℕ, ⨆ (_ : P (a, k)), F (a, k) := by
  have hex_i : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) =>
      P (r.1.1.1, r.2) ∧ ∃ i : ℕ, embed (val i) ≤ F (r.1.1.1, r.2) ∧ hit i r.1.2 := by
    have hp : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) => P (r.1.1.1, r.2) :=
      hP.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    have hf : Arithmetical fun _ (s : (((α × ℕ) × List ℕ) × ℕ) × ℕ) =>
        embed (val s.2) ≤ F (s.1.1.1.1, s.1.2) :=
      hF.comp (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    have hh : Arithmetical fun _ (s : (((α × ℕ) × List ℕ) × ℕ) × ℕ) => hit s.2 s.1.1.2 :=
      hit_arith Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact hp.conj (hf.conj hh).ex
  have hall : Arithmetical fun _ (p : α × ℕ) =>
      ∀ xs : List ℕ, hit p.2 xs →
        ∃ k : ℕ, P (p.1, k) ∧ ∃ i : ℕ, embed (val i) ≤ F (p.1, k) ∧ hit i xs :=
    ((hit_arith (Primrec.snd.comp Primrec.fst) Primrec.snd).imp hex_i.ex).all
  refine hall.congr fun _ p => ?_
  dsimp only
  rw [below_iff]
  constructor
  · intro hh xs hxs
    obtain ⟨k, hk, i, hi, hhit⟩ := hh xs ((hit_iff _ _).mpr hxs)
    rw [Completion.mem_iSup]
    refine ⟨k, (Completion.mem_iSup _ _).mpr ⟨hk, ?_⟩⟩
    exact hi ((hit_iff _ _).mp hhit)
  · intro hh xs hxs
    have hmem := hh xs ((hit_iff _ _).mp hxs)
    rw [Completion.mem_iSup] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [Completion.mem_iSup] at hk
    obtain ⟨hpk, hfk⟩ := hk
    obtain ⟨b, hb, hbf⟩ := (F (p.1, k)).covered hfk
    obtain ⟨i, hi⟩ := onto b
    refine ⟨k, hpk, i, by rw [hi]; exact hbf, ?_⟩
    rw [hit_iff, hi]
    exact hb

private theorem closed_of_arithDiagram {x : Completion}
    (hx : ArithDiagram fun _ : Unit => x) : Completed.Closed x := by
  have ha : Arithmetical fun _ n => embed (val n) ≤ x :=
    hx.comp ((Primrec.const ()).pair Primrec.id)
  exact closed_of_diagram (ha.allSequences.congr fun _ => forall_const _)

private theorem exprRel_arith :
    Arithmetical fun _ (p : ℕ × ℕ) => exprRel (decodeTree p.1) (decodeTree p.2) := by
  have h1 := val_le_arith (primrec_exprTermIdx.comp Primrec.fst)
    (primrec_exprTermIdx.comp Primrec.snd)
  have h2 := val_le_arith (primrec_exprTermIdx.comp Primrec.snd)
    (primrec_exprTermIdx.comp Primrec.fst)
  refine (h1.conj h2).congr fun _ p => ?_
  unfold exprRel
  rw [← val_exprTermIdx, ← val_exprTermIdx, le_antisymm_iff,
    Completion.embed_le_iff, Completion.embed_le_iff]

private theorem exprLe_arith :
    Arithmetical fun _ (p : ℕ × ℕ) => exprLe (decodeTree p.1) (decodeTree p.2) := by
  let probe : ℕ → ℕ := fun n =>
    appIndex (appIndex (exprTermIdx n) (encodeTerm .identity)) (encodeTerm .bottom)
  have hprobe : Primrec probe :=
    primrec_appIndex.comp
      (primrec_appIndex.comp primrec_exprTermIdx (Primrec.const _))
      (Primrec.const _)
  refine (val_le_arith (hprobe.comp Primrec.fst) (hprobe.comp Primrec.snd)).congr fun _ p => ?_
  unfold exprLe
  have hp : ∀ n, embed (val (probe n)) =
      Completion.app (Completion.app (exprSem (decodeTree n))
        (Completion.embed (Algebra.denote .identity))) ⊥ := fun n => by
    simp only [probe, val_app, val_encode, ← Completion.app_embed, val_exprTermIdx,
      Behavior.denote_bottom, embed_bot_eq]
  rw [← Completion.embed_le_iff, hp, hp]

private theorem iSup_exprTree_eq_nat (F : ExprTree → Completion) :
    (⨆ t : ExprTree, F t) = ⨆ n : ℕ, F (decodeTree n) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    simpa only [decodeTree_encodeTree] using le_iSup (fun n => F (decodeTree n)) (encodeTree t)
  · exact iSup_le fun n => le_iSup F (decodeTree n)

private theorem arithDiagram_classOf :
    ArithDiagram fun n : ℕ => classOf exprRel (decodeTree n) := by
  have h := arithDiagram_iSup (P := fun q : ℕ × ℕ => exprRel (decodeTree q.1) (decodeTree q.2))
    exprRel_arith (arithDiagram_embed (primrec_quoteTreeIdx.comp Primrec.snd))
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : exprRel (decodeTree p.1) (decodeTree k)),
      embed (val (quoteTreeIdx k))) = classOf exprRel (decodeTree p.1) := by
    rw [classOf, iSup_exprTree_eq_nat]
    exact iSup_congr fun k => iSup_congr fun _ => val_quoteTreeIdx k
  rw [heq]

private theorem arithDiagram_propClassOf :
    ArithDiagram fun n : ℕ => propClassOf exprLe (decodeTree n) := by
  have hswap : Primrec (fun q : ℕ × ℕ => (q.2, q.1)) := Primrec.snd.pair Primrec.fst
  have hP : Arithmetical fun _ (q : ℕ × ℕ) => exprLe (decodeTree q.2) (decodeTree q.1) :=
    (exprLe_arith.comp hswap).congr fun _ _ => Iff.rfl
  have h := arithDiagram_iSup (P := fun q : ℕ × ℕ => exprLe (decodeTree q.2) (decodeTree q.1))
    hP (arithDiagram_embed (primrec_quoteTreeIdx.comp Primrec.snd))
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : exprLe (decodeTree k) (decodeTree p.1)),
      embed (val (quoteTreeIdx k))) = propClassOf exprLe (decodeTree p.1) := by
    rw [propClassOf, iSup_exprTree_eq_nat]
    exact iSup_congr fun k => iSup_congr fun _ => val_quoteTreeIdx k
  rw [heq]

private theorem arith_true {α : Type} [Primcodable α] :
    Arithmetical fun _ (_ : α) => True := by
  have h0 : Primrec fun _ : α => (0 : ℕ) := Primrec.const 0
  have hp : PrimrecPred fun _ : α => True :=
    (Primrec.eq.comp h0 h0).of_eq fun _ => by simp
  exact Arithmetical.ofPrimrecPred hp

theorem closed_classOf (t : ExprTree) : Completed.Closed (classOf exprRel t) := by
  refine closed_of_arithDiagram ?_
  have hf : Primrec fun p : Unit × ℕ => (encodeTree t, p.2) :=
    (Primrec.const (encodeTree t)).pair Primrec.snd
  have h := arithDiagram_classOf.comp hf
  refine h.congr fun _ p => ?_
  dsimp only
  rw [decodeTree_encodeTree]

theorem closed_EVALCLASS : Completed.Closed EVALCLASS := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      Completion.app (embed (val (guardHeadIdx q.2))) (embed (val (exprTermIdx q.2))) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_embed (primrec_exprTermIdx.comp Primrec.snd))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      Completion.app (embed (val (guardHeadIdx k))) (embed (val (exprTermIdx k)))) = EVALCLASS := by
    rw [EVALCLASS, evalClass, iSup_exprTree_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, val_exprTermIdx, ← guard_eq_app_val]
  rw [heq]

theorem closed_PROPCLASS : Completed.Closed PROPCLASS := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      Completion.app (embed (val (guardHeadIdx q.2))) (propClassOf exprLe (decodeTree q.2)) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_propClassOf.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      Completion.app (embed (val (guardHeadIdx k))) (propClassOf exprLe (decodeTree k))) =
      PROPCLASS := by
    rw [PROPCLASS, evalClass, iSup_exprTree_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, ← guard_eq_app_val]
  rw [heq]

theorem closed_LAPP : Completed.Closed LAPP := by
  refine closed_of_arithDiagram ?_
  have hinnerBody : ArithDiagram fun q : (Unit × ℕ) × ℕ =>
      Completion.app (embed (val (guardHeadIdx q.2)))
        (classOf exprRel (decodeTree (exprAppIdx q.1.2 q.2))) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_classOf.comp
        ((primrec_exprAppIdx.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hinner := arithDiagram_iSup (P := fun _ : (Unit × ℕ) × ℕ => True) arith_true hinnerBody
  have houterBody := arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd) hinner
  have houter := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true houterBody
  refine houter.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ f : ℕ, ⨆ (_ : True),
      Completion.app (embed (val (guardHeadIdx f)))
        (⨆ x : ℕ, ⨆ (_ : True),
          Completion.app (embed (val (guardHeadIdx x)))
            (classOf exprRel (decodeTree (exprAppIdx f x))))) = LAPP := by
    rw [LAPP, evalClass, iSup_exprTree_eq_nat]
    refine iSup_congr fun f => ?_
    rw [iSup_pos trivial, ← guard_eq_app_val]
    congr 1
    rw [evalClass, iSup_exprTree_eq_nat]
    refine iSup_congr fun x => ?_
    rw [iSup_pos trivial, decodeTree_exprAppIdx, ← guard_eq_app_val]
  rw [heq]

theorem closed_LI : Completed.Closed LI := closed_classOf tI
theorem closed_LK : Completed.Closed LK := closed_classOf tK
theorem closed_LS : Completed.Closed LS := closed_classOf tS
theorem closed_LB : Completed.Closed LB := closed_classOf tB
theorem closed_LC : Completed.Closed LC := closed_classOf tC
theorem closed_LTRUE : Completed.Closed LTRUE := closed_classOf tTrue
theorem closed_LFALSE : Completed.Closed LFALSE := closed_classOf tFalse
theorem closed_LQUOT : Completed.Closed LQUOT := closed_classOf tLQuot
theorem closed_LQMK : Completed.Closed LQMK := closed_classOf tLQMk
theorem closed_LQLIFT : Completed.Closed LQLIFT := closed_classOf tLQLift
theorem closed_LCHOICE : Completed.Closed LCHOICE := closed_classOf tLChoice

end Closedness

end Hstar.Pomagma.CompletedExpr
