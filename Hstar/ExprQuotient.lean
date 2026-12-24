module

public import Hstar.QuotedTree
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction
import Mathlib.Order.CompleteLattice.Basic

/-!
# Semiset quotients of finite Scott trees in the observation completion

Finite binary trees (`ExprTree`, an alias for `QuotedTree`) are encoded as closed
pure SKJ terms via Scott constructors. Each tree admits a closed pure SKJ exact-match
test that distributes over arbitrary suprema in `Observation.Completion`.

Consequently, arbitrary sets of trees are separated by their completed joins,
equivalence relations embed faithfully as completed quotients with congruence-respecting
internal application (`lapp`) and invariant evaluation (`evalClass`) realized as elements
of `Completion`, and preorders embed faithfully via downward-closed joins (`propClassOf`).
-/

@[expose] public noncomputable section

namespace Hstar.ExprQuotient

open Hstar.Observation
open Hstar.Observation.Completion

/-- Finite binary trees of expressions. -/
abbrev ExprTree : Type := QuotedTree

/-- Leaf constructor for `ExprTree`. -/
abbrev ExprTree.leaf : ExprTree := QuotedTree.leaf

/-- Binary application constructor for `ExprTree`. -/
abbrev ExprTree.app : ExprTree → ExprTree → ExprTree := QuotedTree.node

/-- Closed pure SKJ Scott encoding of a finite tree. -/
def encode (t : ExprTree) : Term := Term.quoteTree t

/-- Denotation of a finite tree in the completed observation order. -/
def denote (t : ExprTree) : Completion :=
  Completion.embed (Algebra.denote (encode t))

/-! ## Basic completion lemmas -/

private theorem embed_bot : Completion.embed (⊥ : Behavior) = (⊥ : Completion) :=
  le_antisymm (Completion.embed_bot_le ⊥) _root_.bot_le

private theorem identity_ne_bot_completion :
    Completion.embed (Algebra.denote Term.identity) ≠ (⊥ : Completion) := by
  intro h
  have hle : (Algebra.denote Term.identity : Behavior) ≤ ⊥ :=
    (Completion.embed_le_iff _ _).mp (h.le.trans embed_bot.ge)
  exact Behavior.identity_ne_bot (le_bot_iff.mp hle)

/-- Completed application distributes over arbitrary suprema in the function position. -/
theorem app_iSup_left {ι : Sort*} (F : ι → Completion) (X : Completion) :
    Completion.app (⨆ i, F i) X = ⨆ i, Completion.app (F i) X := by
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun x => ?_
    intro args ha
    have hx : x.val = Behavior.ofCode x.val.out := (Quotient.out_eq x.val).symm
    have ha' : x.val.out :: args ∈ f.val.traces := by
      rw [hx] at ha
      exact (Behavior.mem_traces_app f.val x.val.out args).mp ha
    obtain ⟨i, hi⟩ := (Completion.mem_iSup F _).mp (f.property ha')
    obtain ⟨b, hb, hbi⟩ := (F i).covered hi
    refine (Completion.mem_iSup _ _).mpr ⟨i, ?_⟩
    have hba : args ∈ (Behavior.app b x.val).traces := by
      rw [hx]
      exact (Behavior.mem_traces_app b x.val.out args).mpr hb
    exact Completion.embed_app_le hbi x.property hba
  · exact iSup_le fun i => Completion.app_mono (le_iSup F i) le_rfl

/-! ## Pure SKJ exact-match tests -/

/-- Closed combinator `\l r. (ma l) (mb r)`. -/
def matchNodeTerm (ma mb : Term) : Term :=
  Expr.close (Expr.abstract (Expr.abstract
    (.app (.app (.const ma) (.var (some none))) (.app (.const mb) (.var none)))))

/-- Closed pure SKJ exact-match test for a finite tree. -/
def matchTerm : ExprTree → Term
  | .leaf =>
    Expr.close (Expr.abstract (.app (.app (.var none) (.const .identity)) (.const .bottom)))
  | .node a b =>
    Expr.close (Expr.abstract
      (.app (.app (.var none) (.const .bottom)) (.const (matchNodeTerm (matchTerm a) (matchTerm b)))))

private theorem matchNodeTerm_apply (ma mb : Term) (l r : Behavior) :
    Behavior.app (Behavior.app (Algebra.denote (matchNodeTerm ma mb)) l) r =
      Behavior.app (Behavior.app (Algebra.denote ma) l) (Behavior.app (Algebra.denote mb) r) := by
  change Algebra.app (Algebra.app (Algebra.denote (matchNodeTerm ma mb)) l) r = _
  simp only [matchNodeTerm, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

private theorem matchTerm_leaf_apply (x : Behavior) :
    Behavior.app (Algebra.denote (matchTerm .leaf)) x =
      Behavior.app (Behavior.app x (Algebra.denote .identity)) ⊥ := by
  change Algebra.app (Algebra.denote (matchTerm .leaf)) x = _
  simp only [matchTerm, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Behavior.denote_bottom]
  rfl

private theorem matchTerm_node_apply (a b : ExprTree) (x : Behavior) :
    Behavior.app (Algebra.denote (matchTerm (.node a b))) x =
      Behavior.app (Behavior.app x ⊥) (Algebra.denote (matchNodeTerm (matchTerm a) (matchTerm b))) := by
  change Algebra.app (Algebra.denote (matchTerm (.node a b))) x = _
  simp only [matchTerm, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Behavior.denote_bottom]
  rfl

private theorem matchTerm_behavior_self (t : ExprTree) :
    Behavior.app (Algebra.denote (matchTerm t)) (Behavior.quoteTree t) =
      Algebra.denote .identity := by
  induction t with
  | leaf =>
    rw [matchTerm_leaf_apply]
    exact Behavior.quotedLeaf_apply _ _
  | node a b iha ihb =>
    rw [matchTerm_node_apply, Behavior.quoteTree_node_apply, matchNodeTerm_apply,
      iha, ihb, Behavior.identity_apply]

private theorem matchTerm_behavior_ne {t t' : ExprTree} (h : t' ≠ t) :
    Behavior.app (Algebra.denote (matchTerm t)) (Behavior.quoteTree t') = ⊥ := by
  induction t generalizing t' with
  | leaf =>
    cases t' with
    | leaf => exact absurd rfl h
    | node l r =>
      rw [matchTerm_leaf_apply, Behavior.quoteTree_node_apply,
        Behavior.bot_apply, Behavior.bot_apply]
  | node a b iha ihb =>
    cases t' with
    | leaf =>
      rw [matchTerm_node_apply]
      exact Behavior.quotedLeaf_apply _ _
    | node l r =>
      rw [matchTerm_node_apply, Behavior.quoteTree_node_apply, matchNodeTerm_apply]
      by_cases hl : l = a
      · have hr : r ≠ b := fun hr => h (by rw [hl, hr])
        rw [hl, matchTerm_behavior_self, ihb hr, Behavior.identity_apply]
      · rw [iha hl, Behavior.bot_apply]

/-- Exact-match test succeeds with `I` on the matching tree. -/
theorem matchTerm_self (t : ExprTree) :
    Completion.app (Completion.embed (Algebra.denote (matchTerm t))) (denote t) =
      Completion.embed (Algebra.denote .identity) := by
  rw [denote, encode, Completion.app_embed]
  exact congrArg Completion.embed (matchTerm_behavior_self t)

/-- Exact-match test evaluates to bottom on every distinct tree. -/
theorem matchTerm_ne {t t' : ExprTree} (h : t' ≠ t) :
    Completion.app (Completion.embed (Algebra.denote (matchTerm t))) (denote t') = ⊥ := by
  rw [denote, encode, Completion.app_embed, ← embed_bot]
  exact congrArg Completion.embed (matchTerm_behavior_ne h)

/-- Every `matchTerm t` acts by applying its argument to two fixed behaviors,
so it distributes over arbitrary suprema in `Completion`. -/
theorem matchTerm_iSup (t : ExprTree) {ι : Sort*} (F : ι → Completion) :
    Completion.app (Completion.embed (Algebra.denote (matchTerm t))) (⨆ i, F i) =
      ⨆ i, Completion.app (Completion.embed (Algebra.denote (matchTerm t))) (F i) := by
  have expand : ∃ u v : Behavior, ∀ Y : Completion,
      Completion.app (Completion.embed (Algebra.denote (matchTerm t))) Y =
        Completion.app (Completion.app Y (Completion.embed u)) (Completion.embed v) := by
    cases t with
    | leaf =>
      refine ⟨Algebra.denote .identity, ⊥, fun Y => ?_⟩
      approximate_completion
      exact matchTerm_leaf_apply _
    | node a b =>
      refine ⟨⊥, Algebra.denote (matchNodeTerm (matchTerm a) (matchTerm b)), fun Y => ?_⟩
      approximate_completion
      exact matchTerm_node_apply a b _
  obtain ⟨u, v, h⟩ := expand
  rw [h (⨆ i, F i), app_iSup_left, app_iSup_left]
  exact iSup_congr fun i => (h (F i)).symm

/-! ## Exact join-membership in `Completion` -/

/-- A tree denotation lies below a completed join of tree denotations iff the tree
belongs to the set. -/
theorem denote_le_biSup_iff (S : Set ExprTree) (t : ExprTree) :
    denote t ≤ (⨆ s ∈ S, denote s) ↔ t ∈ S := by
  constructor
  · intro h
    by_contra ht
    have hm := Completion.app_mono (le_refl (Completion.embed (Algebra.denote (matchTerm t)))) h
    rw [matchTerm_self, matchTerm_iSup] at hm
    have hbot : (⨆ s, Completion.app (Completion.embed (Algebra.denote (matchTerm t)))
        (⨆ (_ : s ∈ S), denote s)) ≤ ⊥ := by
      refine iSup_le fun s => ?_
      rw [matchTerm_iSup]
      refine iSup_le fun hs => ?_
      have hne : s ≠ t := fun heq => ht (heq ▸ hs)
      rw [matchTerm_ne hne]
    exact identity_ne_bot_completion (le_bot_iff.mp (hm.trans hbot))
  · intro ht
    exact le_biSup denote ht

/-! ## Guarded dispatch and evaluation homomorphisms -/

/-- Guarded dispatch element `\x. matchTerm s x v` in `Completion`. -/
def guard (s : ExprTree) (v : Completion) : Completion :=
  Completion.app
    (Completion.app (Completion.embed (Algebra.denote .c))
      (Completion.embed (Algebra.denote (matchTerm s)))) v

theorem guard_apply (s : ExprTree) (v X : Completion) :
    Completion.app (guard s v) X =
      Completion.app (Completion.app (Completion.embed (Algebra.denote (matchTerm s))) X) v :=
  Completion.tran_apply _ _ _

theorem guard_self (s : ExprTree) (v : Completion) :
    Completion.app (guard s v) (denote s) = v := by
  rw [guard_apply, matchTerm_self, Completion.identity_apply]

theorem guard_ne {s t : ExprTree} (h : t ≠ s) (v : Completion) :
    Completion.app (guard s v) (denote t) = ⊥ := by
  rw [guard_apply, matchTerm_ne h, ← embed_bot, Completion.bot_apply]

theorem guard_iSup (s : ExprTree) (v : Completion) {ι : Sort*} (F : ι → Completion) :
    Completion.app (guard s v) (⨆ i, F i) = ⨆ i, Completion.app (guard s v) (F i) := by
  rw [guard_apply, matchTerm_iSup, app_iSup_left]
  exact iSup_congr fun i => (guard_apply s v (F i)).symm

/-! ## Equivalence-class quotient (`classOf`, `evalClass`, `lapp`) -/

/-- Equivalence class of a tree as the completed join of its related trees. -/
def classOf (r : ExprTree → ExprTree → Prop) (t : ExprTree) : Completion :=
  ⨆ (t' : ExprTree) (_ : r t t'), denote t'

theorem denote_le_classOf_iff (r : ExprTree → ExprTree → Prop) (a b : ExprTree) :
    denote b ≤ classOf r a ↔ r a b :=
  denote_le_biSup_iff {t' | r a t'} b

theorem classOf_eq_iff {r : ExprTree → ExprTree → Prop} (hr : Equivalence r)
    (a b : ExprTree) : classOf r a = classOf r b ↔ r a b := by
  constructor
  · intro h
    have hb : denote b ≤ classOf r a := h ▸ (denote_le_classOf_iff r b b).mpr (hr.refl b)
    exact (denote_le_classOf_iff r a b).mp hb
  · intro hab
    apply le_antisymm
    · refine iSup₂_le fun t' hat' => ?_
      exact (denote_le_classOf_iff r b t').mpr (hr.trans (hr.symm hab) hat')
    · refine iSup₂_le fun t' hbt' => ?_
      exact (denote_le_classOf_iff r a t').mpr (hr.trans hab hbt')

theorem classOf_ne_of_not_rel {r : ExprTree → ExprTree → Prop} (hr : Equivalence r)
    {a b : ExprTree} (h : ¬ r a b) : classOf r a ≠ classOf r b :=
  fun heq => h ((classOf_eq_iff hr a b).mp heq)

/-- Completed evaluation homomorphism dispatching on finite tree representatives. -/
def evalClass (eval : ExprTree → Completion) : Completion :=
  ⨆ s : ExprTree, guard s (eval s)

/-- Any `r`-invariant map `ExprTree → Completion` is realized internally in `Completion`
on equivalence classes via `Completion.app`. -/
theorem evalClass_apply {r : ExprTree → ExprTree → Prop} (hr : Equivalence r)
    {eval : ExprTree → Completion} (heval : ∀ a b, r a b → eval a = eval b) (t : ExprTree) :
    Completion.app (evalClass eval) (classOf r t) = eval t := by
  apply le_antisymm
  · rw [evalClass, app_iSup_left]
    refine iSup_le fun s => ?_
    rw [classOf, guard_iSup]
    refine iSup_le fun t' => ?_
    rw [guard_iSup]
    refine iSup_le fun ht' => ?_
    by_cases hts : t' = s
    · subst hts
      rw [guard_self]
      exact (heval t t' ht').ge
    · rw [guard_ne hts]
      exact _root_.bot_le
  · have h1 : guard t (eval t) ≤ evalClass eval :=
      le_iSup (fun s => guard s (eval s)) t
    have h2 : denote t ≤ classOf r t :=
      (denote_le_classOf_iff r t t).mpr (hr.refl t)
    calc
      eval t = Completion.app (guard t (eval t)) (denote t) := (guard_self t (eval t)).symm
      _ ≤ Completion.app (evalClass eval) (classOf r t) := Completion.app_mono h1 h2

/-- Congruence-respecting binary application as an element of `Completion`. -/
def lapp (r : ExprTree → ExprTree → Prop) : Completion :=
  evalClass fun f => evalClass fun x => classOf r (.app f x)

/-- Internal application `lapp r` computes `classOf r (.app f x)` on equivalence classes. -/
theorem lapp_apply {r : ExprTree → ExprTree → Prop} (hr : Equivalence r)
    (hcong : ∀ f₁ f₂ x₁ x₂, r f₁ f₂ → r x₁ x₂ → r (.app f₁ x₁) (.app f₂ x₂))
    (f x : ExprTree) :
    Completion.app (Completion.app (lapp r) (classOf r f)) (classOf r x) =
      classOf r (.app f x) := by
  have hout : ∀ f₁ f₂, r f₁ f₂ →
      (evalClass fun y => classOf r (.app f₁ y)) =
        (evalClass fun y => classOf r (.app f₂ y)) := by
    intro f₁ f₂ hf
    congr 1
    funext y
    exact (classOf_eq_iff hr _ _).mpr (hcong f₁ f₂ y y hf (hr.refl y))
  have hin : ∀ x₁ x₂, r x₁ x₂ →
      classOf r (.app f x₁) = classOf r (.app f x₂) := by
    intro x₁ x₂ hx
    exact (classOf_eq_iff hr _ _).mpr (hcong f f x₁ x₂ (hr.refl f) hx)
  rw [lapp, evalClass_apply hr hout f, evalClass_apply hr hin x]

/-! ## Preorder / implication quotient (`propClassOf`) -/

/-- Downward-closed join of trees below `p` in a preorder. -/
def propClassOf (le : ExprTree → ExprTree → Prop) (p : ExprTree) : Completion :=
  ⨆ (q : ExprTree) (_ : le q p), denote q

theorem denote_le_propClassOf_iff (le : ExprTree → ExprTree → Prop) (p q : ExprTree) :
    denote q ≤ propClassOf le p ↔ le q p :=
  denote_le_biSup_iff {q | le q p} q

theorem propClassOf_le_iff {le : ExprTree → ExprTree → Prop}
    (hrefl : ∀ p, le p p) (htrans : ∀ p q r, le p q → le q r → le p r)
    (p q : ExprTree) :
    propClassOf le p ≤ propClassOf le q ↔ le p q := by
  constructor
  · intro h
    have hp : denote p ≤ propClassOf le q :=
      ((denote_le_propClassOf_iff le p p).mpr (hrefl p)).trans h
    exact (denote_le_propClassOf_iff le q p).mp hp
  · intro hpq
    refine iSup₂_le fun r hrp => ?_
    exact (denote_le_propClassOf_iff le q r).mpr (htrans r p q hrp hpq)

theorem propClassOf_eq_iff {le : ExprTree → ExprTree → Prop}
    (hrefl : ∀ p, le p p) (htrans : ∀ p q r, le p q → le q r → le p r)
    (p q : ExprTree) :
    propClassOf le p = propClassOf le q ↔ le p q ∧ le q p := by
  rw [le_antisymm_iff, propClassOf_le_iff hrefl htrans, propClassOf_le_iff hrefl htrans]

theorem propClassOf_not_le {le : ExprTree → ExprTree → Prop}
    (hrefl : ∀ p, le p p) (htrans : ∀ p q r, le p q → le q r → le p r)
    {p q : ExprTree} (h : ¬ le p q) :
    ¬ (propClassOf le p ≤ propClassOf le q) :=
  fun hle => h ((propClassOf_le_iff hrefl htrans p q).mp hle)

end Hstar.ExprQuotient
