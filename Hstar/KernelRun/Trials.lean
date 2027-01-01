module

public import Hstar.KernelRun.Quotient
public import Hstar.KernelQuote.Cases

/-! # Replacing a function class by finitely many calls

The chosen arguments may be a small part of an infinite input type.
If their answers determine provable equality, a finite program reconstructs
the full class from just those answers. If they do not, no decoder can.
-/

@[expose] public section
namespace Hstar.KernelRun.Trials

open KernelQuote Action
open Observation (Behavior)
open Observation.Behavior ClosedLambda
open Observation.Completion (embed embedding app_embed)
open Observation.Completion.DataTerms (value)
open Observation.Completion.Reflection.Work hiding embed
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app
local infixl:70 " ▹ " => Term.app
local notation "Q" => Term.quoteTree
local notation "I" => Term.identity

abbrev Rel := QuotedTree → QuotedTree → Prop

variable {α : Type} (A : Cases α) (args : α → QuotedTree) {R : Rel} {p : Term}
  {f g : QuotedTree}

/-- The function and the chosen calls have source judgments. -/
def Ready (R : Rel) (f : QuotedTree) :=
  R f f ∧ ∀ a, R (.node f (args a)) (.node f (args a))

def Agree (R : Rel) (f g : QuotedTree) := ∀ a, R (.node f (args a)) (.node g (args a))

def Determines (R : Rel) :=
  ∀ f g, Ready args R f → Ready args R g → Agree args R f g → R f g

/-- A literal function of the trial index. Only the answer programs
occur in the table. Each may be replaced by any provably equal term. -/
def table (p : Term) (f : QuotedTree) : Term :=
  A.tab fun a => Action.code p (.node f (args a))

theorem proved {b : Bundle} (i : Native.base (Native.Quotient.laws p) ⊆ b) (j : Certified b)
    (h : Classifies R p) (e : Congruence R) (r : Ready args R f) :
    Proves b (.eq (table A args p f) (table A args p g)) ↔ Agree args R f g := by
  have k := Head.basic (s := b) (fun _ m => i (Native.Quotient.contains p m))
  rw [table,table,A.tab_proved k]
  exact forall_congr' fun a => Native.Quotient.proved i j h e (r.2 a)

theorem equal (h : Classifies R p) (e : Congruence R) (r : Ready args R f) :
    val (table A args p f) = val (table A args p g) ↔ Agree args R f g := by
  rw [← embedding.injective.eq_iff]
  change value (A.tab _) = value (A.tab _) ↔ _
  rw [A.tab_eq]
  exact forall_congr' fun a =>
    embedding.injective.eq_iff.trans (h.equal e (r.2 a))

/-! ## A decoder from answer programs -/

/-- Check a proposed representative against one cell. The two inputs are
a literal table and a raw tree. The table result reveals its class at the key. -/
def check (a : α) := Expr.closeFin
  (.const matcher ⋆ (.const .quotedNode ⋆ v0 ⋆ .const (Q (args a))) ⋆
    (v1 ⋆ .const (A.lit a) ⋆ .const key)).bindFin.bindFin

private theorem cell (a : α) :
    val (table A args p f) ◇ val (A.lit a) = val (Action.code p (.node f (args a))) := by
  apply embedding.injective
  change embed _ = embed _
  rw [← app_embed]
  exact A.branch _ _

theorem check_at (h : Classifies R p) (a : α)
    [Decidable (R (.node f (args a)) (.node g (args a)))] :
    val (check A args a) ◇ val (table A args p f) ◇ quoteTree g =
      if R (.node f (args a)) (.node g (args a)) then val I else ⊥ := by
  have t (x y : Behavior) : val (check A args a) ◇ x ◇ y =
      val matcher ◇ quotedNode y (quoteTree (args a)) ◇ (x ◇ val (A.lit a) ◇ val key) := by
    simp only [check,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [t,cell,code_at,Action.read,← quoteTree_node,inspect (h _)]

def filter (p : Term) : List α → Term
  | [] => Expr.closeFin
    (.const matcher ⋆ v0 ⋆ (.const p ⋆ v0) ⋆ v0).bindFin.bindFin
  | a :: xs => Expr.closeFin
    (.const (check A args a) ⋆ v1 ⋆ v0 ⋆ (.const (filter p xs) ⋆ v1 ⋆ v0)).bindFin.bindFin

def Fits (R : Rel) (f g : QuotedTree) (xs : List α) :=
  R g g ∧ ∀ a ∈ xs, R (.node f (args a)) (.node g (args a))

open Classical in
theorem filter_at (h : Classifies R p) (xs : List α) :
    val (filter A args p xs) ◇ val (table A args p f) ◇ quoteTree g =
      if Fits args R f g xs then quoteTree g else ⊥ := by
  classical
  induction xs with
  | nil =>
    have t (x y : Behavior) : val (filter A args p []) ◇ x ◇ y =
        val matcher ◇ y ◇ (val p ◇ y) ◇ y := by
      simp only [filter,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
      rfl
    rw [t,inspect (h _)]
    by_cases k : R g g <;> simp [Fits,k,Behavior.identity_apply,bot_apply]
  | cons a xs ih =>
    have t (x y : Behavior) : val (filter A args p (a :: xs)) ◇ x ◇ y =
        val (check A args a) ◇ x ◇ y ◇ (val (filter A args p xs) ◇ x ◇ y) := by
      simp only [filter,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
      rfl
    rw [t,check_at A args h,ih]
    by_cases k : R (.node f (args a)) (.node g (args a)) <;>
      simp [Fits,k,Behavior.identity_apply,bot_apply]
    congr 1

theorem fits_iff (e : Congruence R) (legal : ∀ a, R (args a) (args a))
    (sep : Determines args R) (ok : Ready args R f) :
    Fits args R f g (Cases.inputs A.tree) ↔ R f g := by
  constructor
  · rintro ⟨valid,cells⟩
    have m : Agree args R f g := fun a => cells a (A.covers a)
    exact sep f g ok ⟨valid,fun a => e.trans (e.symm (m a)) (m a)⟩ m
  intro k
  exact ⟨e.trans (e.symm k) k, fun a _ => e.sub k (legal a) (ok.2 a)⟩

def restore (p : Term) := (Action.pack p).comp (search (filter A args p (Cases.inputs A.tree)))

theorem restore_at (h : Classifies R p) (e : Congruence R) (legal : ∀ a, R (args a) (args a))
    (sep : Determines args R) (ok : Ready args R f) :
    val (restore A args p) ◇ val (table A args p f) = val (Action.code p f) := by
  classical
  rw [restore,KernelQuote.comp_apply,code_at]
  apply congrArg (app _)
  apply embedding.injective
  change embed _ = embed _
  rw [search,KernelQuote.comp_apply,h]
  apply le_antisymm
  · rw [Generate.all_le]
    intro g
    rw [filter_at A args h]
    split
    · next k => exact (member _ _).mpr ((fits_iff A args e legal sep ok).mp k)
    exact Observation.Completion.embed_bot_le _
  rw [row_le]
  intro g k
  have m := (Generate.all_le (val (filter A args p (Cases.inputs A.tree)) ◇
    val (table A args p f)) _).mp le_rfl g
  rw [filter_at A args h,ite_eq_left ((fits_iff A args e legal sep ok).mpr k)] at m
  exact m

/-- Literal tables suffice exactly when these calls separate the classes.
Even an arbitrary function of the target behavior cannot help on failure. -/
theorem recoverable (h : Classifies R p) (e : Congruence R)
    (legal : ∀ a, R (args a) (args a)) :
    (∃ d : Behavior → Behavior, ∀ f, Ready args R f →
      d (val (table A args p f)) = val (Action.code p f)) ↔ Determines args R := by
  constructor
  · rintro ⟨d,k⟩ f g a b u
    apply (h.equal e a.1).mp
    rw [← k f a,← k g b,(equal A args h e a).mpr u]
  intro sep
  exact ⟨app (val (restore A args p)),fun _ => restore_at A args h e legal sep⟩


/-! ## Let the table return ordinary literals

Use one fixed conversion table from each literal answer to its class.
The function being converted need not mention the source syntax at all.
-/

section
variable {β : Type} (B : Cases β) (name : β → QuotedTree)

/-- Map over the results and rebuild on exactly the observed arguments. -/
def relabel (p : Term) :=
  A.restrict.comp (Term.b ▹ B.tab (fun b => Action.code p (name b)))

variable {F : α → β} {r : Term}

theorem relabel_run (p : Term) (run : A.Computes (fun _ => B) F r) :
    Reduces (relabel A B name p ▹ r)
      (A.tab fun a => Action.code p (name (F a))) := by
  let labels := fun b => Action.code p (name b)
  let v := Term.b ▹ B.tab labels ▹ r
  have step (a : α) : Reduces (v ▹ A.lit a) (labels (F a)) :=
    (Hstar.b_apply ..).trans (((run a).app_right _).trans
      (B.run labels (F a)))
  exact (Hstar.b_apply ..).trans ((A.restrict_run v).trans
    (A.map Reduces (fun _ => .refl) (fun x y => Reduces.app x y) step))

theorem relabel_proved {b : Bundle} (i : Native.base (Native.Quotient.laws p) ⊆ b)
    (j : Certified b) (h : Classifies R p) (run : A.Computes (fun _ => B) F r)
    (ans : ∀ a, R (.node f (args a)) (name (F a))) :
    Proves b (.eq (table A args p f) (relabel A B name p ▹ r)) := by
  have k := Head.basic (s := b) (fun _ m => i (Native.Quotient.contains p m))
  exact .trans ((A.tab_proved k ..).mpr fun a => Native.Quotient.identify_derived i j h (ans a))
    (.symm (Spine.reduce k (relabel_run A B name p run)))

theorem restore_literal (h : Classifies R p) (e : Congruence R)
    (legal : ∀ a, R (args a) (args a)) (sep : Determines args R) (ok : Ready args R f)
    (run : A.Computes (fun _ => B) F r) (ans : ∀ a, R (.node f (args a)) (name (F a))) :
    val ((restore A args p).comp (relabel A B name p)) ◇ val r =
      val (Action.code p f) := by
  have j := Native.Quotient.certified h e
  have d := relabel_proved A args B name (List.Subset.refl _) j h run ans
  have m : val (table A args p f) = val (relabel A B name p ▹ r) :=
    embedding.injective (d.sound j)
  rw [KernelQuote.comp_apply,← app_value,← m,restore_at A args h e legal sep ok]

/-- Every positive question about the original class has exactly the same
deductions after replacing it by the short implementation and its adapter. -/
theorem replace {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (h : Classifies R p) (e : Congruence R)
    (legal : ∀ a, R (args a) (args a)) (sep : Determines args R) (ok : Ready args R f)
    (run : A.Computes (fun _ => B) F r) (ans : ∀ a, R (.node f (args a)) (name (F a)))
    (test : Term) :
    Proves b (.nle (test ▹ ((restore A args p).comp (relabel A B name p) ▹ r)) .bottom) ↔
      Proves b (.nle (test ▹ Action.code p f) .bottom) := by
  rw [Head.exact i j,Head.exact i j,app_value,app_value,app_value,
    restore_literal A args B name h e legal sep ok run ans]

end

end Hstar.KernelRun.Trials
