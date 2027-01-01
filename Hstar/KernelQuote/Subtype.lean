module

public import Hstar.KernelQuote.Cases
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction

/-! # Which types can a function forget?

The equality theory of Boolean-valued functions determines their domain.
Subtype elements can still share the ambient literals.
-/

@[expose] public section
namespace Hstar.KernelQuote

/-! ## Dependent application -/

universe u v

/-- Application preserves heterogeneous equality on valid calls. -/
def HApp : Prop :=
  ∀ {A C : Sort u} {B : A → Sort v} {D : C → Sort v} {f : ∀ x, B x} {g : ∀ y, D y}
    {x : A} {y : C}, HEq f g → HEq x y → HEq (f x) (g y)

/-- Can one recover the fibers from equality of inhabited dependent
function types with a shared domain? -/
def PiInjective : Prop :=
  ∀ {A : Sort u} {B D : A → Sort v}, (∀ x, B x) = (∀ x, D x) → (∀ x, B x) → B = D

theorem happ_iff : HApp.{u,v} ↔ PiInjective.{u,v} := by
  constructor
  · intro ap A B D h f
    exact funext fun x => type_eq_of_heq (ap (cast_heq h f).symm (HEq.refl x))
  intro inj A C B D f g x y e a
  cases a
  cases inj (type_eq_of_heq e) f
  cases eq_of_heq e
  rfl

/-! ## The domain is recoverable even from unlabelled equality tests -/

variable {α : Type} {P Q : α → Prop}

/-- Even just the equalities involving constant false determine domain
inclusion. The comparison can be derivability in a proof system. -/
theorem recovers_domain {β : Type*} (encode : (α → Prop) → (α → Bool) → β)
    (same : β → β → Prop)
    (faithful : ∀ D f g, same (encode D f) (encode D g) ↔ ∀ x, D x → f x = g x) :
    (∀ x, P x → Q x) ↔ ∀ f, same (encode Q f) (encode Q (fun _ => false)) →
      same (encode P f) (encode P (fun _ => false)) := by
  classical
  simp only [faithful]
  constructor
  · exact fun sub _ h x hx => h x (sub x hx)
  intro tests x hx
  by_contra no
  have k := tests (fun y => decide (y = x)) (fun y hy =>
    decide_eq_false fun e => no (e ▸ hy)) x hx
  simp at k

/-- The true-only Boolean subtype identifies projection with constant
true. A representation cannot share both implementations with Bool. -/
theorem cannot_share_both {β : Type*} (full only : (Bool → Bool) → β)
    (a : ∀ f g, full f = full g ↔ f = g)
    (b : ∀ f g, only f = only g ↔ f true = g true)
    (proj : full id = only id) (const : full (fun _ => true) = only (fun _ => true)) :
    False := by
  have e := (a id (fun _ => true)).mp (proj.trans (((b id (fun _ => true)).mpr rfl).trans const.symm))
  exact Bool.false_ne_true (congrFun e false)

namespace Cases

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app

variable (A : Cases α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]

def slot (x : α) : Expr (Subtype P) :=
  if h : P x then .var ⟨x,h⟩ else .const .bottom

/-- No witness, default element, or renumbering is required. -/
def subtype : Cases (Subtype P) where
  lit x := A.lit x.val
  tree := Polynomial.substExpr (slot P) A.tree
  run v x := by
    rw [plug]
    refine (A.run _ x.val).trans ?_
    simp only [slot,dite_eq_left x.property,Expr.eval]
    exact .refl
  apart := fun d => A.apart (mt Subtype.ext d)

/-- The branch for a missing argument is divergence. -/
theorem padded (f : Term) :
    Reduces ((A.subtype P).restrict ▹ f)
      (A.tab fun x => if P x then f ▹ A.lit x else .bottom) := by
  refine ((A.subtype P).restrict_run f).trans ?_
  simp only [tab,subtype,plug]
  suffices (fun x => (slot P x).eval (fun y => f ▹ A.lit y.val)) =
      (fun x => if P x then f ▹ A.lit x else Term.bottom) by rw [this]
  funext x
  by_cases h : P x <;> simp [slot,h,Expr.eval]

open Observation (Behavior)
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "val" => (Algebra.denote (D := Behavior))

theorem padded_apply (f : Term) (x : α) :
    Reduces ((A.subtype P).restrict ▹ f ▹ A.lit x) (if P x then f ▹ A.lit x else BOT) :=
  ((A.padded P f).app_left _).trans (A.run ..)

private theorem sound {r t : Term} (a : Reduces r t) : value r = value t :=
  (Spine.reduce (s := Spine.rules) (fun _ k => k) a).sound Spine.certified

/-- The order of the programs themselves can be tested on finite syntax. -/
private theorem pointwise (r t : Term) :
    value r ≤ value t ↔ ∀ f : Term, value (r ▹ f) ≤ value (t ▹ f) := by
  constructor
  · intro h f
    rw [value_app,value_app]
    exact app_mono h le_rfl
  intro h
  apply (embed_le_iff ..).mpr
  apply Behavior.le_of_app_le
  intro b
  obtain ⟨f,rfl⟩ := Behavior.exists_term b
  exact (embed_le_iff ..).mp (h f)

theorem accepts_iff (x : α) :
    ¬ value ((A.subtype P).restrict ▹ (K ▹ I) ▹ A.lit x) ≤ value BOT ↔ P x := by
  rw [sound (A.padded_apply P _ _)]
  split
  · next k =>
    rw [sound (show Reduces (K ▹ I ▹ A.lit x) I from .single (.k ..)),DataTerms.value_bot,
      value,embed_le_iff,le_bot_iff]
    exact iff_of_true Behavior.identity_ne_bot k
  simp_all only [le_refl,not_true_eq_false]

/-- Domain inclusion is exactly information order on the closed restrictions.
The reverse direction compares them on arbitrary untyped programs. -/
theorem subtype_order :
    value (A.subtype P).restrict ≤ value (A.subtype Q).restrict ↔ ∀ x, P x → Q x := by
  constructor
  · intro h x k
    rw [← A.accepts_iff P x] at k
    rw [← A.accepts_iff Q x]
    exact fun e => k (((pointwise ..).mp ((pointwise ..).mp h _) _).trans e)
  rw [pointwise]
  intro sub f
  rw [sound (A.padded P f),sound (A.padded Q f),A.tab_le]
  intro x
  by_cases h : P x
  · rw [ite_eq_left h,ite_eq_left (sub x h)]
  rw [ite_eq_right h,DataTerms.value_bot]
  exact embed_bot_le _

/-- Two restrictions in succession compute intersection. -/
theorem intersection {s : Bundle} (i : Spine.rules ⊆ s) (f : Term) :
    Proves s (.eq ((A.subtype P).restrict ▹ ((A.subtype Q).restrict ▹ f))
      ((A.subtype (fun x => P x ∧ Q x)).restrict ▹ f)) := by
  refine .trans (Spine.reduce i (A.padded P _)) (.trans ((A.tab_proved i ..).mpr ?_)
    (.symm (Spine.reduce i (A.padded _ f))))
  intro x
  by_cases hx : P x
  · simpa only [ite_true,hx,true_and] using Spine.reduce i (A.padded_apply Q f x)
  simp only [hx,false_and,ite_false]
  exact .refl _

section
variable {s : Bundle} (i : Spine.rules ⊆ s) (j : Certified s)
include i j

/-- Failure of inclusion has a separating call using one missing element. -/
theorem subtype_negative :
    Proves s (.nle (A.subtype P).restrict (A.subtype Q).restrict) ↔ ¬ ∀ x, P x → Q x := by
  refine ⟨fun d h => d.sound j ((A.subtype_order P Q).mpr h),fun h => ?_⟩
  obtain ⟨x,k⟩ := not_forall.mp h
  obtain ⟨a,b⟩ := not_imp.mp k
  have l := A.padded_apply P (K ▹ .top) x
  have r := A.padded_apply Q (K ▹ .top) x
  rw [ite_eq_left a] at l
  rw [ite_eq_right b] at r
  exact Spine.apart i [K ▹ .top,A.lit x] (l.trans (.single (.k ..))) r

/-- Positive inclusion also costs a single ground question. There is no
need for a rule deriving order from pointwise comparisons. -/
theorem subtype_inclusion :
    Proves s (.eq ((A.subtype P).restrict ▹ ((A.subtype Q).restrict ▹ (K ▹ I)))
      ((A.subtype P).restrict ▹ (K ▹ I))) ↔ ∀ x, P x → Q x := by
  let D := fun x => P x ∧ Q x
  have t := A.intersection P Q i (K ▹ I)
  constructor
  · intro d x k
    have e := (Proves.ap (.trans (.symm t) d) (.refl (A.lit x))).sound j
    have a := (A.accepts_iff P x).mpr k
    rw [Claim.True] at e
    rw [← e] at a
    exact ((A.accepts_iff D x).mp a).2
  intro h
  have same : D = P := funext fun x => propext ⟨And.left,fun a => ⟨a,h x a⟩⟩
  have eq : ∀ D [DecidablePred D], D = P → (A.subtype D).restrict = (A.subtype P).restrict := by
    intro D inst e
    subst D
    congr 2
    exact Subsingleton.elim _ _
  rwa [eq D same] at t
end

/-! ## From a semipredicate to a restriction -/

/-- Tabulate after guarding, so even calls off the input type agree. -/
def guard (t : Term) : Term := A.restrict.comp (.s ▹ t)

/-- A term need only return identity or divergence on the input literals.
The decision procedure on the right describes the specification alone. -/
theorem guard_eq (t : Term)
    (test : ∀ x, val (t ▹ A.lit x) = if P x then val I else ⊥) :
    value (A.guard t) = value (A.subtype P).restrict := by
  suffices h : ∀ f : Term, value (A.guard t ▹ f) = value ((A.subtype P).restrict ▹ f) from
    le_antisymm ((pointwise ..).mpr fun f => (h f).le) ((pointwise ..).mpr fun f => (h f).ge)
  intro f
  rw [guard,Term.comp,sound (Hstar.b_apply ..),sound (A.restrict_run _),
    sound (A.padded P f),A.tab_eq]
  intro x
  rw [sound (show Reduces (Term.s ▹ t ▹ f ▹ A.lit x) _ from .single (.s ..))]
  change embed (Behavior.app (val (t ▹ A.lit x)) (val (f ▹ A.lit x))) = _
  rw [test]
  split
  · rw [Behavior.identity_apply]; rfl
  rw [Behavior.bot_apply,DataTerms.value_bot]

end Cases
end Hstar.KernelQuote
