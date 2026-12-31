module

public import Hstar.Oracle.FirstOrderMeaning
public import Hstar.Oracle.FirstOrderComplete
import Hstar.Oracle.WorkOrbit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Program models which retain proved equations

Two unconditional combinator laws identify application on constant
names with actual application. One can then use native program equations
as premises of first-order reasoning, also at arbitrary arguments.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Sequent Sequent.Forcing
open Formal (pointwise first second push)
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "Pl" => Delta.Plain
local notation "B" => basis Pl

def wiring : Bundle :=
  [two fun x y => ⟨[],.eq (pointwise (K ▹ x) y) (x ◆ y)⟩,
   two fun x y => ⟨[],.eq (x ◆ (K ▹ y)) (K ▹ (x ▹ y))⟩]

theorem wiring_ok : Certified wiring := by
  refine certified_cons (fun σ _ => ?_) (certified_cons (fun σ _ => ?_) Work.nil)
  · change value (Direct.applyAt _ _) = value (_ ◆ _)
    apply ext_app
    intro z
    rw [Direct.apply_at,constant_at,value_comp,comp_apply]
  change value (_ ◆ _) = value (K ▹ (_ ▹ _))
  apply ext_app
  intro z
  rw [value_comp,comp_apply,constant_at,constant_at,value_app]

/-- An algebra in which every provable assertion and ordinary equality
of the given theory holds. The postcomposition identities specify the
interface to open environments. -/
structure Interprets {A : Type} (o : Ops A) (s : Bundle) : Prop where
  proof : ∀ {p : Form 0}, Proves s (claim p) → p.true o
  eq : ∀ {x y}, Proves s (.eq x y) → o.const x = o.const y
  ap : ∀ x y, o.const (x ▹ y) = o.ap (o.const x) (o.const y)
  post : ∀ x y, o.post x y = o.ap (o.const x) y
  identity : ∀ x, o.post I x = x
  dot : ∀ f g x, o.post (f ◆ g) x = o.post f (o.post g x)
  sub : ∀ f g x, o.post (pointwise f g) x = o.ap (o.post f x) (o.post g x)
  const : ∀ f x, o.post (K ▹ f) x = o.const f
  pair : ∀ x y, ∃ z, o.post first z = x ∧ o.post second z = y

variable {b : Bool} {s : Bundle} (d : core b ⊆ s) (j : wiring ⊆ s)
  (w : Chain (relation s))

theorem context_eq (d : core b ⊆ s) {x y : Term} (h : Proves s (.eq x y)) (p : Cell Pl) :
    relation s p (Cell.eq (lit x) (lit y)) := by
  have c : Logic (relation s) := (reads d).logic
  apply c.trans (c.truth p)
  rw [← equality_exchange d,entails d] at h
  erw [relation,Flat.entail,trivialQ,Flat.erase_eq (U := Delta.Program),
    Flat.erase_eq (U := Delta.Program)]
  exact h

include d in
theorem retains {p : Form 0} (a : Proves s (claim p)) : p.true (quotientOps lit w) := by
  have k := (claim_read d p).mp a
  have c : Logic (relation s) := (reads d).logic
  let v : Fin 0 → Pl := lit ∘ Fin.elim0
  have h := initial lit w v p (c.trans (c.truth _) k)
  rw [show w.name ∘ (fun i => Name.atTime 0 (v i)) = Fin.elim0 by funext i; exact i.elim0] at h
  exact h

include d j in
theorem post_action (x : Term) (y : w.Domain) :
    w.post (lit x) y = w.ap (w.name (.const (lit x))) y := by
  induction y using Quotient.inductionOn with
  | _ y =>
    apply (w.same ..).mpr
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨u,i⟩ : ∃ u, lit u = y n := Quotient.exists_rep _
    change relation s _ (Cell.eq ((B).dot (lit x) (y n))
      ((B).sub ((B).ap (B).k (lit x)) (y n)))
    rw [← i]
    let σ := fun n : ℕ => if n = 0 then x else u
    exact context_eq d (.symm (.fire (j (.head _)) σ (fun _ k => nomatch k))) _

def paired (x y : Name Pl) : Name Pl :=
  ⟨fun i => (B).push (x i) (y i),(x.step.and y.step).mono fun i k => by
    rw [k.1,k.2,(B).push_dot]⟩

include d j in
theorem interprets : Interprets (quotientOps lit w) s := by
  refine ⟨fun a => retains d w a,?_,?_,post_action d j w,?_,?_,?_,?_,?_⟩
  · intro x y h
    apply (w.same ..).mpr
    exact Filter.Eventually.of_forall fun _ => context_eq d (.ap (.refl K) h) _
  · intro x y
    refine Eq.trans ?_ (post_action d j w x ((quotientOps lit w).const y))
    apply (w.same ..).mpr
    let σ := fun n : ℕ => if n = 0 then x else y
    exact Filter.Eventually.of_forall fun _ =>
      context_eq d (.symm (.fire (j (.tail _ (.head _))) σ (fun _ k => nomatch k))) _
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply (w.same ..).mpr
      apply Filter.Eventually.of_forall
      intro i
      change relation s _ (Cell.eq ((B).dot (B).i (x i)) (x i))
      rw [(B).left]
      exact w.logic.identity _ _
  · intro f g x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply (w.same ..).mpr
      apply Filter.Eventually.of_forall
      intro i
      change relation s _ (Cell.eq ((B).dot ((B).dot (lit f) (lit g)) (x i)) _)
      rw [(B).assoc]
      exact w.logic.identity _ _
  · intro f g x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply (w.same ..).mpr
      apply Filter.Eventually.of_forall
      intro i
      change relation s _ (Cell.eq ((B).dot ((B).sub (lit f) (lit g)) (x i)) _)
      rw [(B).distribute]
      exact w.logic.identity _ _
  · intro f x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply (w.same ..).mpr
      apply Filter.Eventually.of_forall
      intro i
      change relation s _ (Cell.eq ((B).dot ((B).ap (B).k (lit f)) (x i)) _)
      rw [(B).constant]
      exact w.logic.identity _ _
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      refine ⟨w.name (paired x y),(w.same ..).mpr ?_,(w.same ..).mpr ?_⟩
      · apply Filter.Eventually.of_forall
        intro i
        change relation s _ (Cell.eq ((B).dot (B).hd ((B).push (x i) (y i))) (x i))
        rw [(B).hd_push]
        exact w.logic.identity _ _
      apply Filter.Eventually.of_forall
      intro i
      change relation s _ (Cell.eq ((B).dot (B).tl ((B).push (x i) (y i))) (y i))
      rw [(B).tl_push]
      exact w.logic.identity _ _

end Hstar.Observation.Completion.Reflection.FirstOrder
