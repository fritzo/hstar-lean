module

public import Hstar.Oracle.SeededTarget
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FormationSmall
import Hstar.Oracle.FormationReduce

/-! # One combined clause in place of comparison and closure

The clause discharges a fresh zero test and a program equation at the
same time. It leaves no initial data or closure fact. Its derivations
embed into the calculus with the two separate principles.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Fused
open Sequent LocalData Board Board.Unary
open Reflection.Finite (Alphabet Program)
open Power (Ctx Env)

private theorem specialize {A : Type} [Frame A] {r : Cell A → Cell A → Prop} {j : A → A → A}
    {v x y u : A} (c : Logic r) (w : Logic.Pointwise j) (z : Guarded.Induction.Closure r v j)
    (e : (basis A).sub u x = y) :
    r (Guarded.Induction.below j y x) (Cell.eq ((basis A).sub ((basis A).dot v u) x) x) := by
  have k := c.pull z ((basis A).push u x)
  simp only [Guarded.Induction.below, Cell.eq_pull, w _ _ _, (basis A).distribute,
    (basis A).assoc, (basis A).hd_push, (basis A).tl_push, e] at k
  exact k

variable (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "P" => tuple (a := tags a)
local notation "F" => Entry.key (send (absurdQ (Program (tags a))))
local notation "N" => term a (normal a)
local notation "V" => term a Term.closure

def theory : Theory (tags a) 0 := ⟨guardQ a, Fin.elim0⟩

def result (f u : U) :=
  let w := (B).dot N f
  send (Cell.eq ((B).sub ((B).dot V u) w) w)

inductive Proof : U → Prop where
  | base {x} : Proved (theory a) x → Proof x
  | trans {x y z} : Proof (tuple x y) → Proof (tuple y z) → Proof (tuple x z)
  | pull {p q : Entry (tags a)} : Proof (tuple p.key q.key) → ∀ x,
      Proof (tuple (p.pull x).key (q.pull x).key)
  | pair {p q u w : Entry (tags a)} : Product P q u w →
      Proof (tuple p.key q.key) → Proof (tuple p.key u.key) → Proof (tuple p.key w.key)
  | intro {p w : Entry (tags a)} {m x} : Product P (p.pull (B).tl) (demand m x) w →
      Proof (tuple w.key F) → Proof (tuple p.key (succKey m x))
  | elim {p w : Entry (tags a)} {m x} : Product P (p.pull (B).tl) (demand m x) w →
      Proof (tuple p.key (succKey m x)) → Proof (tuple w.key F)
  | close {p w : Entry (tags a)} {f g u : U} :
      Product P (p.pull (B).tl) (input a f) w →
      (B).sub u ((B).dot N f) = (B).dot N g →
      Proof (tuple w.key (send (test g)).key) → Proof (tuple p.key (result a f u).key)

theorem closed : Closed (theory a) (Proof a) where
  refl p m := .base (.refl p m)
  trans := Proof.trans
  pull := Proof.pull
  left u := .base (.left u)
  right u := .base (.right u)
  pair := Proof.pair
  intro := Proof.intro
  elim := Proof.elim
  equation x := .base (.equation x)
  identity := .base .identity
  replace u := .base (.replace u)
  collect u := .base (.collect u)
  given i := Fin.elim0 i

theorem rule : Guarded.Induction.Fused (fun p q => Proof a (key p q)) (guardQ a) N V := by
  intro p f g u e
  have v := product_of (p.pull (B).tl) (((guardQ a).pull (B).hd).meet (test f))
  exact Proof.close (p := send p) (f := f) (g := g) (u := u) v e

variable {a} {l : Feedback.Log} {Γ : Ctx}

theorem Proof.embed {x : U} (d : Proof a x) : Seeded.Proof a x := by
  induction d with
  | base q =>
    have m : Closed (theory a) (Seeded.Proof a) :=
      { (rules a).toClosed with given i := Fin.elim0 i }
    exact m.contains q
  | trans _ _ i j => exact .trans i j
  | @pull p q _ y i => exact .pull (p := p) (q := q) i y
  | @pair p _ _ _ v _ _ i j => exact .pair (p := p) v i j
  | intro v _ i => exact .intro v i
  | elim v _ i => exact .elim v i
  | @close p w f g u v e _ i =>
    have j := Seeded.Proof.forward (p := p) (f := f) (g := g) v i
    have z : Guarded.Induction.Closure (fun x y : Cell U => Seeded.Proof a (key x y)) V (plus a) :=
      (rules a).given 0
    have k := specialize (A := U) (x := (B).dot N f) (y := (B).dot N g) (u := u) (v := V)
      (j := plus a) (rules a).toClosed.logic (pointwise_plus a) z e
    exact .trans j k

theorem replaceInduction (u : Supports (l.extend a)) :
    Closed (Feedback.Formation.small l a) (Proof (l.extend a)) where
  __ := closed (l.extend a)
  given _ := Guarded.Induction.seeded_of_fused (r := fun p q : Cell (Syntax (l.extend a)) =>
    Proof (l.extend a) (key p q))
    (rebase_logic (closed (l.extend a)).logic (term (l.extend a) a.z)
      (term (l.extend a) a.s) (term (l.extend a) a.fold)) (laws u) (rule (l.extend a))

def Has (a : Alphabet) (x : Term) := Proof a (term a x)

theorem source (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := configured a
    (Power.Source.Proof [] p → Has b (target b p.encode)) ∧
      (Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) := by
  refine ⟨fun d => ?_, fun q => (Seeded.source h p).2 (Proof.embed q)⟩
  let b := extend a
  let l := Feedback.Formation.initial b
  have u := (Feedback.Formation.reduce (evaluates a l) (Feedback.Formation.ready b) rfl).contains
    (l.compile b d.compile)
  rw [Has, configured, Feedback.Log.target_extend]
  exact (replaceInduction (supports a l)).contains u

theorem hierarchy_source (label : Term) (p : Power.Source.Formula Γ) :
    let b := configured (hierarchy label)
    (Power.Source.Proof [] p → Has b (target b p.encode)) ∧
      (Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source (admissible label) p

end Hstar.Observation.Completion.Reflection.Seeded.Fused
