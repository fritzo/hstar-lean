module

public import Hstar.Oracle.SequentLanguage

/-! # Eliminating the Hilbert rules by program equations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "BOT" => Basis.ap B K (Basis.bot B)
local notation "TOP" => Basis.ap B K (Basis.top B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "Q" => Cell U

open Power (Base Ctx)
variable {d : Cell U} {r : Cell U → Cell U → Prop} {h : Recursion (basis U)}
local notation "L" => language d

def Forms (r : Q → Q → Prop) (d : Q) (h : Recursion B) :=
  ∀ {Γ x}, Datum B h.fold Γ x → r (context d Γ) (d.pull x)

def Inducts (r : Q → Q → Prop) (d : Q) :=
  ∀ p, r unit ((language d).inductOn p)

namespace Logic
variable (c : Logic r)
include c

theorem apart (h : Recursion B) (x : U) : r (Cell.eq (comp (B).inr x) (B).zeroT) fail := by
  have a := c.congruence (c.refl (Cell.eq (comp (B).inr x) (B).zeroT)) h.tag
  rw [← (B).assoc,h.tagNext,h.tagSeed,(B).constant] at a
  let p := Cell.eq (comp BOT tl) hd
  have e (t : U) : p.pull ((B).plug t) = Cell.eq BOT t := by
    change (Cell.eq _ _).pull ((B).push t I) = _
    rw [Cell.eq_pull,(B).assoc,(B).tl_push,(B).right,(B).hd_push]
  have m := c.substitute TOP BOT p
  rw [e,e] at m
  exact c.trans (c.pair a (c.identity _ BOT)) m

theorem cancel (h : Recursion B) (x y : U) :
    r (Cell.eq (comp (B).inr x) (comp (B).inr y)) (Cell.eq x y) := by
  have e := c.congruence (c.refl (Cell.eq (comp (B).inr x) (comp (B).inr y))) h.back
  rw [← (B).assoc,h.cancel,(B).left,← (B).assoc,h.cancel,(B).left] at e
  exact e

theorem arg {Γ : Ctx} {t : Base} {x : U}
    (f : Forms r d h) (a : Arg B h.fold Γ t x) :
    r (context d Γ) ((guardFor d t).pull x) := by
  cases t with
  | num => exact f a
  | sets => rw [guardFor,unit_pull]; exact c.truth _

theorem translate (h : Recursion B) (f : Forms r d h) (i : Inducts r d)
    {A : Ctx → Q → Type} (existsRule : ∀ {Γ p}, A Γ p → Covers r (agreement d p))
    {Γ : Ctx} {p : Q} (a : Proof L h.fold A Γ p) : r (context d Γ) p := by
  induction a with
  | k => exact c.introArrow (c.introArrow (c.trans (c.left _ _) (c.right _ _)))
  | dist =>
    apply c.introArrow
    apply c.introArrow
    apply c.introArrow
    exact c.useArrow (c.useArrow (c.trans (c.left _ _) (c.trans (c.left _ _) (c.right _ _)))
      (c.right _ _)) (c.useArrow (c.trans (c.left _ _) (c.right _ _)) (c.right _ _))
  | dne p =>
    rw [Language.neg,Language.neg,absurd_eq]
    apply c.introArrow
    have e := (c.negate p.neg p).mpr (c.refl _)
    exact c.trans (c.right _ _) (c.trans ((c.negate _ _).mp (c.refl _))
      (c.trans (c.contra e) (c.stable _)))
  | pair =>
    exact c.introArrow (c.introArrow (c.pair (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | left => exact c.introArrow (c.trans (c.right _ _) (c.left _ _))
  | right => exact c.introArrow (c.trans (c.right _ _) (c.right _ _))
  | mp _ _ u v => exact c.useArrow u v
  | inst p a =>
    exact c.introArrow (c.specializeBound (c.right _ _) (c.trans (c.left _ _) (c.arg f a)))
  | distribute =>
    exact c.introArrow (c.introArrow
      (c.distribute (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | vac => exact c.introArrow (c.vacuous (c.right _ _) _)
  | gen _ u => exact c.generalizeBound u
  | refl => exact c.identity _ _
  | replace =>
    exact c.introArrow (c.introArrow
      (c.replaceIn (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | apart x =>
    rw [Language.neg,absurd_eq]
    exact c.introArrow (c.trans (c.right _ _) (c.apart h x))
  | cancel x y => exact c.introArrow (c.trans (c.right _ _) (c.cancel h x y))
  | foldSeed f a x =>
    rw [h.seed]
    exact c.identity _ _
  | foldNext f a x y =>
    have e := h.next f a x y
    exact e.symm ▸ c.identity _ _
  | induct p => exact c.trans (c.truth _) (i p)
  | collect a => exact c.trans (c.truth _) ((c.collect_iff _ _).mpr (existsRule a))

end Logic

end Hstar.Observation.Completion.Reflection.Sequent
