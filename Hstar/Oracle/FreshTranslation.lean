module

public import Hstar.Oracle.FreshLanguage
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.QueryCalculus
import Hstar.Oracle.RankedLanguage

/-! # Eliminating the Hilbert proof rules

A derivation maps to a single sequent with a query for its context.
The hypotheses on data and induction are explicit so that they can
be discharged independently. No semantic truth judgment is used.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Base Ctx Pred)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {z s k : Completion} {d : Query} {r : Query → Query → Prop}
local notation "B" => Enumerated.language z s (Splits.fold k)
local notation "L" => language z s k d

def Forms (r : Query → Query → Prop) (d : Query) (z s k : Completion) :=
  ∀ {Γ x}, Datum (Enumerated.language z s (Splits.fold k)) (Splits.fold k) Γ x →
    r (context d Γ) (d.pull x)

def Inducts (r : Query → Query → Prop) (d : Query) (z s k : Completion) :=
  ∀ p, r unit ((language z s k d).inductOn p)

namespace Logic
variable (c : Logic r)
include c

theorem apart (h : Splits z s k) (x : Completion) : r (Query.eq (comp s x) (app K z)) fail := by
  have a := c.congruence (c.refl (Query.eq (comp s x) (app K z))) (Splits.inspect k BOT TOP)
  have u : comp (Splits.inspect k BOT TOP) (comp s x) = TOP := by
    apply ext_app
    intro t
    rw [comp_apply,comp_apply,h.inspect_next,top_apply,top_apply]
  have v : comp (Splits.inspect k BOT TOP) (app K z) = BOT := by
    apply ext_app
    intro t
    rw [comp_apply,k_apply,h.inspect_seed,bot_apply]
  rw [u,v] at a
  let p := Query.eq (comp (app K BOT) tl) hd
  have e (t : Completion) : p.pull (concrete.plug t) = Query.eq BOT t := by
    change (Query.eq _ _).pull (concrete.push t I) = _
    rw [Query.eq_pull,assoc,tl_push,comp_id,hd_push,const_bot]
  have m := c.substitute TOP BOT p
  rw [e,e] at m
  exact c.trans (c.pair a (c.identity _ BOT)) m

theorem cancel (h : Splits z s k) (x y : Completion) :
    r (Query.eq (comp s x) (comp s y)) (Query.eq x y) := by
  have e := c.congruence (c.refl (Query.eq (comp s x) (comp s y))) (Splits.inspect k BOT I)
  rw [← assoc,h.back,id_comp,← assoc,h.back,id_comp] at e
  exact e

theorem arg {Γ : Ctx} {t : Base} {x : Completion}
    (f : Forms r d z s k) (a : Arg B (Splits.fold k) Γ t x) :
    r (context d Γ) ((guardFor d t).pull x) := by
  cases t with
  | num => exact f a
  | sets => rw [guardFor,unit_pull]; exact c.truth _

theorem translate (h : Splits z s k) (f : Forms r d z s k) (i : Inducts r d z s k)
    {A : Ctx → Query → Type} (existsRule : ∀ {Γ p}, A Γ p → Covers r (agreement d p))
    {Γ : Ctx} {p : Query} (a : Proof L (Splits.fold k) A Γ p) : r (context d Γ) p := by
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
    have e : (B).bin ((B).foldWith (Splits.fold k) f a) x (B).zeroT = (B).dot f x := by
      apply ext_app
      intro t
      change app (concrete.bin (concrete.foldWith (Splits.fold k) f a) x (app K z)) t =
        app (comp f x) t
      rw [Shallow.Basis.bin_at,comp_apply,k_apply,h.isFold.seed]
    rw [e]
    exact c.identity _ _
  | foldNext f a x y =>
    let u := (B).foldWith (Splits.fold k) f a
    have e : (B).bin u x ((B).succT y) = (B).bin a ((B).bin u x y) x := by
      apply ext_app
      intro t
      change app (concrete.bin u x (comp s y)) t = app (concrete.bin a (concrete.bin u x y) x) t
      rw [Shallow.Basis.bin_at,Shallow.Basis.bin_at,Shallow.Basis.bin_at,comp_apply]
      exact h.isFold.next _ _ _ _
    exact e.symm ▸ c.identity _ _
  | induct p => exact c.trans (c.truth _) (i p)
  | collect a => exact c.trans (c.truth _) ((c.collect_iff _ _ _ _ _).mpr (existsRule a))

end Logic
end Hstar.Observation.Completion.Reflection.Small
