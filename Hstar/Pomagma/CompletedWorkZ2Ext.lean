module

public import Hstar.Pomagma.CompletedWorkZ2
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FixRespectModel
import Hstar.CombinatorEquations

/-! # Conservative five-tag extension and native sequent relation for `z2.theory`

Extends `Flat.Decodes` conservatively with two low-bit-cost natural combinator
tags — `INR x` for zero tests (`x = BOT`) and `INL a` for negation (`¬ P`) —
and exposes the binary sequent relation `Z2SEQ` directly alongside `Z2FORM`,
`Z2PROOF`, and `Z2VALID`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedWorkZ2Ext

open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.Observation.Completion.Shallow
open Hstar.Observation.Completion.Reflection
open Hstar.Observation.Completion.Reflection.Flat
open Hstar.Observation.Completion.Reflection.Work
open Hstar.Pomagma.CompletedWorkZ2
  (ZHD ZTL ZUNC ZPUSH ZEQ ZDENY ZNEG ZIMP ZALL ZFALSE ZTRUE ZHIT ZZERO
   ZINNER ZSPEC ZREQUEST ZLEFT ZRIGHT ZINV ZPRE ZPOST ZLOW ZHIGH ZDETECT ZMASK
   UNIQUE zpush_apply zeq_apply zdeny_apply zneg_apply zimp_apply zall_apply
   zhit_apply zrequest_apply zpre_apply zpost_apply zdetect_apply zmask_apply
   zhd_push ztl_push)
open Cut.Sections (const_inj const_ne_pair)
open Cut.OpenModel (pair_eq body_at)

local notation "BOT" => Completion.embed (Bot.bot : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "I" => Completion.embed (Algebra.denote Term.identity : Behavior)
local notation "K" => Completion.embed (Algebra.denote Term.k : Behavior)
local notation "F" => Completion.embed Behavior.falseSelector
local notation "B" => Completion.embed (Algebra.denote Term.b : Behavior)
local notation "C" => Completion.embed (Algebra.denote Term.c : Behavior)
local notation "S" => Completion.embed (Algebra.denote Term.s : Behavior)
local notation "J" => Completion.embed (Algebra.denote Term.j : Behavior)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "V" => Completion.embed (Algebra.denote Term.closure : Behavior)
local notation "CI" => Completion.embed (Algebra.denote Term.box : Behavior)
local notation "PAIR" => Completion.embed (Algebra.denote Term.pair : Behavior)
local notation "INL" => Completion.embed (Algebra.denote Term.inl : Behavior)
local notation "INR" => Completion.embed (Algebra.denote Term.inr : Behavior)
local notation "DIV" => Completion.embed Behavior.div
local notation "SUBS(" f ", " g ")" => Completion.app (Completion.app S f) g
local notation "TRAN(" f ", " g ")" => Completion.app (Completion.app C f) g

/-! ## Basic combinator separation and injectivity for `INL` and `INR` -/

private theorem box_at (x y : Completion) : app (app CI x) y = app y x := by
  approximate_completion
  exact Behavior.box_apply _ _

private theorem inl_apply (a u v : Completion) : app (app (app INL a) u) v = app u a := by
  approximate_completion
  exact Behavior.inl_apply _ _ _

private theorem inr_apply (x u v : Completion) : app (app (app INR x) u) v = app v x := by
  approximate_completion
  exact Behavior.inr_apply _ _ _

private theorem inr_eq_k_box (x : Completion) : app INR x = app K (app CI x) := by
  apply ext_app; intro u; apply ext_app; intro v
  rw [inr_apply, k_apply, box_at]

private theorem k_top_eq_top : app K TOP = TOP := by
  apply ext_app; intro x
  rw [k_apply, top_apply]

private theorem k_bot_eq_bot : app K BOT = BOT := by
  apply ext_app; intro x
  rw [k_apply, bot_apply]

private theorem f_ne_i : F ≠ I := by
  intro h
  have h1 := congrArg (fun t => app (app t BOT) TOP) h
  have hF : app (app F BOT) TOP = TOP := by
    approximate_completion
    rw [Behavior.falseSelector_apply]
  have hI : app (app I BOT) TOP = BOT := by
    rw [Completion.identity_apply, bot_apply]
  rw [hF, hI] at h1
  exact Behavior.bot_ne_top (embedding.injective h1.symm)

private theorem f_ne_k : F ≠ K := by
  intro h
  have h1 := congrArg (fun t => app (app t BOT) TOP) h
  have hF : app (app F BOT) TOP = TOP := by
    approximate_completion
    rw [Behavior.falseSelector_apply]
  rw [hF, k_apply] at h1
  exact Behavior.bot_ne_top (embedding.injective h1.symm)

private theorem box_ne_pair (x a b : Completion) : app CI x ≠ pair a b := by
  intro h
  have h1 := congrArg (fun t => app t (app K (app K I))) h
  rw [box_at, Horn.pair_at, k_apply, k_apply, k_apply] at h1
  have hF : app K I = F := by
    apply ext_app; intro u; apply ext_app; intro v
    approximate_completion; rw [Behavior.k_apply, Behavior.identity_apply, Behavior.falseSelector_apply]
  rw [hF] at h1
  exact f_ne_i h1

private theorem box_ne_const (x f : Completion) : app CI x ≠ app K f := by
  intro h
  have hbot := congrArg (fun t => app t BOT) h
  have htop := congrArg (fun t => app t (app K TOP)) h
  rw [box_at, bot_apply, k_apply] at hbot
  rw [box_at, k_apply, k_apply] at htop
  exact Behavior.bot_ne_top (embedding.injective (hbot.trans htop.symm))

private theorem inl_ne_const (a v : Completion) : app INL a ≠ app K v := by
  intro h
  have hbot := congrArg (fun t => app (app t BOT) BOT) h
  have htop := congrArg (fun t => app (app t (app K TOP)) BOT) h
  rw [inl_apply, bot_apply, k_apply] at hbot
  rw [inl_apply, k_apply, k_apply] at htop
  exact Behavior.bot_ne_top (embedding.injective (hbot.trans htop.symm))

private theorem inl_ne_pair (a c d : Completion) : app INL a ≠ pair c d := by
  intro h
  have h1 := congrArg (fun t => app (app t (app K (app K I))) K) h
  rw [inl_apply, k_apply, Horn.pair_at, k_apply, k_apply, Completion.identity_apply] at h1
  have hF : app K I = F := by
    apply ext_app; intro u; apply ext_app; intro v
    approximate_completion; rw [Behavior.k_apply, Behavior.identity_apply, Behavior.falseSelector_apply]
  rw [hF] at h1
  exact f_ne_k h1

private theorem inl_inj {a b : Completion} (h : app INL a = app INL b) : a = b := by
  have h1 := congrArg (fun t => app (app t I) BOT) h
  rw [inl_apply, inl_apply, Completion.identity_apply, Completion.identity_apply] at h1
  exact h1

private theorem inr_inj {x y : Completion} (h : app INR x = app INR y) : x = y := by
  have h1 := congrArg (fun t => app (app t BOT) I) h
  rw [inr_apply, inr_apply, Completion.identity_apply, Completion.identity_apply] at h1
  exact h1

private theorem inr_ne_pair (x a b : Completion) : app INR x ≠ pair a b := by
  rw [inr_eq_k_box]; exact const_ne_pair _ _ _

private theorem inr_ne_atom (x a b : Completion) : app INR x ≠ app K (pair a b) := by
  rw [inr_eq_k_box]; intro h; exact box_ne_pair x a b (const_inj h)

private theorem inr_ne_reject (x f : Completion) : app INR x ≠ app K (app K f) := by
  rw [inr_eq_k_box]; intro h; exact box_ne_const x f (const_inj h)

private theorem inl_ne_inr (a x : Completion) : app INL a ≠ app INR x := by
  rw [inr_eq_k_box]; exact inl_ne_const a _

/-! ## Five-tag conservative decoder `DecodesExt` -/

/-- Extended five-tag propositional decoder on `Completion`.
Conservatively extends `Flat.Decodes` with `INR x` (`x = BOT`) and `INL a` (`¬ P`). -/
inductive DecodesExt : Completion → Prop → Prop where
  | atom (x y : Completion) : DecodesExt (app K (pair x y)) (x = y)
  | meet {a b : Completion} {P Q : Prop} :
      DecodesExt a P → DecodesExt b Q → DecodesExt (pair a b) (P ∧ Q)
  | reject {f : Completion} {P : Completion → Prop} :
      (∀ x, DecodesExt (app f x) (P x)) → DecodesExt (app K (app K f)) (∀ x, ¬ P x)
  | zero (x : Completion) : DecodesExt (app INR x) (x = BOT)
  | neg {a : Completion} {P : Prop} :
      DecodesExt a P → DecodesExt (app INL a) (¬ P)

theorem DecodesExt.of_flat {v : Completion} {P : Prop} (h : Flat.Decodes v P) :
    DecodesExt v P := by
  induction h with
  | atom x y => exact .atom x y
  | meet _ _ ia ib => exact .meet ia ib
  | reject _ ih => exact .reject ih

variable {a b f p q r x y e : Completion} {P Q R : Prop}

theorem DecodesExt.of_atom (d : DecodesExt (app K (pair a b)) R) : R = (a = b) := by
  generalize h : app K (pair a b) = v at d
  cases d with
  | atom _ _ =>
    obtain ⟨rfl, rfl⟩ := pair_eq.mp (const_inj h)
    rfl
  | meet => exact (const_ne_pair _ _ _ h).elim
  | reject => exact (const_ne_pair _ _ _ (const_inj h).symm).elim
  | zero => exact (inr_ne_atom _ _ _ h.symm).elim
  | neg => exact (inl_ne_const _ _ h.symm).elim

theorem DecodesExt.of_pair (d : DecodesExt (pair a b) R) :
    ∃ P Q, DecodesExt a P ∧ DecodesExt b Q ∧ R = (P ∧ Q) := by
  generalize h : pair a b = v at d
  cases d with
  | atom | reject => exact (const_ne_pair _ _ _ h.symm).elim
  | zero => exact (inr_ne_pair _ _ _ h.symm).elim
  | neg => exact (inl_ne_pair _ _ _ h.symm).elim
  | meet i j =>
    obtain ⟨rfl, rfl⟩ := pair_eq.mp h
    exact ⟨_, _, i, j, rfl⟩

theorem DecodesExt.of_reject (d : DecodesExt (app K (app K f)) R) :
    ∃ P : Completion → Prop, (∀ x, DecodesExt (app f x) (P x)) ∧ R = (∀ x, ¬ P x) := by
  generalize h : app K (app K f) = v at d
  cases d with
  | atom => exact (const_ne_pair _ _ _ (const_inj h)).elim
  | meet => exact (const_ne_pair _ _ _ h).elim
  | zero => exact (inr_ne_reject _ _ h.symm).elim
  | neg => exact (inl_ne_const _ _ h.symm).elim
  | reject i =>
    obtain rfl := const_inj (const_inj h)
    exact ⟨_, i, rfl⟩

theorem DecodesExt.of_zero (d : DecodesExt (app INR x) R) : R = (x = BOT) := by
  generalize h : app INR x = v at d
  cases d with
  | atom => exact (inr_ne_atom _ _ _ h).elim
  | meet => exact (inr_ne_pair _ _ _ h).elim
  | reject => exact (inr_ne_reject _ _ h).elim
  | neg => exact (inl_ne_inr _ _ h.symm).elim
  | zero _ =>
    obtain rfl := inr_inj h
    rfl

theorem DecodesExt.of_neg (d : DecodesExt (app INL a) R) :
    ∃ P, DecodesExt a P ∧ R = (¬ P) := by
  generalize h : app INL a = v at d
  cases d with
  | atom | reject => exact (inl_ne_const _ _ h).elim
  | meet => exact (inl_ne_pair _ _ _ h).elim
  | zero => exact (inl_ne_inr _ _ h).elim
  | neg i =>
    obtain rfl := inl_inj h
    exact ⟨_, i, rfl⟩

theorem DecodesExt.unique (d : DecodesExt a P) (u : DecodesExt a Q) : P = Q := by
  induction d generalizing Q with
  | atom _ _ => exact u.of_atom.symm
  | meet _ _ i j =>
    obtain ⟨_, _, m, n, rfl⟩ := u.of_pair
    rw [i m, j n]
  | reject _ i =>
    obtain ⟨_, m, rfl⟩ := u.of_reject
    exact congrArg (fun t : Completion → Prop => ∀ x, ¬ t x) (funext fun x => i x (m x))
  | zero _ => exact u.of_zero.symm
  | neg _ i =>
    obtain ⟨_, m, rfl⟩ := u.of_neg
    rw [i m]

theorem DecodesExt.ne_bot {v : Completion} {P : Prop} (h : DecodesExt v P) : v ≠ BOT := by
  induction h with
  | atom =>
    intro e
    exact const_ne_pair _ _ _ (k_bot_eq_bot.trans (const_inj (e.trans k_bot_eq_bot.symm)).symm)
  | meet =>
    intro e
    exact const_ne_pair _ _ _ (k_bot_eq_bot.trans e.symm)
  | reject _ ih =>
    intro e
    have r := const_inj ((const_inj (e.trans k_bot_eq_bot.symm)).trans k_bot_eq_bot.symm)
    exact ih BOT (by rw [r, bot_apply])
  | zero _ =>
    intro e
    have h1 := congrArg (fun t => app (app t BOT) (app K TOP)) e
    rw [inr_apply, k_apply, bot_apply, bot_apply] at h1
    exact Behavior.bot_ne_top (embedding.injective h1.symm)
  | neg _ _ =>
    intro e
    exact inl_ne_const _ _ (e.trans k_bot_eq_bot.symm)

theorem DecodesExt.proper {v : Completion} {P : Prop} (h : DecodesExt v P) : v ≠ TOP := by
  induction h with
  | atom =>
    intro e
    exact const_ne_pair _ _ _ (k_top_eq_top.trans (const_inj (e.trans k_top_eq_top.symm)).symm)
  | meet =>
    intro e
    exact const_ne_pair _ _ _ (k_top_eq_top.trans e.symm)
  | reject _ ih =>
    intro e
    have r := const_inj ((const_inj (e.trans k_top_eq_top.symm)).trans k_top_eq_top.symm)
    exact ih TOP (by rw [r, top_apply])
  | zero _ =>
    intro e
    have h1 := congrArg (fun t => app (app t BOT) BOT) e
    rw [inr_apply, bot_apply, top_apply, top_apply] at h1
    exact Behavior.bot_ne_top (embedding.injective h1)
  | neg _ _ =>
    intro e
    exact inl_ne_const _ _ (e.trans k_top_eq_top.symm)

/-! ## Predicates (`Z2FORM`, `Z2SEQ`, `Z2PROOF`, `Z2VALID`) -/

def Z2FORM (p : Completion) : Prop := ∀ e, ∃ P, DecodesExt (app p e) P
def Holds (p e : Completion) : Prop := ∃ P, DecodesExt (app p e) P ∧ P
def Z2SEQ (p q : Completion) : Prop := Z2FORM p ∧ Z2FORM q ∧ ∀ e, Holds p e → Holds q e
def Z2PROOF (z : Completion) : Prop := ∃ p q, z = SUBS(comp PAIR p, q) ∧ Z2SEQ p q
def Z2VALID (p : Completion) : Prop := Z2FORM p ∧ ∀ e, Holds p e

/-! ## A shorter equality tag

Applying composition to a pair preserves both fields. It differs from
every old constructor even on arbitrary, possibly ill-formed fields.
The new decoder is separate so the five-tag theory stays unchanged.
-/
namespace ShortEquality

def code (x y : Completion) := app B (pair x y)

theorem at_selector (x y s t : Completion) :
    app (app (code x y) s) t = app (app (app s t) x) y := by
  change app (comp (pair x y) s) t = _
  rw [Completion.comp_apply,Horn.pair_at]

theorem injective {u v : Completion} (h : code x y = code u v) : x = u ∧ y = v := by
  have get (a b : Completion) : app (code a b) I = pair a b := by
    apply ext_app
    intro t
    rw [at_selector,Completion.identity_apply,Horn.pair_at]
  exact pair_eq.mp (by rw [← get,← get,h])

private theorem apart : BOT ≠ TOP := fun h => Behavior.bot_ne_top (embedding.injective h)

theorem ne_const (x y t : Completion) : code x y ≠ app K t := by
  intro h
  have k (s : Completion) := congrArg (fun g => app (app g s) I) h
  have l := k BOT
  have r := k TOP
  simp only [at_selector,bot_apply,top_apply,k_apply] at l r
  exact apart (l.trans r.symm)

theorem ne_pair (x y a b : Completion) : code x y ≠ pair a b := by
  intro h
  have k (s : Completion) := congrArg (fun g => app (app g (app K (app K I))) s) h
  have l := k BOT
  have r := k TOP
  simp only [at_selector,Horn.pair_at,k_apply,Completion.identity_apply] at l r
  exact apart (l.symm.trans r)

theorem ne_left (x y a : Completion) : code x y ≠ app INL a := by
  intro h
  have k (s : Completion) := congrArg (fun g => app (app g I) s) h
  have l := k BOT
  have r := k TOP
  simp only [at_selector,inl_apply,Completion.identity_apply,bot_apply,top_apply] at l r
  exact apart (l.trans r.symm)

theorem ne_right (x y a : Completion) : code x y ≠ app INR a := by
  rw [inr_eq_k_box]
  exact ne_const _ _ _

theorem disjoint (x y : Completion) (P : Prop) : ¬ DecodesExt (code x y) P := by
  intro d
  generalize h : code x y = v at d
  cases d with
  | atom | reject => exact ne_const _ _ _ h
  | meet => exact ne_pair _ _ _ _ h
  | zero => exact ne_right _ _ _ h
  | neg => exact ne_left _ _ _ h

inductive Reads : Completion → Prop → Prop where
  | atom (x y : Completion) : Reads (app K (pair x y)) (x = y)
  | meet {a b : Completion} {P Q : Prop} :
      Reads a P → Reads b Q → Reads (pair a b) (P ∧ Q)
  | reject {f : Completion} {P : Completion → Prop} :
      (∀ x, Reads (app f x) (P x)) → Reads (app K (app K f)) (∀ x, ¬ P x)
  | zero (x : Completion) : Reads (app INR x) (x = BOT)
  | neg {a : Completion} {P : Prop} : Reads a P → Reads (app INL a) (¬ P)
  | short (x y : Completion) : Reads (code x y) (x = y)

theorem include_old (d : DecodesExt a P) : Reads a P := by
  induction d with
  | atom x y => exact .atom x y
  | meet _ _ i j => exact .meet i j
  | reject _ i => exact .reject i
  | zero x => exact .zero x
  | neg _ i => exact .neg i

theorem Reads.unique (d : Reads a P) (u : Reads a Q) : P = Q := by
  induction d generalizing Q with
  | atom x y =>
    generalize h : app K (pair x y) = v at u
    cases u with
    | atom => obtain ⟨rfl,rfl⟩ := pair_eq.mp (const_inj h); rfl
    | meet => exact (const_ne_pair _ _ _ h).elim
    | reject => exact (const_ne_pair _ _ _ (const_inj h).symm).elim
    | zero => exact (inr_ne_atom _ _ _ h.symm).elim
    | neg => exact (inl_ne_const _ _ h.symm).elim
    | short => exact (ne_const _ _ _ h.symm).elim
  | @meet a b _ _ _ _ i j =>
    generalize h : pair a b = v at u
    cases u with
    | atom | reject => exact (const_ne_pair _ _ _ h.symm).elim
    | zero => exact (inr_ne_pair _ _ _ h.symm).elim
    | neg => exact (inl_ne_pair _ _ _ h.symm).elim
    | short => exact (ne_pair _ _ _ _ h.symm).elim
    | meet m n =>
      obtain ⟨rfl,rfl⟩ := pair_eq.mp h
      rw [i m,j n]
  | @reject f _ _ i =>
    generalize h : app K (app K f) = v at u
    cases u with
    | atom => exact (const_ne_pair _ _ _ (const_inj h)).elim
    | meet => exact (const_ne_pair _ _ _ h).elim
    | zero => exact (inr_ne_reject _ _ h.symm).elim
    | neg => exact (inl_ne_const _ _ h.symm).elim
    | short => exact (ne_const _ _ _ h.symm).elim
    | reject m =>
      obtain rfl := const_inj (const_inj h)
      exact congrArg (fun t : Completion → Prop => ∀ x, ¬ t x) (funext fun x => i x (m x))
  | zero x =>
    generalize h : app INR x = v at u
    cases u with
    | atom => exact (inr_ne_atom _ _ _ h).elim
    | meet => exact (inr_ne_pair _ _ _ h).elim
    | reject => exact (inr_ne_reject _ _ h).elim
    | neg => exact (inl_ne_inr _ _ h.symm).elim
    | short => exact (ne_right _ _ _ h.symm).elim
    | zero => obtain rfl := inr_inj h; rfl
  | @neg a _ _ i =>
    generalize h : app INL a = v at u
    cases u with
    | atom | reject => exact (inl_ne_const _ _ h).elim
    | meet => exact (inl_ne_pair _ _ _ h).elim
    | zero => exact (inl_ne_inr _ _ h).elim
    | short => exact (ne_left _ _ _ h.symm).elim
    | neg m => obtain rfl := inl_inj h; rw [i m]
  | short x y =>
    generalize h : code x y = v at u
    cases u with
    | atom | reject => exact (ne_const _ _ _ h).elim
    | meet => exact (ne_pair _ _ _ _ h).elim
    | zero => exact (ne_right _ _ _ h).elim
    | neg => exact (ne_left _ _ _ h).elim
    | short => obtain ⟨rfl,rfl⟩ := injective h; rfl

def TrueAt (p e : Completion) := ∃ P, Reads (app p e) P ∧ P

theorem conservative (h : Z2FORM p) : TrueAt p e ↔ Holds p e := by
  obtain ⟨P,d⟩ := h e
  exact ⟨fun ⟨_,u,k⟩ => ⟨P,d,u.unique (include_old d) ▸ k⟩,
    fun ⟨_,u,k⟩ => ⟨_,include_old u,k⟩⟩

theorem meaning (f g e : Completion) :
    TrueAt (comp B (SUBS(comp PAIR f, g))) e ↔ app f e = app g e := by
  have d : Reads (app (comp B (SUBS(comp PAIR f, g))) e) (app f e = app g e) := by
    rw [Completion.comp_apply,Completion.subs_apply,Completion.comp_apply]
    exact .short _ _
  exact ⟨fun ⟨_,u,k⟩ => u.unique d ▸ k,fun k => ⟨_,d,k⟩⟩

theorem valid (f g : Completion) :
    (∀ e, TrueAt (comp B (SUBS(comp PAIR f, g))) e) ↔ f = g := by
  simp only [meaning]
  exact ⟨ext_app,fun h _ => by rw [h]⟩

end ShortEquality

/-! ## Conservative extension of `CompletedWorkZ2` -/

theorem flat_form_to_ext {p : Completion} (h : CompletedWorkZ2.Z2FORM p) : Z2FORM p :=
  fun e => let ⟨P, d⟩ := h e; ⟨P, .of_flat d⟩

theorem flat_holds_iff_ext {p e : Completion} (h : CompletedWorkZ2.Z2FORM p) :
    Flat.Holds p e ↔ Holds p e := by
  obtain ⟨P, d⟩ := h e
  have de : DecodesExt (app p e) P := .of_flat d
  constructor
  · rintro ⟨Q, dQ, hQ⟩; exact ⟨Q, .of_flat dQ, hQ⟩
  · rintro ⟨Q, dQ, hQ⟩; exact ⟨P, d, (de.unique dQ).symm ▸ hQ⟩

theorem flat_seq_to_ext {p q : Completion} (h : Flat.Seq p q) : Z2SEQ p q :=
  ⟨flat_form_to_ext h.1, flat_form_to_ext h.2.1, fun _ he =>
    (flat_holds_iff_ext h.2.1).mp (h.apply ((flat_holds_iff_ext h.1).mpr he))⟩

theorem flat_proof_to_ext {z : Completion} (h : CompletedWorkZ2.Z2PROOF z) : Z2PROOF z := by
  obtain ⟨p, q, rfl, s⟩ := h
  exact ⟨p, q, rfl, flat_seq_to_ext s⟩

theorem flat_valid_to_ext {p : Completion} (h : CompletedWorkZ2.Z2VALID p) : Z2VALID p :=
  ⟨flat_form_to_ext h.1, fun e => (flat_holds_iff_ext h.1).mp (h.2 e)⟩

/-! ## Helper identifications with `Shallow.Basis.concrete` -/

private theorem zhd_eq : ZHD = Basis.concrete.hd := by
  apply ext_app; intro x
  rw [CompletedWorkZ2.zhd_def, box_at]
  simp only [Basis.hd, Basis.concrete, tran_apply, Completion.identity_apply]

private theorem ztl_eq : ZTL = Basis.concrete.tl := by
  apply ext_app; intro x
  rw [CompletedWorkZ2.ztl_def, box_at]
  simp only [Basis.tl, Basis.concrete, tran_apply, Completion.identity_apply]
  congr 1; rw [app_embed]; rfl

private theorem zunc_eq : ZUNC = Basis.concrete.unc := by
  have b_app_app : ∀ f g : Completion, app (app B f) g = comp f g := fun _ _ => rfl
  apply ext_app; intro p; apply ext_app; intro e; apply ext_app; intro x
  rw [CompletedWorkZ2.zunc_def, Completion.comp_apply, tran_apply, tran_apply,
    Completion.comp_apply, b_app_app, Completion.comp_apply, b_app_app, Completion.comp_apply]
  exact (Cut.OpenModel.body_at p e x).symm

private theorem zdeny_eq (p : Completion) : app ZDENY p = Basis.concrete.all p := by
  rw [zdeny_apply, zunc_eq]; rfl

private theorem zneg_eq (p : Completion) :
    app ZNEG p = Basis.concrete.all (comp p Basis.concrete.tl) := by
  rw [zneg_apply, zdeny_eq, ztl_eq]

private theorem zfalse_eq :
    ZFALSE = Basis.concrete.atom (app K BOT) (app K TOP) := by
  rw [CompletedWorkZ2.zfalse_def, zeq_apply]; rfl

private theorem ztrue_eq :
    ZTRUE = Basis.concrete.atom (app K BOT) (app K BOT) := by
  rw [CompletedWorkZ2.ztrue_def, zeq_apply]; rfl

private theorem zhit_eq (p : Completion) :
    app ZHIT p = SUBS(comp PAIR (app ZDENY p), ZFALSE) := zhit_apply p

private theorem zlow_at (e : Completion) : app ZLOW e = pair BOT e := by
  rw [CompletedWorkZ2.zlow_def]
  change app (Basis.concrete.push BOT I) e = pair BOT e
  rw [Basis.push_at, bot_apply, Completion.identity_apply]

private theorem zhigh_at (e : Completion) : app ZHIGH e = pair TOP e := by
  rw [CompletedWorkZ2.zhigh_def]
  change app (Basis.concrete.push TOP I) e = pair TOP e
  rw [Basis.push_at, top_apply, Completion.identity_apply]

private theorem extremes_pair (f x e : Completion) :
    app (comp f ZLOW) e ≤ app f (pair x e) ∧ app f (pair x e) ≤ app (comp f ZHIGH) e := by
  rw [Completion.comp_apply, Completion.comp_apply, zlow_at, zhigh_at]
  exact ⟨app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨embed_bot_le _, le_rfl⟩),
    app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨le_embed_top _, le_rfl⟩)⟩

/-! ## Decoding and truth lemmas for `DecodesExt` -/

private theorem DecodesExt.holds (d : DecodesExt (app p e) P) : Holds p e ↔ P := by
  constructor
  · rintro ⟨_, i, h⟩; exact i.unique d ▸ h
  · exact fun h => ⟨_, d, h⟩

private theorem decodes_dot_iff :
    DecodesExt (app (comp p q) e) P ↔ DecodesExt (app p (app q e)) P := by
  rw [Completion.comp_apply]

private theorem holds_dot (p q e : Completion) :
    Holds (comp p q) e ↔ Holds p (app q e) := by
  simp only [Holds, Completion.comp_apply]

private theorem form_pull (h : Z2FORM p) (q : Completion) : Z2FORM (comp p q) :=
  fun e => let ⟨P, d⟩ := h (app q e); ⟨P, decodes_dot_iff.mpr d⟩

private theorem decodes_atom (p q e : Completion) :
    DecodesExt (app (comp K SUBS(comp PAIR p, q)) e) (app p e = app q e) := by
  rw [Completion.comp_apply]
  change DecodesExt (app K (app (Basis.concrete.push p q) e)) _
  rw [Basis.push_at]
  exact .atom _ _

private theorem form_atom (p q : Completion) : Z2FORM (comp K SUBS(comp PAIR p, q)) :=
  fun e => ⟨_, decodes_atom p q e⟩

private theorem holds_atom (p q e : Completion) :
    Holds (comp K SUBS(comp PAIR p, q)) e ↔ app p e = app q e :=
  (decodes_atom p q e).holds

private theorem decodes_zero (f e : Completion) :
    DecodesExt (app (comp INR f) e) (app f e = BOT) := by
  rw [Completion.comp_apply]
  exact .zero _

private theorem form_zero (f : Completion) : Z2FORM (comp INR f) :=
  fun e => ⟨_, decodes_zero f e⟩

private theorem holds_zero (f e : Completion) :
    Holds (comp INR f) e ↔ app f e = BOT :=
  (decodes_zero f e).holds

private theorem decodes_inl_iff :
    DecodesExt (app (comp INL p) e) R ↔ ∃ P, DecodesExt (app p e) P ∧ R = (¬ P) := by
  rw [Completion.comp_apply]
  exact ⟨DecodesExt.of_neg, by rintro ⟨_, i, rfl⟩; exact .neg i⟩

private theorem form_inl_iff : Z2FORM (comp INL p) ↔ Z2FORM p := by
  constructor
  · intro h e
    obtain ⟨_, d⟩ := h e
    obtain ⟨P, i, _⟩ := decodes_inl_iff.mp d
    exact ⟨P, i⟩
  · intro h e
    obtain ⟨P, d⟩ := h e
    exact ⟨¬ P, decodes_inl_iff.mpr ⟨P, d, rfl⟩⟩

private theorem holds_inl (h : Z2FORM p) (e : Completion) :
    Holds (comp INL p) e ↔ ¬ Holds p e := by
  obtain ⟨P, d⟩ := h e
  have dn : DecodesExt (app (comp INL p) e) (¬ P) := decodes_inl_iff.mpr ⟨P, d, rfl⟩
  rw [dn.holds, d.holds]

private theorem decodes_push_iff :
    DecodesExt (app SUBS(comp PAIR p, q) e) R ↔
      ∃ P Q, DecodesExt (app p e) P ∧ DecodesExt (app q e) Q ∧ R = (P ∧ Q) := by
  change DecodesExt (app (Basis.concrete.push p q) e) R ↔ _
  rw [Basis.push_at]
  exact ⟨DecodesExt.of_pair, by rintro ⟨_, _, i, j, rfl⟩; exact .meet i j⟩

private theorem form_push_iff : Z2FORM SUBS(comp PAIR p, q) ↔ Z2FORM p ∧ Z2FORM q := by
  constructor
  · intro h
    have both (e : Completion) : (∃ P, DecodesExt (app p e) P) ∧ (∃ Q, DecodesExt (app q e) Q) := by
      obtain ⟨_, d⟩ := h e
      obtain ⟨_, _, m, n, _⟩ := decodes_push_iff.mp d
      exact ⟨⟨_, m⟩, ⟨_, n⟩⟩
    exact ⟨fun e => (both e).1, fun e => (both e).2⟩
  · rintro ⟨hp, hq⟩ e
    obtain ⟨P, dp⟩ := hp e
    obtain ⟨Q, dq⟩ := hq e
    exact ⟨P ∧ Q, decodes_push_iff.mpr ⟨P, Q, dp, dq, rfl⟩⟩

private theorem holds_push (p q e : Completion) :
    Holds SUBS(comp PAIR p, q) e ↔ Holds p e ∧ Holds q e := by
  constructor
  · rintro ⟨_, d, h⟩
    obtain ⟨_, _, i, j, rfl⟩ := decodes_push_iff.mp d
    exact ⟨⟨_, i, h.1⟩, ⟨_, j, h.2⟩⟩
  · rintro ⟨⟨_, i, m⟩, ⟨_, j, n⟩⟩
    exact ⟨_, decodes_push_iff.mpr ⟨_, _, i, j, rfl⟩, m, n⟩

private theorem decodes_deny_iff :
    DecodesExt (app (app ZDENY q) e) R ↔
      ∃ G : Completion → Prop, (∀ x, DecodesExt (app q (pair x e)) (G x)) ∧ R = (∀ x, ¬ G x) := by
  rw [zdeny_eq, Basis.all_at]
  constructor
  · intro d
    obtain ⟨G, i, rfl⟩ := d.of_reject
    exact ⟨G, fun x => by simpa only [body_at] using i x, rfl⟩
  · rintro ⟨G, i, rfl⟩
    exact .reject fun x => by rw [body_at]; exact i x

private theorem form_deny_iff :
    Z2FORM (app ZDENY q) ↔ ∀ x e, ∃ P, DecodesExt (app q (pair x e)) P := by
  constructor
  · intro h x e
    obtain ⟨_, d⟩ := h e
    obtain ⟨_, i, _⟩ := decodes_deny_iff.mp d
    exact ⟨_, i x⟩
  · intro h e
    refine ⟨_, decodes_deny_iff.mpr ⟨fun x => Holds q (pair x e), fun x => ?_, rfl⟩⟩
    dsimp only
    obtain ⟨P, d⟩ := h x e
    rw [propext d.holds]
    exact d

private theorem holds_deny (h : Z2FORM (app ZDENY q)) (e : Completion) :
    Holds (app ZDENY q) e ↔ ∀ x, ¬ Holds q (pair x e) := by
  constructor
  · rintro ⟨_, d, hd⟩ x
    obtain ⟨G, i, rfl⟩ := decodes_deny_iff.mp d
    exact mt (i x).holds.mp (hd x)
  · intro hn
    refine ⟨_, decodes_deny_iff.mpr ⟨fun _ => False, fun x => ?_, rfl⟩, fun _ h => h⟩
    obtain ⟨P, d⟩ := form_deny_iff.mp h x e
    have np : ¬ P := mt d.holds.mpr (hn x)
    rw [← propext (iff_false_intro np)]
    exact d

private theorem form_tl_iff : Z2FORM (comp p ZTL) ↔ Z2FORM p := by
  refine ⟨fun i e => ?_, fun h => form_pull h ZTL⟩
  obtain ⟨P, d⟩ := i (pair e e)
  rw [decodes_dot_iff, ztl_eq, Basis.tl_pair] at d
  exact ⟨P, d⟩

private theorem form_pack_iff :
    Z2FORM (comp q SUBS(comp PAIR ZHD, ZTL)) ↔ Z2FORM (app ZDENY q) := by
  rw [form_deny_iff]
  constructor
  · intro i x e
    obtain ⟨P, d⟩ := i (pair x e)
    rw [decodes_dot_iff] at d
    change DecodesExt (app q (app (Basis.concrete.push ZHD ZTL) (pair x e))) P at d
    rw [Basis.push_at, zhd_eq, ztl_eq, Basis.hd_pair, Basis.tl_pair] at d
    exact ⟨P, d⟩
  · intro i e
    obtain ⟨P, d⟩ := i (app ZHD e) (app ZTL e)
    refine ⟨P, ?_⟩
    rw [decodes_dot_iff]
    change DecodesExt (app q (app (Basis.concrete.push ZHD ZTL) e)) P
    rw [Basis.push_at]
    exact d

private theorem form_neg_iff : Z2FORM (app ZNEG p) ↔ Z2FORM p := by
  rw [zneg_apply, form_deny_iff]
  constructor
  · intro h e
    obtain ⟨P, d⟩ := h e e
    rw [decodes_dot_iff, ztl_eq, Basis.tl_pair] at d
    exact ⟨P, d⟩
  · intro h x e
    obtain ⟨P, d⟩ := h e
    exact ⟨P, by rw [decodes_dot_iff, ztl_eq, Basis.tl_pair]; exact d⟩

private theorem holds_neg (h : Z2FORM p) (e : Completion) :
    Holds (app ZNEG p) e ↔ ¬ Holds p e := by
  rw [zneg_apply, holds_deny (form_deny_iff.mpr fun x e => by
    obtain ⟨P, d⟩ := h e
    exact ⟨P, by rw [decodes_dot_iff, ztl_eq, Basis.tl_pair]; exact d⟩)]
  simp only [holds_dot, ztl_eq, Basis.tl_pair]
  exact ⟨fun k => k e, fun k _ => k⟩

private theorem form_all (h : Z2FORM p) : Z2FORM (app ZALL p) := by
  rw [zall_apply]
  exact form_deny_iff.mpr fun x e => (form_neg_iff.mpr h) (pair x e)

private theorem holds_all (h : Z2FORM p) (e : Completion) :
    Holds (app ZALL p) e ↔ ∀ x, Holds p (pair x e) := by
  rw [zall_apply, holds_deny (by rw [← zall_apply]; exact form_all h)]
  refine forall_congr' fun x => ?_
  rw [holds_neg h, not_not]

private theorem form_imp (hp : Z2FORM p) (hq : Z2FORM q) : Z2FORM (app (app ZIMP p) q) := by
  rw [zimp_apply]
  exact form_neg_iff.mpr (form_push_iff.mpr ⟨hp, form_neg_iff.mpr hq⟩)

private theorem holds_imp (hp : Z2FORM p) (hq : Z2FORM q) (e : Completion) :
    Holds (app (app ZIMP p) q) e ↔ (Holds p e → Holds q e) := by
  rw [zimp_apply, holds_neg (form_push_iff.mpr ⟨hp, form_neg_iff.mpr hq⟩),
    holds_push, holds_neg hq]
  tauto

private theorem form_false : Z2FORM ZFALSE := by
  rw [CompletedWorkZ2.zfalse_def, zeq_apply]; exact form_atom _ _

private theorem not_holds_false (e : Completion) : ¬ Holds ZFALSE e := by
  rw [CompletedWorkZ2.zfalse_def, zeq_apply, holds_atom, k_apply, k_apply]
  exact fun h => Behavior.bot_ne_top (embedding.injective h)

private theorem form_true : Z2FORM ZTRUE := by
  rw [CompletedWorkZ2.ztrue_def, zeq_apply]; exact form_atom _ _

private theorem holds_true (e : Completion) : Holds ZTRUE e := by
  rw [CompletedWorkZ2.ztrue_def, zeq_apply, holds_atom]

private theorem proof_push_iff (p q : Completion) :
    Z2PROOF SUBS(comp PAIR p, q) ↔ Z2SEQ p q := by
  constructor
  · rintro ⟨a, b, h, s⟩
    have ha : a = p := by
      have := congrArg (fun t => comp ZHD t) h
      rw [zhd_push, zhd_push] at this; exact this.symm
    have hb : b = q := by
      have := congrArg (fun t => comp ZTL t) h
      rw [ztl_push, ztl_push] at this; exact this.symm
    exact ha ▸ hb ▸ s
  · exact fun s => ⟨p, q, rfl, s⟩

private theorem proof_project {z : Completion} (h : Z2PROOF z) :
    Z2SEQ (comp ZHD z) (comp ZTL z) := by
  obtain ⟨p, q, rfl, s⟩ := h
  rwa [zhd_push, ztl_push]

private theorem proof_hit_iff (p : Completion) :
    Z2PROOF (app ZHIT p) ↔ Z2FORM (app ZDENY p) ∧ ∀ e, ∃ x, Holds p (pair x e) := by
  rw [zhit_apply, proof_push_iff]
  constructor
  · intro s
    refine ⟨s.1, fun e => Classical.byContradiction fun k => ?_⟩
    exact not_holds_false e (s.2.2 e ((holds_deny s.1 e).mpr fun x hx => k ⟨x, hx⟩))
  · rintro ⟨hf, hex⟩
    refine ⟨hf, form_false, fun e u => ?_⟩
    obtain ⟨x, hx⟩ := hex e
    exact ((holds_deny hf e).mp u x hx).elim

/-! ## Foundation: `cover` 16 clauses + equality export (`reflect`) -/

theorem z2_pull {z x : Completion} (h : Z2PROOF z) : Z2PROOF (comp z x) := by
  obtain ⟨p, q, rfl, s⟩ := h
  have e : comp SUBS(comp PAIR p, q) x = SUBS(comp PAIR (comp p x), comp q x) :=
    Basis.concrete.push_dot p q x
  rw [e]
  exact ⟨comp p x, comp q x, rfl, form_pull s.1 x, form_pull s.2.1 x, fun t ht =>
    (holds_dot q x t).mpr (s.2.2 (app x t) ((holds_dot p x t).mp ht))⟩

theorem z2_form_atom (x y : Completion) : Z2FORM (comp K SUBS(comp PAIR x, y)) :=
  form_atom x y

theorem z2_form_to_ok {p : Completion} (h : Z2FORM p) : Z2PROOF SUBS(comp PAIR p, p) :=
  (proof_push_iff p p).mpr ⟨h, h, fun _ => id⟩

theorem z2_ok_to_form {p : Completion} (h : Z2PROOF SUBS(comp PAIR p, p)) : Z2FORM p :=
  ((proof_push_iff p p).mp h).1

theorem z2_chain {z u : Completion}
    (h1 : Z2PROOF z) (h2 : Z2PROOF SUBS(comp PAIR (comp ZTL z), u)) :
    Z2PROOF SUBS(comp PAIR (comp ZHD z), u) := by
  have s1 := proof_project h1
  have s2 := (proof_push_iff _ _).mp h2
  exact (proof_push_iff _ _).mpr ⟨s1.1, s2.2.1, fun e he => s2.2.2 e (s1.2.2 e he)⟩

theorem z2_both {z u : Completion}
    (h1 : Z2PROOF z) (h2 : Z2PROOF SUBS(comp PAIR (comp ZHD z), u)) :
    Z2PROOF SUBS(comp PAIR (comp ZHD z), SUBS(comp PAIR (comp ZTL z), u)) := by
  have s1 := proof_project h1
  have s2 := (proof_push_iff _ _).mp h2
  exact (proof_push_iff _ _).mpr ⟨s1.1, form_push_iff.mpr ⟨s1.2.1, s2.2.1⟩, fun e he =>
    (holds_push _ _ e).mpr ⟨s1.2.2 e he, s2.2.2 e he⟩⟩

theorem z2_left {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR p, q), p) :=
  (proof_push_iff _ _).mpr ⟨form_push_iff.mpr ⟨hp, hq⟩, hp, fun e h => ((holds_push p q e).mp h).1⟩

theorem z2_right {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR p, q), q) :=
  (proof_push_iff _ _).mpr ⟨form_push_iff.mpr ⟨hp, hq⟩, hq, fun e h => ((holds_push p q e).mp h).2⟩

theorem z2_deny_intro {p q : Completion}
    (h : Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp p ZTL), comp q SUBS(comp PAIR ZHD, ZTL)), ZFALSE)) :
    Z2PROOF SUBS(comp PAIR p, app ZDENY q) := by
  have s := (proof_push_iff _ _).mp h
  obtain ⟨hi, hj⟩ := form_push_iff.mp s.1
  have hm := form_pack_iff.mp hj
  refine (proof_push_iff _ _).mpr ⟨form_tl_iff.mp hi, hm, fun e he => ?_⟩
  apply (holds_deny hm e).mpr
  intro x hx
  apply not_holds_false (pair x e)
  apply s.2.2 (pair x e)
  rw [holds_push, holds_dot, holds_dot]
  refine ⟨by rwa [ztl_eq, Basis.tl_pair], ?_⟩
  change Holds q (app (Basis.concrete.push ZHD ZTL) (pair x e))
  rw [Basis.push_at, zhd_eq, ztl_eq, Basis.hd_pair, Basis.tl_pair]
  exact hx

theorem z2_deny_elim {q : Completion} (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp (app ZDENY q) ZTL), comp q SUBS(comp PAIR ZHD, ZTL)), ZFALSE) := by
  have hd : Z2FORM (app ZDENY q) := form_deny_iff.mpr fun x e => hq (pair x e)
  refine (proof_push_iff _ _).mpr ⟨form_push_iff.mpr ⟨form_pull hd ZTL, form_pack_iff.mpr hd⟩,
    form_false, fun t ht => ?_⟩
  rw [holds_push, holds_dot, holds_dot] at ht
  have h1 := (holds_deny hd (app ZTL t)).mp ht.1 (app ZHD t)
  have h2 : Holds q (pair (app ZHD t) (app ZTL t)) := by
    have := ht.2
    change Holds q (app (Basis.concrete.push ZHD ZTL) t) at this
    rwa [Basis.push_at] at this
  exact (h1 h2).elim

theorem z2_dne {p : Completion} (hp : Z2FORM p) :
    Z2PROOF SUBS(comp PAIR (app ZNEG (app ZNEG p)), p) := by
  refine (proof_push_iff _ _).mpr ⟨form_neg_iff.mpr (form_neg_iff.mpr hp), hp, fun e h => ?_⟩
  rw [holds_neg (form_neg_iff.mpr hp), holds_neg hp] at h
  exact Classical.byContradiction h

theorem z2_identity :
    Z2PROOF SUBS(comp PAIR (app ZDENY ZFALSE), comp K SUBS(comp PAIR I, I)) :=
  flat_proof_to_ext CompletedWorkZ2.z2_identity

theorem z2_replace {p : Completion} (hp : Z2FORM p) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp K SUBS(comp PAIR ZLEFT, ZRIGHT)),
      comp p SUBS(comp PAIR ZRIGHT, ZTL)), comp p SUBS(comp PAIR ZLEFT, ZTL)) := by
  refine (proof_push_iff _ _).mpr ⟨form_push_iff.mpr ⟨form_atom _ _, form_pull hp _⟩,
    form_pull hp _, fun e h => ?_⟩
  rw [holds_push, holds_atom, holds_dot] at h
  rw [holds_dot]
  change Holds p (app (Basis.concrete.push ZLEFT ZTL) e)
  have h2 := h.2
  change Holds p (app (Basis.concrete.push ZRIGHT ZTL) e) at h2
  rw [Basis.push_at] at h2 ⊢
  rwa [h.1]

private theorem zinv_guard_form {p : Completion} (hp : Z2FORM (app ZINV p)) : Z2FORM p := by
  intro x
  rw [CompletedWorkZ2.zinv_def, Completion.comp_apply] at hp
  obtain ⟨_, k⟩ := form_deny_iff.mp hp x x
  rw [tran_apply, Completion.comp_apply, zpush_apply] at k
  obtain ⟨P, _, i, _, _⟩ := decodes_push_iff.mp k
  have hi : app (app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) ZHD) p) (pair x x) = app p x := by
    have hcb : ∀ f g t : Completion,
        app (app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) f) g) t =
          app g (app f t) := by
      intro f g t; approximate_completion; rw [Behavior.cb_app, Behavior.comp_apply]
    rw [hcb, zhd_eq, Basis.hd_pair]
  rw [hi] at i
  exact ⟨P, i⟩

private theorem zinv_at {p : Completion} (hp : Z2FORM (app ZINV p)) (t : Completion) :
    Holds (app ZINV p) t ↔ ∀ x, Holds p x → app t (app ZLEFT x) = app t (app ZRIGHT x) := by
  have hcb : ∀ f g : Completion,
      app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) f) g = comp g f := by
    intro f g; apply ext_app; intro u; approximate_completion; rw [Behavior.cb_app, Behavior.comp_apply]
  have hz : app ZINV p = app ZDENY SUBS(comp PAIR (comp p ZHD),
      app ZNEG (comp K SUBS(comp PAIR SUBS(ZTL, comp ZLEFT ZHD), SUBS(ZTL, comp ZRIGHT ZHD)))) := by
    rw [CompletedWorkZ2.zinv_def, Completion.comp_apply, tran_apply, Completion.comp_apply,
      zpush_apply, hcb, zeq_apply]
  rw [hz] at hp ⊢
  rw [holds_deny hp]
  refine forall_congr' fun x => ?_
  rw [holds_push, holds_dot, zhd_eq, Basis.hd_pair, holds_neg (form_atom _ _), holds_atom,
    subs_apply, subs_apply, Completion.comp_apply, Completion.comp_apply, ztl_eq,
    Basis.hd_pair, Basis.tl_pair, not_and, not_not]

theorem z2_fixed {p b : Completion} (h : Z2PROOF (app (app ZPRE p) b)) :
    Z2PROOF (app (app ZPOST p) b) := by
  rw [zpre_apply, proof_push_iff] at h
  rw [zpost_apply, proof_push_iff]
  refine ⟨zinv_guard_form h.1, form_atom _ _, fun x hx => ?_⟩
  rw [holds_atom, Completion.comp_apply, Completion.comp_apply]
  refine FixRespect.least (P := Holds p) ?_ x hx
  intro t dt
  apply (zinv_at h.1 _).mp
  exact (holds_dot _ _ t).mp (h.2.2 t ((zinv_at h.1 t).mpr dt))

private theorem zzero_form : Z2FORM ZZERO := by
  rw [CompletedWorkZ2.zzero_def, zeq_apply]; exact form_atom _ _

private theorem zzero_at (y f e : Completion) :
    Holds ZZERO (pair y (pair f e)) ↔ app f y = BOT := by
  rw [CompletedWorkZ2.zzero_def, zeq_apply, holds_atom, subs_apply, Completion.comp_apply,
    k_apply, zhd_eq, ztl_eq, Basis.hd_pair, Basis.tl_pair, Basis.hd_pair]

private theorem zinner_form {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZINNER q) := by
  have hcb : ∀ f g : Completion,
      app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) f) g = comp g f := by
    intro f g; apply ext_app; intro u; approximate_completion; rw [Behavior.cb_app, Behavior.comp_apply]
  rw [CompletedWorkZ2.zinner_def, Completion.comp_apply, tran_apply, Completion.comp_apply, hcb]
  exact form_all (form_imp (form_pull hq _) zzero_form)

private theorem zspec_form {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZSPEC q) := by
  rw [CompletedWorkZ2.zspec_def, Completion.comp_apply, subs_apply, Completion.comp_apply,
    Completion.comp_apply, tran_apply, Completion.comp_apply, zpush_apply]
  exact form_all (form_push_iff.mpr ⟨form_imp zzero_form (zinner_form hq),
    form_imp (zinner_form hq) zzero_form⟩)

private theorem zspec_at {q : Completion} (hq : Z2FORM q) (p e : Completion) :
    Holds (app ZSPEC q) (pair p e) ↔
      ∀ f, app p f = BOT ↔ Polar.vanish (fun x => Holds q (pair x e)) f := by
  have hcb : ∀ f g : Completion,
      app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) f) g = comp g f := by
    intro f g; apply ext_app; intro u; approximate_completion; rw [Behavior.cb_app, Behavior.comp_apply]
  have hzspec : app ZSPEC q =
      app ZALL SUBS(comp PAIR (app (app ZIMP ZZERO) (app ZINNER q)),
        app (app ZIMP (app ZINNER q)) ZZERO) := by
    rw [CompletedWorkZ2.zspec_def, Completion.comp_apply, subs_apply, Completion.comp_apply,
      Completion.comp_apply, tran_apply, Completion.comp_apply, zpush_apply]
  have hzinner : app ZINNER q =
      app ZALL (app (app ZIMP (comp q SUBS(comp PAIR ZHD, comp (comp ZTL ZTL) ZTL))) ZZERO) := by
    rw [CompletedWorkZ2.zinner_def, Completion.comp_apply, tran_apply, Completion.comp_apply,
      hcb, zpush_apply]
  have hskip : ∀ y f : Completion,
      app SUBS(comp PAIR ZHD, comp (comp ZTL ZTL) ZTL) (pair y (pair f (pair p e))) = pair y e := by
    intro y f
    change app (Basis.concrete.push ZHD (comp (comp ZTL ZTL) ZTL)) _ = _
    rw [Basis.push_at, Completion.comp_apply, Completion.comp_apply, zhd_eq, ztl_eq,
      Basis.hd_pair, Basis.tl_pair, Basis.tl_pair, Basis.tl_pair]
  rw [hzspec, holds_all (form_push_iff.mpr ⟨form_imp zzero_form (zinner_form hq),
    form_imp (zinner_form hq) zzero_form⟩)]
  refine forall_congr' fun f => ?_
  rw [holds_push, holds_imp zzero_form (zinner_form hq), holds_imp (zinner_form hq) zzero_form,
    zzero_at, hzinner, holds_all (form_imp (form_pull hq _) zzero_form)]
  simp only [holds_imp (form_pull hq _) zzero_form, holds_dot, hskip, zzero_at, Polar.vanish]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem z2_collect {q : Completion} (hq : Z2FORM q) :
    Z2PROOF (app ZHIT (app ZSPEC q)) := by
  rw [proof_hit_iff]
  refine ⟨form_deny_iff.mpr fun x e => zspec_form hq (pair x e), fun e => ?_⟩
  refine ⟨Polar.hull (fun x => Holds q (pair x e)), ?_⟩
  exact (zspec_at hq _ e).mpr (Polar.zero _)

theorem z2_separation :
    Z2PROOF SUBS(comp PAIR
      SUBS(comp PAIR
        (comp K SUBS(comp PAIR SUBS(comp B ZHD, comp CI (comp ZHD ZTL)), SUBS(comp B ZHD, comp CI (comp ZTL ZTL)))),
        app ZNEG (comp K SUBS(comp PAIR (comp ZHD ZTL), comp ZTL ZTL))),
      comp K SUBS(comp PAIR SUBS(ZHD, app K TOP), SUBS(ZHD, app K BOT))) :=
  flat_proof_to_ext CompletedWorkZ2.z2_separation

theorem z2_reflect {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR x, y))) : x = y := by
  have s := (proof_push_iff _ _).mp h
  apply ext_app; intro e
  exact (holds_atom x y e).mp (s.2.2 e (holds_true e))

/-! ## Formation, shape exports, and outer-shape laws -/

theorem z2_form_push {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2FORM SUBS(comp PAIR p, q) := form_push_iff.mpr ⟨hp, hq⟩

theorem z2_form_comp {p x : Completion} (hp : Z2FORM p) : Z2FORM (comp p x) := form_pull hp x

theorem z2_form_deny {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZDENY p) :=
  form_deny_iff.mpr fun x e => hp (pair x e)

theorem z2_form_lhs {z : Completion} (h : Z2PROOF z) : Z2FORM (comp ZHD z) := (proof_project h).1

theorem z2_form_rhs {z : Completion} (h : Z2PROOF z) : Z2FORM (comp ZTL z) := (proof_project h).2.1

theorem z2_form_neg_in {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZNEG p) := form_neg_iff.mpr hp

theorem z2_form_neg_out {p : Completion} (hp : Z2FORM (app ZNEG p)) : Z2FORM p := form_neg_iff.mp hp

theorem z2_form_all {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZALL p) := form_all hp

theorem z2_form_imp {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2FORM (app (app ZIMP p) q) := form_imp hp hq

theorem z2_form_hit {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZHIT p) := by
  rw [zhit_apply]; exact z2_form_push (z2_form_deny hp) form_false

theorem z2_form_inner {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZINNER q) := zinner_form hq

theorem z2_form_spec {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZSPEC q) := zspec_form hq

theorem z2_form_request {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZREQUEST q) := by
  rw [zrequest_apply]; exact z2_form_hit (z2_form_spec hq)

theorem z2_form_inv {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZINV p) := by
  have hcb : ∀ f g : Completion,
      app (app (Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))) f) g = comp g f := by
    intro f g; apply ext_app; intro u; approximate_completion; rw [Behavior.cb_app, Behavior.comp_apply]
  rw [CompletedWorkZ2.zinv_def, Completion.comp_apply, tran_apply, Completion.comp_apply,
    zpush_apply, hcb, zeq_apply]
  exact z2_form_deny (z2_form_push (z2_form_comp hp) (z2_form_neg_in (z2_form_atom _ _)))

theorem z2_form_pre {p b : Completion} (hp : Z2FORM p) : Z2FORM (app (app ZPRE p) b) := by
  rw [zpre_apply]; exact z2_form_push (z2_form_inv hp) (z2_form_comp (z2_form_inv hp))

theorem z2_form_post {p b : Completion} (hp : Z2FORM p) : Z2FORM (app (app ZPOST p) b) := by
  rw [zpost_apply]; exact z2_form_push hp (z2_form_atom _ _)

theorem z2_proof_form {z : Completion} (h : Z2PROOF z) : Z2FORM z := by
  obtain ⟨p, q, rfl, s⟩ := h; exact z2_form_push s.1 s.2.1

theorem z2_form_nstrict {p : Completion} (hp : Z2FORM p) : app p BOT ≠ BOT := by
  obtain ⟨_, d⟩ := hp BOT; exact d.ne_bot

theorem z2_proof_nstrict {z : Completion} (h : Z2PROOF z) : app z BOT ≠ BOT :=
  z2_form_nstrict (z2_proof_form h)

theorem z2_export_pack {p : Completion} (h : Z2PROOF p) :
    SUBS(comp PAIR (comp ZHD p), comp ZTL p) = p := by
  obtain ⟨a, b, rfl, _⟩ := h
  rw [zhd_push, ztl_push]

theorem z2_export_le_k_div {p : Completion} (h : Z2PROOF p) : p ≤ app K DIV := by
  obtain ⟨a, b, rfl, _⟩ := h
  apply le_of_app_le; intro e
  rw [k_apply]
  apply (Work.strict_div _).mp
  change app (app (Basis.concrete.push a b) e) BOT = BOT
  rw [Basis.push_at, Horn.pair_at, bot_apply, bot_apply]

theorem z2_export_y_comp {p : Completion} (h : Z2PROOF p) : comp Y p = BOT := by
  obtain ⟨a, b, rfl, _⟩ := h
  apply ext_app; intro e
  rw [Completion.comp_apply, bot_apply]
  change app Y (app (Basis.concrete.push a b) e) = BOT
  rw [Basis.push_at]
  exact le_antisymm (Y_le (by rw [Horn.pair_at, bot_apply, bot_apply])) (embed_bot_le _)

theorem z2_export_strict_y {p : Completion} (h : Z2PROOF p) : app (app Y p) BOT = BOT := by
  rw [UniqueFix.unfold]
  obtain ⟨a, b, rfl, _⟩ := h
  change app (app (Basis.concrete.push a b) _) BOT = BOT
  rw [Basis.push_at, Horn.pair_at, bot_apply, bot_apply]

theorem z2_export_strict_app {p x : Completion} (h : Z2PROOF p) : app (app p x) BOT = BOT := by
  obtain ⟨a, b, rfl, _⟩ := h
  change app (app (Basis.concrete.push a b) x) BOT = BOT
  rw [Basis.push_at, Horn.pair_at, bot_apply, bot_apply]

private theorem decodes_split {v : Completion} {P : Prop} (d : DecodesExt v P) :
    (app v BOT = BOT ∧ app v TOP = TOP) ∨ (∃ u, v = app K u) := by
  cases d with
  | atom | reject => exact Or.inr ⟨_, rfl⟩
  | zero x => exact Or.inr ⟨app CI x, inr_eq_k_box x⟩
  | meet =>
    left
    exact ⟨by rw [Horn.pair_at, bot_apply, bot_apply], by rw [Horn.pair_at, top_apply, top_apply]⟩
  | neg _ =>
    left
    constructor
    · apply ext_app; intro t; rw [inl_apply, bot_apply, bot_apply]
    · apply ext_app; intro t; rw [inl_apply, top_apply, top_apply]

theorem z2_outer_nclosure {p : Completion} (hp : Z2FORM p) : app V p ≠ p := by
  obtain ⟨_, d⟩ := hp TOP
  intro k
  exact d.proper (le_antisymm (le_embed_top _) (extensive k TOP))

theorem z2_outer_nle_top {p : Completion} (hp : Z2FORM p) : ¬ TOP ≤ app p TOP := by
  obtain ⟨_, d⟩ := hp TOP
  exact fun j => d.proper (le_antisymm (le_embed_top _) j)

theorem z2_outer_y_comp {p : Completion} (hp : Z2FORM p) : comp Y p = TRAN(p, BOT) := by
  apply ext_app; intro e
  rw [Completion.comp_apply, tran_apply]
  obtain ⟨_, d⟩ := hp e
  rcases decodes_split d with ⟨hb, _⟩ | ⟨u, hu⟩
  · rw [hb]; exact le_antisymm (Y_le hb.le) (embed_bot_le _)
  · rw [UniqueFix.unfold (app p e), hu, k_apply, k_apply]

theorem z2_outer_form_k_y {p : Completion} (hp : Z2FORM p) : Z2FORM (app K (app Y p)) := by
  intro e; rw [k_apply, UniqueFix.unfold]; exact hp _

theorem z2_outer_const {p : Completion} (hp : Z2FORM p) (hns : app (app p BOT) BOT ≠ BOT) :
    comp K (comp Y p) = p := by
  obtain ⟨_, d0⟩ := hp BOT
  have hu0 : ∃ u, app p BOT = app K u := (decodes_split d0).resolve_left (fun h => hns h.1)
  obtain ⟨u, hu⟩ := hu0
  apply ext_app; intro e
  obtain ⟨_, de⟩ := hp e
  have hconst : ∃ v, app p e = app K v := by
    refine (decodes_split de).resolve_left ?_
    rintro ⟨hb, _⟩
    have v := app_mono (app_mono (le_refl p) (embed_bot_le e)) (le_refl BOT)
    rw [hu, k_apply, hb] at v
    apply d0.ne_bot
    apply ext_app; intro t
    rw [hu, k_apply, bot_apply]
    exact le_antisymm v (embed_bot_le _)
  obtain ⟨v, hv⟩ := hconst
  rw [Completion.comp_apply, Completion.comp_apply, UniqueFix.unfold (app p e), hv, k_apply]

/-! ## Native binary sequent relation `Z2SEQ` rules -/

theorem z2_seq_refl {p : Completion} (hp : Z2FORM p) : Z2SEQ p p := ⟨hp, hp, fun _ => id⟩
theorem z2_seq_form_lhs {p q : Completion} (h : Z2SEQ p q) : Z2FORM p := h.1
theorem z2_seq_form_rhs {p q : Completion} (h : Z2SEQ p q) : Z2FORM q := h.2.1

theorem z2_seq_trans {p q r : Completion} (h1 : Z2SEQ p q) (h2 : Z2SEQ q r) : Z2SEQ p r :=
  ⟨h1.1, h2.2.1, fun e he => h2.2.2 e (h1.2.2 e he)⟩

theorem z2_seq_pull {p q x : Completion} (h : Z2SEQ p q) : Z2SEQ (comp p x) (comp q x) :=
  ⟨form_pull h.1 x, form_pull h.2.1 x, fun e he =>
    (holds_dot q x e).mpr (h.2.2 (app x e) ((holds_dot p x e).mp he))⟩

theorem z2_seq_of_proof {z : Completion} (h : Z2PROOF z) : Z2SEQ (comp ZHD z) (comp ZTL z) :=
  proof_project h

theorem z2_seq_of_push {p q : Completion} (h : Z2PROOF SUBS(comp PAIR p, q)) : Z2SEQ p q :=
  (proof_push_iff p q).mp h

theorem z2_push_of_seq {p q : Completion} (h : Z2SEQ p q) : Z2PROOF SUBS(comp PAIR p, q) :=
  (proof_push_iff p q).mpr h

theorem z2_seq_left {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2SEQ SUBS(comp PAIR p, q) p := (proof_push_iff _ _).mp (z2_left hp hq)

theorem z2_seq_right {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2SEQ SUBS(comp PAIR p, q) q := (proof_push_iff _ _).mp (z2_right hp hq)

theorem z2_seq_pair {p q r : Completion} (h1 : Z2SEQ p q) (h2 : Z2SEQ p r) :
    Z2SEQ p SUBS(comp PAIR q, r) :=
  ⟨h1.1, form_push_iff.mpr ⟨h1.2.1, h2.2.1⟩, fun e he =>
    (holds_push q r e).mpr ⟨h1.2.2 e he, h2.2.2 e he⟩⟩

theorem z2_seq_true_to_valid {p : Completion} (h : Z2SEQ ZTRUE p) : Z2VALID p :=
  ⟨h.2.1, fun e => h.2.2 e (holds_true e)⟩

theorem z2_valid_to_seq_true {p : Completion} (h : Z2VALID p) : Z2SEQ ZTRUE p :=
  ⟨form_true, h.1, fun e _ => h.2 e⟩

theorem z2_seq_mp {p q : Completion} (h : Z2SEQ p q) (hp : Z2VALID p) : Z2VALID q :=
  ⟨h.2.1, fun e => h.2.2 e (hp.2 e)⟩

theorem z2_seq_neg_in {p q : Completion} (h : Z2SEQ p q) : Z2SEQ (app ZNEG q) (app ZNEG p) :=
  ⟨form_neg_iff.mpr h.2.1, form_neg_iff.mpr h.1, fun e hnq =>
    (holds_neg h.1 e).mpr (fun hp => (holds_neg h.2.1 e).mp hnq (h.2.2 e hp))⟩

theorem z2_seq_neg_out {p q : Completion} (h : Z2SEQ (app ZNEG q) (app ZNEG p)) : Z2SEQ p q := by
  have hp := form_neg_iff.mp h.2.1
  have hq := form_neg_iff.mp h.1
  refine ⟨hp, hq, fun e hpe => Classical.byContradiction fun hnq => ?_⟩
  exact (holds_neg hp e).mp (h.2.2 e ((holds_neg hq e).mpr hnq)) hpe

theorem z2_seq_deny {p q : Completion} (h : Z2SEQ p q) : Z2SEQ (app ZDENY q) (app ZDENY p) := by
  have hdp := z2_form_deny h.1
  have hdq := z2_form_deny h.2.1
  refine ⟨hdq, hdp, fun e hq => (holds_deny hdp e).mpr fun x hpx =>
    (holds_deny hdq e).mp hq x (h.2.2 (pair x e) hpx)⟩

theorem z2_seq_all {p q : Completion} (h : Z2SEQ p q) : Z2SEQ (app ZALL p) (app ZALL q) := by
  refine ⟨form_all h.1, form_all h.2.1, fun e hp => (holds_all h.2.1 e).mpr fun x =>
    h.2.2 (pair x e) ((holds_all h.1 e).mp hp x)⟩

theorem z2_seq_hit_transport {p q : Completion} (hp : Z2PROOF (app ZHIT p)) (h : Z2SEQ p q) :
    Z2PROOF (app ZHIT q) := by
  rw [proof_hit_iff] at hp ⊢
  exact ⟨z2_form_deny h.2.1, fun e => let ⟨x, hx⟩ := hp.2 e; ⟨x, h.2.2 (pair x e) hx⟩⟩

theorem z2_seq_hit_export {p q : Completion}
    (hp : Z2PROOF (app ZHIT p)) (h : Z2SEQ p (comp q ZTL)) : Z2VALID q := by
  rw [proof_hit_iff] at hp
  refine ⟨form_tl_iff.mp h.2.1, fun e => ?_⟩
  obtain ⟨x, hx⟩ := hp.2 e
  have := h.2.2 (pair x e) hx
  rwa [holds_dot, ztl_eq, Basis.tl_pair] at this

theorem z2_seq_false_to_valid_neg {p : Completion} (h : Z2SEQ p ZFALSE) : Z2VALID (app ZNEG p) :=
  ⟨form_neg_iff.mpr h.1, fun e => (holds_neg h.1 e).mpr fun hp => not_holds_false e (h.2.2 e hp)⟩

theorem z2_valid_neg_to_seq_false {p : Completion} (h : Z2VALID (app ZNEG p)) : Z2SEQ p ZFALSE := by
  have hp := form_neg_iff.mp h.1
  exact ⟨hp, form_false, fun e hpe => ((holds_neg hp e).mp (h.2 e) hpe).elim⟩

theorem z2_seq_false_invalid {p : Completion} (h : Z2SEQ p ZFALSE) : ¬ Z2VALID p :=
  fun hv => not_holds_false BOT (h.2.2 BOT (hv.2 BOT))

theorem z2_seq_imp_in {p q : Completion} (h : Z2SEQ p q) : Z2VALID (app (app ZIMP p) q) :=
  ⟨form_imp h.1 h.2.1, fun e => (holds_imp h.1 h.2.1 e).mpr (h.2.2 e)⟩

theorem z2_seq_imp_out {p q : Completion} (h : Z2VALID (app (app ZIMP p) q)) : Z2SEQ p q := by
  rw [zimp_apply] at h
  obtain ⟨hp, hnq⟩ := form_push_iff.mp (form_neg_iff.mp h.1)
  have hq := form_neg_iff.mp hnq
  refine ⟨hp, hq, fun e hpe => ?_⟩
  have := h.2 e
  rw [← zimp_apply, holds_imp hp hq] at this
  exact this hpe

/-! ## Natural combinator Huffman bridges (`COMP INR f`, `COMP INL p`) -/

theorem z2_form_inr (f : Completion) : Z2FORM (comp INR f) := form_zero f

theorem z2_form_inr_id : Z2FORM INR := by
  have e : comp INR I = INR := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  rw [← e]; exact form_zero I

theorem z2_valid_inr_in {f : Completion} (h : f = BOT) : Z2VALID (comp INR f) :=
  ⟨form_zero f, fun e => (holds_zero f e).mpr (by rw [h, bot_apply])⟩

theorem z2_valid_inr_out {f : Completion} (h : Z2VALID (comp INR f)) : f = BOT := by
  apply ext_app; intro e
  rw [bot_apply]
  exact (holds_zero f e).mp (h.2 e)

theorem z2_seq_inr_bot_to_valid {p : Completion} (h : Z2SEQ (comp INR BOT) p) : Z2VALID p :=
  ⟨h.2.1, fun e => h.2.2 e ((holds_zero BOT e).mpr (bot_apply e))⟩

theorem z2_valid_to_seq_inr_bot {p : Completion} (h : Z2VALID p) : Z2SEQ (comp INR BOT) p :=
  ⟨form_zero BOT, h.1, fun e _ => h.2 e⟩

theorem z2_seq_inr_zero_in {f g : Completion} (h : g ≤ comp DIV f) :
    Z2SEQ (comp INR f) (comp INR g) :=
  ⟨form_zero f, form_zero g, fun e he =>
    (holds_zero g e).mpr ((Work.guarded_zero f g).mpr h e ((holds_zero f e).mp he))⟩

theorem z2_seq_inr_zero_out {f g : Completion} (h : Z2SEQ (comp INR f) (comp INR g)) :
    g ≤ comp DIV f :=
  (Work.guarded_zero f g).mp fun e he =>
    (holds_zero g e).mp (h.2.2 e ((holds_zero f e).mpr he))

theorem z2_seq_inr_mask_in {f g : Completion} (h : app ZMASK g ≤ app ZMASK f) :
    Z2SEQ (comp INR f) (comp INR g) :=
  z2_seq_inr_zero_in (CompletedWorkZ2.zmask_le_out h)

theorem z2_seq_inr_mask_out {f g : Completion} (h : Z2SEQ (comp INR f) (comp INR g)) :
    app ZMASK g ≤ app ZMASK f :=
  CompletedWorkZ2.zmask_le_in (z2_seq_inr_zero_out h)

theorem z2_seq_inr_strict_in {f : Completion} (h : app f BOT = BOT) :
    Z2SEQ INR (comp INR f) := by
  have e : comp INR I = INR := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  have ed : comp DIV I = DIV := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  have hseq := z2_seq_inr_zero_in (f := I) (g := f) (by rw [ed]; exact (Work.strict_div f).mp h)
  rwa [e] at hseq

theorem z2_seq_inr_strict_out {f : Completion} (h : Z2SEQ INR (comp INR f)) :
    app f BOT = BOT := by
  have e : comp INR I = INR := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  have ed : comp DIV I = DIV := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  have h' : Z2SEQ (comp INR I) (comp INR f) := by rwa [e]
  have j := z2_seq_inr_zero_out h'
  rw [ed] at j
  exact (Work.strict_div f).mpr j

theorem z2_seq_inr_to_legacy (f : Completion) :
    Z2SEQ (comp INR f) (comp K SUBS(comp PAIR f, app K BOT)) :=
  ⟨form_zero f, form_atom _ _, fun e he => by
    rw [holds_atom, k_apply]; exact (holds_zero f e).mp he⟩

theorem z2_seq_legacy_to_inr (f : Completion) :
    Z2SEQ (comp K SUBS(comp PAIR f, app K BOT)) (comp INR f) :=
  ⟨form_atom _ _, form_zero f, fun e he => by
    rw [holds_zero]; rw [holds_atom, k_apply] at he; exact he⟩

theorem z2_form_inl_in {p : Completion} (hp : Z2FORM p) : Z2FORM (comp INL p) :=
  form_inl_iff.mpr hp

theorem z2_form_inl_out {p : Completion} (hp : Z2FORM (comp INL p)) : Z2FORM p :=
  form_inl_iff.mp hp

theorem z2_valid_inl_invalid {p : Completion} (h : Z2VALID (comp INL p)) : ¬ Z2VALID p := by
  intro hv
  exact (holds_inl hv.1 BOT).mp (h.2 BOT) (hv.2 BOT)

theorem z2_seq_inl_in {p q : Completion} (h : Z2SEQ p q) :
    Z2SEQ (comp INL q) (comp INL p) :=
  ⟨form_inl_iff.mpr h.2.1, form_inl_iff.mpr h.1, fun e hnq =>
    (holds_inl h.1 e).mpr fun hp => (holds_inl h.2.1 e).mp hnq (h.2.2 e hp)⟩

theorem z2_seq_inl_out {p q : Completion} (h : Z2SEQ (comp INL q) (comp INL p)) :
    Z2SEQ p q := by
  have hp := form_inl_iff.mp h.2.1
  have hq := form_inl_iff.mp h.1
  refine ⟨hp, hq, fun e hpe => Classical.byContradiction fun hnq => ?_⟩
  exact (holds_inl hp e).mp (h.2.2 e ((holds_inl hq e).mpr hnq)) hpe

theorem z2_seq_inl_dne_l {p : Completion} (hp : Z2FORM p) :
    Z2SEQ (comp INL (comp INL p)) p :=
  ⟨form_inl_iff.mpr (form_inl_iff.mpr hp), hp, fun e h => by
    rw [holds_inl (form_inl_iff.mpr hp), holds_inl hp] at h
    exact Classical.byContradiction h⟩

theorem z2_seq_inl_dne_r {p : Completion} (hp : Z2FORM p) :
    Z2SEQ p (comp INL (comp INL p)) :=
  ⟨hp, form_inl_iff.mpr (form_inl_iff.mpr hp), fun e h => by
    rw [holds_inl (form_inl_iff.mpr hp), holds_inl hp]
    exact not_not.mpr h⟩

theorem z2_seq_neg_to_inl {p : Completion} (hp : Z2FORM p) :
    Z2SEQ (app ZNEG p) (comp INL p) :=
  ⟨form_neg_iff.mpr hp, form_inl_iff.mpr hp, fun e h =>
    (holds_inl hp e).mpr ((holds_neg hp e).mp h)⟩

theorem z2_seq_inl_to_neg {p : Completion} (hp : Z2FORM p) :
    Z2SEQ (comp INL p) (app ZNEG p) :=
  ⟨form_inl_iff.mpr hp, form_neg_iff.mpr hp, fun e h =>
    (holds_neg hp e).mpr ((holds_inl hp e).mp h)⟩

theorem z2_seq_inr_top_to_inl {p : Completion} (h : Z2SEQ p (comp INR TOP)) :
    Z2VALID (comp INL p) :=
  ⟨form_inl_iff.mpr h.1, fun e => (holds_inl h.1 e).mpr fun hp => by
    have hz := (holds_zero TOP e).mp (h.2.2 e hp)
    rw [top_apply] at hz
    exact Behavior.bot_ne_top (embedding.injective hz.symm)⟩

theorem z2_valid_inl_to_seq_inr_top {p : Completion} (h : Z2VALID (comp INL p)) :
    Z2SEQ p (comp INR TOP) := by
  have hp := form_inl_iff.mp h.1
  exact ⟨hp, form_zero TOP, fun e hpe => ((holds_inl hp e).mp (h.2 e) hpe).elim⟩

theorem z2_seq_inr_top_invalid {p : Completion} (h : Z2SEQ p (comp INR TOP)) : ¬ Z2VALID p :=
  z2_valid_inl_invalid (z2_seq_inr_top_to_inl h)

theorem z2_nstrict_inl_inr_in {f : Completion} (h : app f BOT ≠ BOT) :
    Z2VALID (comp INL (comp INR f)) :=
  ⟨form_inl_iff.mpr (form_zero f), fun e => (holds_inl (form_zero f) e).mpr fun hz =>
    h (le_antisymm ((app_mono le_rfl (embed_bot_le e)).trans_eq ((holds_zero f e).mp hz)) (embed_bot_le _))⟩

theorem z2_nstrict_inl_inr_out {f : Completion} (h : Z2VALID (comp INL (comp INR f))) :
    app f BOT ≠ BOT :=
  fun hb => (holds_inl (form_zero f) BOT).mp (h.2 BOT) ((holds_zero f BOT).mpr hb)

theorem z2_hit_inr_in {f : Completion} (h : comp f ZLOW = BOT) :
    Z2PROOF (app ZHIT (comp INR f)) := by
  rw [proof_hit_iff]
  refine ⟨z2_form_deny (form_zero f), fun e => ⟨BOT, (holds_zero f (pair BOT e)).mpr ?_⟩⟩
  have he := congrArg (fun t => app t e) h
  rwa [Completion.comp_apply, zlow_at, bot_apply] at he

theorem z2_hit_inr_out {f : Completion} (h : Z2PROOF (app ZHIT (comp INR f))) :
    comp f ZLOW = BOT := by
  rw [proof_hit_iff] at h
  apply ext_app; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [bot_apply]
  exact le_antisymm ((extremes_pair f x e).1.trans_eq ((holds_zero f (pair x e)).mp hx)) (embed_bot_le _)

theorem z2_hit_inl_inr_in {f : Completion} (h : app (comp f ZHIGH) BOT ≠ BOT) :
    Z2PROOF (app ZHIT (comp INL (comp INR f))) := by
  rw [proof_hit_iff]
  refine ⟨z2_form_deny (form_inl_iff.mpr (form_zero f)), fun e =>
    ⟨TOP, (holds_inl (form_zero f) (pair TOP e)).mpr fun hz => ?_⟩⟩
  have hle : app (comp f ZHIGH) BOT ≤ app f (pair TOP e) := by
    rw [Completion.comp_apply, zhigh_at]
    exact app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨le_rfl, embed_bot_le e⟩)
  exact h (le_antisymm (hle.trans_eq ((holds_zero f (pair TOP e)).mp hz)) (embed_bot_le _))

theorem z2_hit_inl_inr_out {f : Completion} (h : Z2PROOF (app ZHIT (comp INL (comp INR f)))) :
    app (comp f ZHIGH) BOT ≠ BOT := by
  rw [proof_hit_iff] at h
  obtain ⟨x, hx⟩ := h.2 BOT
  intro hb
  have hz : app f (pair x BOT) = BOT :=
    le_antisymm ((extremes_pair f x BOT).2.trans_eq hb) (embed_bot_le _)
  exact (holds_inl (form_zero f) (pair x BOT)).mp hx ((holds_zero f (pair x BOT)).mpr hz)

theorem z2_seq_false_elim {p : Completion} (hp : Z2FORM p) : Z2SEQ ZFALSE p :=
  ⟨form_false, hp, fun e h => (not_holds_false e h).elim⟩

theorem z2_seq_inr_top_elim {p : Completion} (hp : Z2FORM p) : Z2SEQ (comp INR TOP) p :=
  ⟨form_zero TOP, hp, fun e h => by
    have hz := (holds_zero TOP e).mp h
    rw [top_apply] at hz
    exact (Behavior.bot_ne_top (embedding.injective hz.symm)).elim⟩

theorem z2_seq_weaken {p q : Completion} (hp : Z2FORM p) (hq : Z2VALID q) : Z2SEQ p q :=
  ⟨hp, hq.1, fun e _ => hq.2 e⟩

theorem z2_valid_all {p : Completion} (hp : Z2VALID p) : Z2VALID (app ZALL p) :=
  ⟨form_all hp.1, fun e => (holds_all hp.1 e).mpr fun x => hp.2 (pair x e)⟩

theorem z2_seq_false_deny {p : Completion} (h : Z2SEQ p ZFALSE) : Z2VALID (app ZDENY p) :=
  ⟨z2_form_deny h.1, fun e => (holds_deny (z2_form_deny h.1) e).mpr fun x hx =>
    not_holds_false (pair x e) (h.2.2 (pair x e) hx)⟩

theorem z2_nstrict_seq_inr_top_in {f : Completion} (h : app f BOT ≠ BOT) :
    Z2SEQ (comp INR f) (comp INR TOP) :=
  ⟨form_zero f, form_zero TOP, fun e he => by
    have hle : app f BOT ≤ BOT := (app_mono le_rfl (embed_bot_le e)).trans_eq ((holds_zero f e).mp he)
    exact (h (le_antisymm hle (embed_bot_le _))).elim⟩

theorem z2_nstrict_seq_inr_top_out {f : Completion} (h : Z2SEQ (comp INR f) (comp INR TOP)) :
    app f BOT ≠ BOT := fun hb => by
  have hz := (holds_zero TOP BOT).mp (h.2.2 BOT ((holds_zero f BOT).mpr hb))
  rw [top_apply] at hz
  exact Behavior.bot_ne_top (embedding.injective hz.symm)

theorem z2_nstrict_seq_false_in {f : Completion} (h : app f BOT ≠ BOT) :
    Z2SEQ (comp INR f) ZFALSE :=
  ⟨form_zero f, form_false, fun e he => by
    have hle : app f BOT ≤ BOT := (app_mono le_rfl (embed_bot_le e)).trans_eq ((holds_zero f e).mp he)
    exact (h (le_antisymm hle (embed_bot_le _))).elim⟩

theorem z2_nstrict_seq_false_out {f : Completion} (h : Z2SEQ (comp INR f) ZFALSE) :
    app f BOT ≠ BOT := fun hb =>
  not_holds_false BOT (h.2.2 BOT ((holds_zero f BOT).mpr hb))

theorem z2_form_k_pair (x : Completion) : Z2FORM (comp K (app PAIR x)) := by
  intro e
  rw [Completion.comp_apply]
  exact ⟨x = e, .atom x e⟩

theorem z2_invalid_k_pair (x : Completion) : ¬ Z2VALID (comp K (app PAIR x)) := by
  intro hv
  have h1 : DecodesExt (app (comp K (app PAIR x)) BOT) (x = BOT) := by
    rw [Completion.comp_apply]; exact .atom x BOT
  have h2 : DecodesExt (app (comp K (app PAIR x)) TOP) (x = TOP) := by
    rw [Completion.comp_apply]; exact .atom x TOP
  have hb : x = BOT := h1.holds.mp (hv.2 BOT)
  have ht : x = TOP := h2.holds.mp (hv.2 TOP)
  exact Behavior.bot_ne_top (embedding.injective (hb.symm.trans ht))

/-! ## Existing `z2.theory` bridges lifted to `DecodesExt` -/

theorem z2_valid_neg_false : Z2VALID (app ZNEG ZFALSE) :=
  ⟨form_neg_iff.mpr form_false, fun e => (holds_neg form_false e).mpr (not_holds_false e)⟩

theorem z2_valid_neg_invalid {p : Completion} (h : Z2VALID (app ZNEG p)) : ¬ Z2VALID p := by
  intro hv
  exact (holds_neg hv.1 BOT).mp (h.2 BOT) (hv.2 BOT)

theorem z2_valid_nless_in {x y : Completion} (h : ¬ x ≤ y) :
    Z2VALID (app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y))) := by
  refine ⟨form_neg_iff.mpr (form_atom _ _), fun e => ?_⟩
  rw [holds_neg (form_atom _ _), holds_atom, sup_app, k_apply, k_apply, sup_eq_right]
  exact h

theorem z2_valid_nless_out {x y : Completion}
    (h : Z2VALID (app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y)))) : ¬ x ≤ y := by
  have j := h.2 BOT
  rw [holds_neg (form_atom _ _), holds_atom, sup_app, k_apply, k_apply, sup_eq_right] at j
  exact j

theorem z2_equal_in {x y : Completion} (h : x = y) :
    Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR x, y)) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_equal_in h)

theorem z2_order_in {x y : Completion} (h : x ≤ y) :
    Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR (x ⊔ y), y)) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_order_in h)

theorem z2_order_out {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR (x ⊔ y), y))) : x ≤ y :=
  sup_eq_right.mp (z2_reflect h)

theorem z2_zero_in {f g : Completion} (h : g ≤ comp DIV f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT)) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_zero_in h)

theorem z2_zero_out {f g : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT))) : g ≤ comp DIV f := by
  have s := (proof_push_iff _ _).mp h
  apply (Work.guarded_zero f g).mp
  intro e he
  have j := s.2.2 e ((holds_atom _ _ e).mpr (by rw [k_apply]; exact he))
  rwa [holds_atom, k_apply] at j

theorem z2_strict_in {f : Completion} (h : app f BOT = BOT) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR I, app K BOT)),
      comp K SUBS(comp PAIR f, app K BOT)) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_strict_in h)

theorem z2_strict_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR I, app K BOT)),
      comp K SUBS(comp PAIR f, app K BOT))) : app f BOT = BOT := by
  have j := z2_zero_out h
  have e : comp DIV I = DIV := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  rw [e] at j
  exact (Work.strict_div f).mpr j

theorem z2_nstrict_valid_in {f : Completion} (h : app f BOT ≠ BOT) :
    Z2VALID (app ZNEG (comp K SUBS(comp PAIR f, app K BOT))) :=
  flat_valid_to_ext (CompletedWorkZ2.z2_nstrict_valid_in h)

theorem z2_nstrict_valid_out {f : Completion}
    (h : Z2VALID (app ZNEG (comp K SUBS(comp PAIR f, app K BOT)))) : app f BOT ≠ BOT := by
  have j := h.2 BOT
  rw [holds_neg (form_atom _ _), holds_atom, k_apply] at j
  exact j

theorem z2_constants_in {x y : Completion} (h : ¬ x ≤ y) :
    Z2PROOF SUBS(comp PAIR ZTRUE,
      app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y))) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_constants_in h)

theorem z2_constants_out {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE,
      app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y)))) : ¬ x ≤ y := by
  have s := (proof_push_iff _ _).mp h
  have j := s.2.2 BOT (holds_true BOT)
  rw [holds_neg (form_atom _ _), holds_atom, sup_app, k_apply, k_apply, sup_eq_right] at j
  exact j

theorem z2_valid_order_in {x y : Completion} (h : x ≤ y) :
    Z2VALID (comp K SUBS(comp PAIR (x ⊔ y), y)) :=
  flat_valid_to_ext (CompletedWorkZ2.z2_valid_order_in h)

theorem z2_valid_order_out {x y : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (x ⊔ y), y))) : x ≤ y := by
  apply sup_eq_right.mp; apply ext_app; intro e
  exact (holds_atom _ _ e).mp (h.2 e)

theorem z2_valid_equal_in {x y : Completion} (h : x = y) :
    Z2VALID (comp K SUBS(comp PAIR x, y)) :=
  flat_valid_to_ext (CompletedWorkZ2.z2_valid_eq_in h)

theorem z2_valid_equal_out {x y : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR x, y))) : x = y := by
  apply ext_app; intro e; exact (holds_atom x y e).mp (h.2 e)

theorem z2_valid_closure_in {f : Completion} (h : app V f = f) :
    Z2VALID (comp K SUBS(comp PAIR (app V f), f)) :=
  flat_valid_to_ext (CompletedWorkZ2.z2_valid_closure_in h)

theorem z2_valid_closure_out {f : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (app V f), f))) : app V f = f :=
  z2_valid_equal_out h

theorem z2_valid_strict_in {f : Completion} (h : app f BOT = BOT) :
    Z2VALID (comp K SUBS(comp PAIR (app f BOT), app K BOT)) :=
  flat_valid_to_ext (CompletedWorkZ2.z2_valid_strict_in h)

theorem z2_valid_strict_out {f : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (app f BOT), app K BOT))) : app f BOT = BOT := by
  have j := z2_valid_equal_out h
  apply ext_app; intro e
  have h1 := congrArg (fun t => app t e) j
  rw [k_apply] at h1
  rw [h1, bot_apply]

theorem z2_proof_true_to_valid {p : Completion} (h : Z2PROOF SUBS(comp PAIR ZTRUE, p)) :
    Z2VALID p := z2_seq_true_to_valid ((proof_push_iff _ _).mp h)

theorem z2_valid_to_proof_true {p : Completion} (h : Z2VALID p) :
    Z2PROOF SUBS(comp PAIR ZTRUE, p) := (proof_push_iff _ _).mpr (z2_valid_to_seq_true h)

theorem z2_valid_mp {z : Completion} (hp : Z2PROOF z) (hv : Z2VALID (comp ZHD z)) :
    Z2VALID (comp ZTL z) := z2_seq_mp (proof_project hp) hv

theorem z2_valid_weaken {p q : Completion} (hp : Z2FORM p) (hq : Z2VALID q) :
    Z2PROOF SUBS(comp PAIR p, q) :=
  (proof_push_iff _ _).mpr ⟨hp, hq.1, fun e _ => hq.2 e⟩

theorem z2_valid_form {p : Completion} (h : Z2VALID p) : Z2FORM p := h.1

theorem z2_valid_comp {p x : Completion} (h : Z2VALID p) : Z2VALID (comp p x) :=
  ⟨form_pull h.1 x, fun e => (holds_dot p x e).mpr (h.2 (app x e))⟩

theorem z2_valid_push_in {p q : Completion} (hp : Z2VALID p) (hq : Z2VALID q) :
    Z2VALID SUBS(comp PAIR p, q) :=
  ⟨form_push_iff.mpr ⟨hp.1, hq.1⟩, fun e => (holds_push p q e).mpr ⟨hp.2 e, hq.2 e⟩⟩

theorem z2_valid_push_left {p q : Completion} (h : Z2VALID SUBS(comp PAIR p, q)) : Z2VALID p :=
  ⟨(form_push_iff.mp h.1).1, fun e => ((holds_push p q e).mp (h.2 e)).1⟩

theorem z2_valid_push_right {p q : Completion} (h : Z2VALID SUBS(comp PAIR p, q)) : Z2VALID q :=
  ⟨(form_push_iff.mp h.1).2, fun e => ((holds_push p q e).mp (h.2 e)).2⟩

theorem z2_proof_imp_in {p q : Completion} (h : Z2PROOF SUBS(comp PAIR p, q)) :
    Z2VALID (app (app ZIMP p) q) := z2_seq_imp_in ((proof_push_iff p q).mp h)

theorem z2_proof_imp_out {p q : Completion} (h : Z2VALID (app (app ZIMP p) q)) :
    Z2PROOF SUBS(comp PAIR p, q) := (proof_push_iff p q).mpr (z2_seq_imp_out h)

theorem z2_proof_valid_lhs_in {z : Completion} (hp : Z2PROOF z) (hv : Z2VALID (comp ZHD z)) :
    Z2VALID z := by
  obtain ⟨p, q, rfl, s⟩ := hp
  rw [zhd_push] at hv
  exact z2_valid_push_in hv (z2_seq_mp s hv)

theorem z2_proof_valid_lhs_out {z : Completion} (hp : Z2PROOF z) (hv : Z2VALID z) :
    Z2VALID (comp ZHD z) := by
  obtain ⟨p, q, rfl, _⟩ := hp
  rw [zhd_push]
  exact z2_valid_push_left hv

/-! ## Existential witnesses, endpoint bounds, masks, and uniqueness -/

theorem z2_hit_transport {p q : Completion}
    (hp : Z2PROOF (app ZHIT p)) (hq : Z2PROOF SUBS(comp PAIR p, q)) :
    Z2PROOF (app ZHIT q) := z2_seq_hit_transport hp ((proof_push_iff p q).mp hq)

theorem z2_hit_export {p q : Completion}
    (hp : Z2PROOF (app ZHIT p)) (hq : Z2PROOF SUBS(comp PAIR p, comp q ZTL)) :
    Z2VALID q := z2_seq_hit_export hp ((proof_push_iff _ _).mp hq)

theorem z2_hit_intro {p f : Completion}
    (hp : Z2FORM p) (hv : Z2VALID (comp p SUBS(comp PAIR f, I))) :
    Z2PROOF (app ZHIT p) := by
  rw [proof_hit_iff]
  refine ⟨z2_form_deny hp, fun e => ⟨app f e, ?_⟩⟩
  have h1 := hv.2 e
  rw [holds_dot] at h1
  change Holds p (app (Basis.concrete.push f I) e) at h1
  rwa [Basis.push_at, Completion.identity_apply] at h1

theorem z2_hit_proj_left {p q : Completion} (h : Z2PROOF (app ZHIT SUBS(comp PAIR p, q))) :
    Z2PROOF (app ZHIT p) := by
  rw [proof_hit_iff] at h ⊢
  refine ⟨form_deny_iff.mpr fun x e => ?_, fun e => ?_⟩
  · obtain ⟨_, d⟩ := form_deny_iff.mp h.1 x e
    obtain ⟨P, _, dp, _, _⟩ := decodes_push_iff.mp d
    exact ⟨P, dp⟩
  · obtain ⟨x, hx⟩ := h.2 e
    exact ⟨x, ((holds_push p q (pair x e)).mp hx).1⟩

theorem z2_hit_proj_right {p q : Completion} (h : Z2PROOF (app ZHIT SUBS(comp PAIR p, q))) :
    Z2PROOF (app ZHIT q) := by
  rw [proof_hit_iff] at h ⊢
  refine ⟨form_deny_iff.mpr fun x e => ?_, fun e => ?_⟩
  · obtain ⟨_, d⟩ := form_deny_iff.mp h.1 x e
    obtain ⟨_, Q, _, dq, _⟩ := decodes_push_iff.mp d
    exact ⟨Q, dq⟩
  · obtain ⟨x, hx⟩ := h.2 e
    exact ⟨x, ((holds_push p q (pair x e)).mp hx).2⟩

theorem z2_hit_tl_out {q : Completion} (h : Z2PROOF (app ZHIT (comp q ZTL))) : Z2VALID q := by
  rw [proof_hit_iff] at h
  have hq : Z2FORM q := fun e => by
    obtain ⟨P, d⟩ := form_deny_iff.mp h.1 e e
    rw [decodes_dot_iff, ztl_eq, Basis.tl_pair] at d
    exact ⟨P, d⟩
  refine ⟨hq, fun e => ?_⟩
  obtain ⟨x, hx⟩ := h.2 e
  rwa [holds_dot, ztl_eq, Basis.tl_pair] at hx

theorem z2_hit_tl_in {q : Completion} (h : Z2VALID q) : Z2PROOF (app ZHIT (comp q ZTL)) := by
  rw [proof_hit_iff]
  refine ⟨z2_form_deny (form_pull h.1 ZTL), fun e => ⟨BOT, ?_⟩⟩
  rw [holds_dot, ztl_eq, Basis.tl_pair]
  exact h.2 e

theorem z2_hit_le_low_out {f g : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (f ⊔ comp g ZTL), comp g ZTL)))) :
    comp f ZLOW ≤ g := by
  rw [proof_hit_iff] at h
  apply le_of_app_le; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom, sup_app, Completion.comp_apply, ztl_eq, Basis.tl_pair, sup_eq_right] at hx
  exact (extremes_pair f x e).1.trans hx

theorem z2_hit_le_low_in {f g : Completion} (h : comp f ZLOW ≤ g) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (f ⊔ comp g ZTL), comp g ZTL))) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_bound_lower_in h)

theorem z2_hit_le_high_out {f g : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (comp g ZTL ⊔ f), f)))) :
    g ≤ comp f ZHIGH := by
  rw [proof_hit_iff] at h
  apply le_of_app_le; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom, sup_app, Completion.comp_apply, ztl_eq, Basis.tl_pair, sup_eq_right] at hx
  exact hx.trans (extremes_pair f x e).2

theorem z2_hit_le_high_in {f g : Completion} (h : g ≤ comp f ZHIGH) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (comp g ZTL ⊔ f), f))) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_bound_upper_in h)

theorem z2_hit_zero_low_out {f : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR f, app K BOT)))) :
    comp f ZLOW = BOT := by
  rw [proof_hit_iff] at h
  apply ext_app; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom, k_apply] at hx
  rw [bot_apply]
  exact le_antisymm ((extremes_pair f x e).1.trans_eq hx) (embed_bot_le _)

theorem z2_hit_zero_low_in {f : Completion} (h : comp f ZLOW = BOT) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR f, app K BOT))) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_bound_vanish_in h)

theorem z2_hit_nstrict_high_out {f : Completion}
    (h : Z2PROOF (app ZHIT (app ZNEG (comp K SUBS(comp PAIR f, app K BOT))))) :
    app (comp f ZHIGH) BOT ≠ BOT := by
  rw [proof_hit_iff] at h
  obtain ⟨x, hx⟩ := h.2 BOT
  rw [holds_neg (form_atom _ _), holds_atom, k_apply] at hx
  intro hb
  exact hx (le_antisymm ((extremes_pair f x BOT).2.trans_eq hb) (embed_bot_le _))

theorem z2_hit_nstrict_high_in {f : Completion} (h : app (comp f ZHIGH) BOT ≠ BOT) :
    Z2PROOF (app ZHIT (app ZNEG (comp K SUBS(comp PAIR f, app K BOT)))) :=
  flat_proof_to_ext (CompletedWorkZ2.z2_bound_nonzero_in h)

theorem z2_mask_zero_out {f g : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT))) : app ZMASK g ≤ app ZMASK f :=
  CompletedWorkZ2.zmask_le_in (z2_zero_out h)

theorem z2_mask_zero_in {f g : Completion} (h : app ZMASK g ≤ app ZMASK f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT)) :=
  flat_proof_to_ext (CompletedWorkZ2.zmask_zero_out h)

theorem z2_unique_eq_in {f : Completion} (h : UNIQUE f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, I)),
      comp K SUBS(comp PAIR I, app K (app Y f))) :=
  flat_proof_to_ext (CompletedWorkZ2.unique_fixproof_solve_in h)

theorem z2_unique_eq_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, I)),
      comp K SUBS(comp PAIR I, app K (app Y f)))) : UNIQUE f := by
  have s := (proof_push_iff _ _).mp h
  apply UniqueFix.iff_fixed.mpr
  refine ⟨_, (UniqueFix.unfold f).symm, fun x hx => ?_⟩
  have j := s.2.2 x ((holds_atom _ _ x).mpr (by rw [Completion.identity_apply]; exact hx))
  rwa [holds_atom, Completion.identity_apply, k_apply] at j

theorem z2_unique_post_in {f : Completion} (h : UNIQUE f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR (I ⊔ f), f)),
      comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f))) :=
  flat_proof_to_ext (CompletedWorkZ2.unique_fixproof_bound_in h)

theorem z2_unique_post_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR (I ⊔ f), f)),
      comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f)))) : UNIQUE f := by
  have s := (proof_push_iff _ _).mp h
  apply UniqueFix.iff_upper.mpr
  intro x hx
  have j := s.2.2 x ((holds_atom _ _ x).mpr
    (by rw [sup_app, Completion.identity_apply, sup_eq_right]; exact hx))
  rwa [holds_atom, sup_app, Completion.identity_apply, k_apply, sup_eq_right] at j

theorem z2_seq_unique_eq_in {f : Completion} (h : UNIQUE f) :
    Z2SEQ (comp K SUBS(comp PAIR f, I)) (comp K SUBS(comp PAIR I, app K (app Y f))) :=
  (proof_push_iff _ _).mp (z2_unique_eq_in h)

theorem z2_seq_unique_eq_out {f : Completion}
    (h : Z2SEQ (comp K SUBS(comp PAIR f, I)) (comp K SUBS(comp PAIR I, app K (app Y f)))) :
    UNIQUE f :=
  z2_unique_eq_out ((proof_push_iff _ _).mpr h)

theorem z2_seq_unique_post_in {f : Completion} (h : UNIQUE f) :
    Z2SEQ (comp K SUBS(comp PAIR (I ⊔ f), f))
      (comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f))) :=
  (proof_push_iff _ _).mp (z2_unique_post_in h)

theorem z2_seq_unique_post_out {f : Completion}
    (h : Z2SEQ (comp K SUBS(comp PAIR (I ⊔ f), f))
      (comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f)))) :
    UNIQUE f :=
  z2_unique_post_out ((proof_push_iff _ _).mpr h)

/-! ## Tactic dispatch helpers for `PomagmaVerify/Rules.lean` -/

/-- Dispatch part 1 of `CompletedWorkZ2Ext` implication rules. -/
macro "verifyZ2ExtImpl1" : tactic => `(tactic| first
  | apply CompletedWorkZ2Ext.z2_pull; assumption
  | apply CompletedWorkZ2Ext.z2_form_to_ok; assumption
  | apply CompletedWorkZ2Ext.z2_ok_to_form; assumption
  | apply CompletedWorkZ2Ext.z2_chain <;> assumption
  | apply CompletedWorkZ2Ext.z2_both <;> assumption
  | apply CompletedWorkZ2Ext.z2_left <;> assumption
  | apply CompletedWorkZ2Ext.z2_right <;> assumption
  | apply CompletedWorkZ2Ext.z2_deny_intro; assumption
  | apply CompletedWorkZ2Ext.z2_deny_elim; assumption
  | apply CompletedWorkZ2Ext.z2_dne; assumption
  | apply CompletedWorkZ2Ext.z2_replace; assumption
  | apply CompletedWorkZ2Ext.z2_fixed; assumption
  | apply CompletedWorkZ2Ext.z2_collect; assumption
  | apply CompletedWorkZ2Ext.z2_reflect; assumption
  | apply CompletedWorkZ2Ext.z2_form_push <;> assumption
  | apply CompletedWorkZ2Ext.z2_form_comp; assumption
  | apply CompletedWorkZ2Ext.z2_form_deny; assumption
  | apply CompletedWorkZ2Ext.z2_form_lhs; assumption
  | apply CompletedWorkZ2Ext.z2_form_rhs; assumption
  | apply CompletedWorkZ2Ext.z2_form_neg_in; assumption
  | apply CompletedWorkZ2Ext.z2_form_neg_out; assumption
  | apply CompletedWorkZ2Ext.z2_form_all; assumption
  | apply CompletedWorkZ2Ext.z2_form_imp <;> assumption
  | apply CompletedWorkZ2Ext.z2_form_hit; assumption
  | apply CompletedWorkZ2Ext.z2_form_inner; assumption
  | apply CompletedWorkZ2Ext.z2_form_spec; assumption
  | apply CompletedWorkZ2Ext.z2_form_request; assumption
  | apply CompletedWorkZ2Ext.z2_form_inv; assumption
  | apply CompletedWorkZ2Ext.z2_form_pre; assumption
  | apply CompletedWorkZ2Ext.z2_form_post; assumption
  | apply CompletedWorkZ2Ext.z2_proof_form; assumption
  | apply CompletedWorkZ2Ext.z2_form_nstrict; assumption
  | apply CompletedWorkZ2Ext.z2_proof_nstrict; assumption
  | apply CompletedWorkZ2Ext.z2_export_pack; assumption
  | apply CompletedWorkZ2Ext.z2_export_le_k_div; assumption
  | apply CompletedWorkZ2Ext.z2_export_y_comp; assumption
  | apply CompletedWorkZ2Ext.z2_export_strict_y; assumption
  | apply CompletedWorkZ2Ext.z2_export_strict_app; assumption
  | apply CompletedWorkZ2Ext.z2_outer_nclosure; assumption
  | apply CompletedWorkZ2Ext.z2_outer_nle_top; assumption
  | apply CompletedWorkZ2Ext.z2_outer_y_comp; assumption
  | apply CompletedWorkZ2Ext.z2_outer_form_k_y; assumption
  | apply CompletedWorkZ2Ext.z2_outer_const <;> assumption)

/-- Dispatch part 2 of `CompletedWorkZ2Ext` implication rules (`Z2SEQ` and Huffman bridges). -/
macro "verifyZ2ExtImpl2" : tactic => `(tactic| first
  | apply CompletedWorkZ2Ext.z2_seq_refl; assumption
  | apply CompletedWorkZ2Ext.z2_seq_form_lhs; assumption
  | apply CompletedWorkZ2Ext.z2_seq_form_rhs; assumption
  | apply CompletedWorkZ2Ext.z2_seq_trans <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_pull; assumption
  | apply CompletedWorkZ2Ext.z2_seq_of_proof; assumption
  | apply CompletedWorkZ2Ext.z2_seq_of_push; assumption
  | apply CompletedWorkZ2Ext.z2_push_of_seq; assumption
  | apply CompletedWorkZ2Ext.z2_seq_left <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_right <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_pair <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_true_to_valid; assumption
  | apply CompletedWorkZ2Ext.z2_valid_to_seq_true; assumption
  | apply CompletedWorkZ2Ext.z2_seq_mp <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_neg_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_neg_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_deny; assumption
  | apply CompletedWorkZ2Ext.z2_seq_all; assumption
  | apply CompletedWorkZ2Ext.z2_seq_hit_transport <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_hit_export <;> assumption
  | apply CompletedWorkZ2Ext.z2_seq_false_to_valid_neg; assumption
  | apply CompletedWorkZ2Ext.z2_valid_neg_to_seq_false; assumption
  | apply CompletedWorkZ2Ext.z2_seq_false_invalid; assumption
  | apply CompletedWorkZ2Ext.z2_seq_imp_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_imp_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_inr_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_inr_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_bot_to_valid; assumption
  | apply CompletedWorkZ2Ext.z2_valid_to_seq_inr_bot; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_zero_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_zero_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_mask_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_mask_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_strict_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_strict_out; assumption
  | apply CompletedWorkZ2Ext.z2_form_inl_in; assumption
  | apply CompletedWorkZ2Ext.z2_form_inl_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_inl_invalid; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inl_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inl_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inl_dne_l; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inl_dne_r; assumption
  | apply CompletedWorkZ2Ext.z2_seq_neg_to_inl; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inl_to_neg; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_top_to_inl; assumption
  | apply CompletedWorkZ2Ext.z2_valid_inl_to_seq_inr_top; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_top_invalid; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_inl_inr_in; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_inl_inr_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_inr_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_inr_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_inl_inr_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_inl_inr_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_false_elim; assumption
  | apply CompletedWorkZ2Ext.z2_seq_inr_top_elim; assumption
  | apply CompletedWorkZ2Ext.z2_seq_weaken <;> assumption
  | apply CompletedWorkZ2Ext.z2_valid_all; assumption
  | apply CompletedWorkZ2Ext.z2_seq_false_deny; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_seq_inr_top_in; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_seq_inr_top_out; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_seq_false_in; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_seq_false_out; assumption)

/-- Dispatch part 3 of `CompletedWorkZ2Ext` implication rules (lifted bridges). -/
macro "verifyZ2ExtImpl3" : tactic => `(tactic| first
  | apply CompletedWorkZ2Ext.z2_valid_neg_invalid; assumption
  | apply CompletedWorkZ2Ext.z2_valid_nless_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_nless_out; assumption
  | apply CompletedWorkZ2Ext.z2_equal_in; assumption
  | apply CompletedWorkZ2Ext.z2_order_in; assumption
  | apply CompletedWorkZ2Ext.z2_order_out; assumption
  | apply CompletedWorkZ2Ext.z2_zero_in; assumption
  | apply CompletedWorkZ2Ext.z2_zero_out; assumption
  | apply CompletedWorkZ2Ext.z2_strict_in; assumption
  | apply CompletedWorkZ2Ext.z2_strict_out; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_valid_in; assumption
  | apply CompletedWorkZ2Ext.z2_nstrict_valid_out; assumption
  | apply CompletedWorkZ2Ext.z2_constants_in; assumption
  | apply CompletedWorkZ2Ext.z2_constants_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_order_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_order_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_equal_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_equal_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_closure_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_closure_out; assumption
  | apply CompletedWorkZ2Ext.z2_valid_strict_in; assumption
  | apply CompletedWorkZ2Ext.z2_valid_strict_out; assumption
  | apply CompletedWorkZ2Ext.z2_proof_true_to_valid; assumption
  | apply CompletedWorkZ2Ext.z2_valid_to_proof_true; assumption
  | apply CompletedWorkZ2Ext.z2_valid_mp <;> assumption
  | apply CompletedWorkZ2Ext.z2_valid_weaken <;> assumption
  | apply CompletedWorkZ2Ext.z2_valid_form; assumption
  | apply CompletedWorkZ2Ext.z2_valid_comp; assumption
  | apply CompletedWorkZ2Ext.z2_valid_push_in <;> assumption
  | apply CompletedWorkZ2Ext.z2_valid_push_left; assumption
  | apply CompletedWorkZ2Ext.z2_valid_push_right; assumption
  | apply CompletedWorkZ2Ext.z2_proof_imp_in; assumption
  | apply CompletedWorkZ2Ext.z2_proof_imp_out; assumption
  | apply CompletedWorkZ2Ext.z2_proof_valid_lhs_in <;> assumption
  | apply CompletedWorkZ2Ext.z2_proof_valid_lhs_out <;> assumption
  | apply CompletedWorkZ2Ext.z2_hit_transport <;> assumption
  | apply CompletedWorkZ2Ext.z2_hit_export <;> assumption
  | apply CompletedWorkZ2Ext.z2_hit_intro <;> assumption
  | apply CompletedWorkZ2Ext.z2_hit_proj_left; assumption
  | apply CompletedWorkZ2Ext.z2_hit_proj_right; assumption
  | apply CompletedWorkZ2Ext.z2_hit_tl_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_tl_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_le_low_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_le_low_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_le_high_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_le_high_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_zero_low_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_zero_low_in; assumption
  | apply CompletedWorkZ2Ext.z2_hit_nstrict_high_out; assumption
  | apply CompletedWorkZ2Ext.z2_hit_nstrict_high_in; assumption
  | apply CompletedWorkZ2Ext.z2_mask_zero_out; assumption
  | apply CompletedWorkZ2Ext.z2_mask_zero_in; assumption
  | apply CompletedWorkZ2Ext.z2_unique_eq_in; assumption
  | apply CompletedWorkZ2Ext.z2_unique_eq_out; assumption
  | apply CompletedWorkZ2Ext.z2_unique_post_in; assumption
  | apply CompletedWorkZ2Ext.z2_unique_post_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_unique_eq_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_unique_eq_out; assumption
  | apply CompletedWorkZ2Ext.z2_seq_unique_post_in; assumption
  | apply CompletedWorkZ2Ext.z2_seq_unique_post_out; assumption)

/-- Dispatch all `CompletedWorkZ2Ext` implication rules. -/
macro "verifyZ2ExtImpl" : tactic => `(tactic| first
  | verifyZ2ExtImpl1
  | verifyZ2ExtImpl2
  | verifyZ2ExtImpl3)

/-- Dispatch all `CompletedWorkZ2Ext` ground/unconditional facts. -/
macro "verifyZ2ExtFact" : tactic => `(tactic| first
  | exact CompletedWorkZ2Ext.z2_form_atom _ _
  | exact CompletedWorkZ2Ext.z2_identity
  | exact CompletedWorkZ2Ext.z2_separation
  | exact CompletedWorkZ2Ext.z2_valid_neg_false
  | exact CompletedWorkZ2Ext.z2_form_inr _
  | exact CompletedWorkZ2Ext.z2_form_inr_id
  | exact CompletedWorkZ2Ext.z2_seq_inr_to_legacy _
  | exact CompletedWorkZ2Ext.z2_seq_legacy_to_inr _
  | exact CompletedWorkZ2Ext.z2_form_k_pair _
  | exact CompletedWorkZ2Ext.z2_invalid_k_pair _)

end Hstar.Pomagma.CompletedWorkZ2Ext
