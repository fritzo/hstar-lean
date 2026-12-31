module

public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkSpelling

/-! # A signed Horn theory complete for convergence -/

@[expose] public section
namespace Hstar.KernelQuote

local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
open Observation (Code Succeeds Converges)
open Observation (Code Converges Behavior)

/-! ## A signed Horn basis for successful computations -/

section
open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)

namespace Head

def topRule := one fun x => ⟨[],.eq (TOP ▹ x) TOP⟩
def botRule := one fun x => ⟨[],.eq (BOT ▹ x) BOT⟩
def joinL := two fun x y => ⟨[],.le x (x.join y)⟩
def joinR := two fun x y => ⟨[],.le y (x.join y)⟩
def weaken := two fun x y => ⟨[.le x y,.nle x BOT],.nle y BOT⟩

def extra : Bundle := [topRule,botRule,joinL,joinR,weaken]
def rules := Spine.rules ++ extra

theorem sound : Certified extra := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_
    (certified_cons ?_ Reflection.Work.nil))))
  · intro σ _
    simp only [topRule,one,Claim.True,value_app,Reflection.Merge.value_top,top_apply]
  · intro σ _
    simp only [botRule,one,Claim.True,value_app,DataTerms.value_bot,bot_apply]
  · intro σ _
    simp only [joinL,two,Claim.True,join_value]
    exact le_sup_left
  · intro σ _
    simp only [joinR,two,Claim.True,join_value]
    exact le_sup_right
  intro σ h
  have j := List.forall_iff_forall_mem.mp h
  exact fun k => j _ (.tail _ (.head _)) (le_trans (j _ (.head _)) k)

theorem certified : Certified rules := Spine.certified.append sound

variable {s : Bundle} (i : rules ⊆ s)
include i

theorem basic : Spine.rules ⊆ s := fun _ h => i (List.mem_append_left _ h)
theorem ext : extra ⊆ s := fun _ h => i (List.mem_append_right _ h)

theorem top (x : Term) : Proves s (.eq (TOP ▹ x) TOP) :=
  .fire (ext i (.head _)) (fun _ => x) (fun _ h => nomatch h)

theorem bot (x : Term) : Proves s (.eq (BOT ▹ x) BOT) :=
  .fire (ext i (.tail _ (.head _))) (fun _ => x) (fun _ h => nomatch h)

theorem join_left (x y : Term) : Proves s (.le x (x.join y)) :=
  .fire (ext i (.tail _ (.tail _ (.head _)))) (Spine.args x y y) (fun _ h => nomatch h)

theorem join_right (x y : Term) : Proves s (.le y (x.join y)) :=
  .fire (ext i (.tail _ (.tail _ (.tail _ (.head _))))) (Spine.args x y y) (fun _ h => nomatch h)

theorem up {x y : Term} (e : Proves s (.le x y)) (k : Proves s (.nle x BOT)) :
    Proves s (.nle y BOT) := by
  apply Proves.fire (ext i (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (Spine.args x y y)
  intro p h
  change p ∈ [Claim.le x y,.nle x BOT] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact e
  rw [List.mem_singleton.mp h]
  exact k

end Head
end

/-! ## Translate a successful head computation into a signed deduction -/

section
open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)

open Development

namespace Head

def raw : Code → Term
  | .s => .s
  | .k => .k
  | .j => .j
  | .ident => .identity
  | .compose => .b
  | .copy => .w
  | .bot => .bottom
  | .top => .top
  | .app x y => raw x ▹ raw y

theorem raw_term (t : Term) : raw (Code.ofTerm t) = t := by
  induction t <;> simp [Code.ofTerm,raw, *]

def live (s : Bundle) (x : Term) (p : List Term) := Proves s (.nle (spine x p) BOT)

variable {s : Bundle} {x y : Term} {p : List Term} (i : rules ⊆ s)
include i

theorem mono (h : Proves s (.le x y)) (a : Term) : Proves s (.le (x ▹ a) (y ▹ a)) := by
  apply Proves.fire (basic i (.tail _ (.tail _ (.head _)))) (Spine.args x y a)
  intro b j
  rw [List.mem_singleton.mp j]
  exact h

theorem above (h : Proves s (.le x y)) (k : live s x p) : live s y p := by
  induction p generalizing x y with
  | nil => exact up i h k
  | cons a _ ih => exact ih (mono i h a) k

theorem before (h : Reduces x y) (k : live s y p) : live s x p :=
  .nle k (.symm (Spine.reduce (basic i) (spine_le h p))) (.refl _)

theorem success (p : List Term) : live s TOP p := by
  have e : Proves s (.eq (spine TOP p) TOP) := by
    induction p with
    | nil => exact .refl _
    | cons a p ih =>
      have lift {u v : Term} (h : Proves s (.eq u v)) :
          Proves s (.eq (spine u p) (spine v p)) := by
        clear ih
        induction p generalizing u v with
        | nil => exact h
        | cons _ _ j => exact j (.ap h (.refl _))
      exact .trans (lift (top i a)) ih
  have j : Proves s (.nle TOP BOT) :=
    .fire (basic i (.tail _ (.tail _ (.tail _ (.head _))))) (fun _ => TOP) (fun _ k => nomatch k)
  exact .nle j (.symm e) (.refl _)

theorem trace {t : Code} {args : List Code} (h : Succeeds t args) :
    live s (raw t) (args.map raw) := by
  induction h with
  | top => exact success i _
  | app _ ih => exact ih
  | @s f g x args _ ih =>
    change live s (Term.s ▹ raw f ▹ raw g ▹ raw x) (args.map raw)
    exact before i (.single (.s _ _ _)) ih
  | @k x y args _ ih =>
    change live s (Term.k ▹ raw x ▹ raw y) (args.map raw)
    exact before i (.single (.k _ _)) ih
  | @i x args _ ih =>
    change live s (Term.identity ▹ raw x) (args.map raw)
    exact before i (identity_apply _) ih
  | @b f g x args _ ih =>
    change live s (Term.b ▹ raw f ▹ raw g ▹ raw x) (args.map raw)
    exact before i (b_apply ..) ih
  | @w f x args _ ih =>
    change live s (Term.w ▹ raw f ▹ raw x) (args.map raw)
    exact before i (w_apply ..) ih
  | @j_left x y args _ ih =>
    change live s (Term.j ▹ raw x ▹ raw y) (args.map raw)
    exact above i (join_left i _ _) ih
  | @j_right x y args _ ih =>
    change live s (Term.j ▹ raw x ▹ raw y) (args.map raw)
    exact above i (join_right i _ _) ih

theorem finish (h : live s x p) : Proves s (.nle x BOT) := by
  induction p generalizing x with
  | nil => exact h
  | cons z _ ih =>
    have k := ih (x := x ▹ z) h
    exact Spine.lift (basic i) (z := z) (.nle k (.refl _) (.symm (bot i z)))

theorem complete (h : Converges (Code.ofTerm x)) : Proves s (.nle x BOT) := by
  obtain ⟨_,a⟩ := h
  have k := finish i (trace i a)
  rwa [raw_term] at k

end Head
end

/-! ## The non-bottom judgment is complete for finite programs -/

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)

namespace Head
variable {s : Bundle}

theorem nonzero (t : Term) :
    (Claim.nle t BOT).True ↔ (Algebra.denote t : Behavior) ≠ ⊥ := by
  rw [Claim.True,DataTerms.value_bot,value]
  constructor
  · intro h k
    exact h (by rw [k])
  intro h j
  exact h (embedding.injective (le_antisymm j (embed_bot_le _)))

theorem exact (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ (Algebra.denote t : Behavior) ≠ ⊥ := by
  refine ⟨fun h => (nonzero t).mp (h.sound j), fun h => complete i ?_⟩
  rwa [Behavior.converges_iff_ne_bot,← Behavior.denote_eq]

theorem computes (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ Converges (Code.ofTerm t) := by
  rw [exact i j,Behavior.converges_iff_ne_bot,← Behavior.denote_eq]

/-- Extending the theory soundly never enlarges this particular set of judgments. -/
theorem stable (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ Proves rules (.nle t BOT) :=
  (exact i j t).trans (exact (fun _ h => h) certified t).symm

end Head

end Hstar.KernelQuote
