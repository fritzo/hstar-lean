module

public import Hstar.KernelQuote.HeadRules

/-! # Translate a successful head computation into a signed deduction -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top

open Observation (Code Succeeds Converges)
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

end Hstar.KernelQuote
