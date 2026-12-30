module

import Hstar.Oracle.WorkRelative
public import Hstar.Oracle.WorkClassTheory

/-! # Using translated assertions without a source derivation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph.Founded
open Hstar.Membership Hstar.Membership.Classes
open Power (Ren upRen)
open Power.Base (sets)
open Power.Source (Subst)
local notation "F" => Power.Source.Formula
local notation "P" => Power.Source.Proof
variable {t : List Sentence} {p q : Sentence} {s : Bundle} {b : Bool}

/-- An imported universal implication can be used on the particular graph at hand. -/
def specialize {l : List (F [sets])} (h : P l ((consequence t p).shift sets))
    (g : P l (guard t)) : P l p.render := by
  let r : Ren [sets] [sets, sets] := upRen sets (fun i => .there i)
  change P l (.all sets ((Power.Source.Formula.imp (guard t) p.render).rename r)) at h
  have d := Power.Source.Proof.allE (.var .here) h
  have v : ∀ {u} (i : Power.Var [sets] u), Subst.first (.var .here) (r i) = .var i := by
    intro u i
    cases i with
    | here => rfl
    | there j => exact nomatch j
  rw [Power.Source.Formula.fill,cancel _ _ _ v] at d
  exact .impE d g

def applyAssertion : P [assertion t (.imp p q), assertion t p] (assertion t q) := by
  refine .andI (.andL .hyp) (.allI (.impI ?_))
  have u := specialize (t := t) (p := .imp p q) (.andR (.weak .hyp)) (l := [
    guard t,(assertion t (.imp p q)).shift sets,(assertion t p).shift sets]) .hyp
  exact .impE u (specialize (t := t) (p := p) (.andR (.weak (.weak .hyp))) .hyp)

def refuteAssertion (a : F []) : P [assertion t (.neg p),assertion t p] a := by
  refine Power.Source.Proof.exE (s := sets) (b := .and (guard t) induction) (.andL .hyp) ?_
  exact .negE
    (specialize (t := t) (p := p) (.andR (.weak (.weak .hyp))) (.andL .hyp))
    (specialize (t := t) (p := .neg p) (.andR (.weak .hyp)) (.andL .hyp))

theorem twice (c : core b ⊆ s) {a u v : F []}
    (i : Proves s (target u)) (j : Proves s (target v)) (d : P [u, v] a) :
    Proves s (target a) := by
  apply Relative.transfer c d
  intro x k
  rcases List.mem_cons.mp k with rfl|w
  · exact i
  obtain rfl := List.mem_singleton.mp w
  exact j

theorem modus (c : core b ⊆ s) (i : Proves s (target (assertion t (.imp p q))))
    (j : Proves s (target (assertion t p))) : Proves s (target (assertion t q)) :=
  twice c i j applyAssertion

theorem clash (c : core b ⊆ s) (i : Proves s (target (assertion t p)))
    (j : Proves s (target (assertion t (.neg p)))) (x y : Term) : Proves s (.eq x y) :=
  Relative.collapse c (twice c j i (refuteAssertion (.eq .zero .zero)))
    (twice c j i (refuteAssertion _)) x y

end Hstar.Observation.Completion.Reflection.Work.Graph.Founded
