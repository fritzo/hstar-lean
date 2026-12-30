module

public import Hstar.Oracle.BoardRead
public import Hstar.Oracle.SequentExistence
import Hstar.Oracle.BoardCompile

/-! # A fixed-head presentation of full comprehension

Replace witness discharge by a refutation of the universal rejection
of witnesses. This removes the continuation variable from the rule.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

variable {test : Entry a → Entry a → Prop} {facts : Program a → Program a → Prop}

def derives (test : Entry a → Entry a → Prop) (facts : U → U → Prop) (p q : Q) :=
  WithAgreement test facts (send p).key (send q).key

theorem logic : Logic (derives test facts) where
  refl p := .refl _ (good p)
  trans m n := .trans m n
  pull {p q} d t := .pull (good p) (good q) d t
  left p q := .left (good p) (good q) (conj p q)
  right p q := .right (good p) (good q) (conj p q)
  pair {p q t} i j := .pair (good p) (good q) (good t) (conj q t) i j
  fresh p n x := by
    have b := conj (p.pull (B).tl) (challenge n x)
    exact ⟨fun h => .elim (good p) (level a n) b h,
      fun h => .intro (good p) (level a n) b h⟩
  equation x := .equation x
  identity p x := .identity (good p) x
  replace p := .replace (good p) (conj _ (p.pull (keep (Sequent.snd U))))

def denial (v : Entry a) : Entry a :=
  ⟨mark v.index,ap (code a unc) v.body⟩

theorem denial_eq (q : Q) : denial (send q) = send (reject q) := rfl

def disabled (_ _ : Entry a) : Prop := False

inductive Existence : U → U → Prop where
  | initial {x y} : Initial x y → Existence x y
  | collect {q v : Entry a} : q.Good → Agree (send (guardCell a)) q v →
      Existence (denial v).key (send (absurdQ U)).key

abbrev FixedHead : U → U → Prop := WithAgreement disabled Existence

theorem fixed_compile {p q : Q} (d : Proves a p q) :
    FixedHead (send p).key (send q).key := by
  refine compileUsing (fun h => .given (.initial h)) ?_ d
  intro u v i
  have c : Logic (derives (disabled (a := a)) Existence) := logic
  have e : derives disabled Existence (reject (agreement (guardCell a) u)) (absurdQ U) :=
    by
      unfold derives
      rw [← denial_eq]
      exact .given (Existence.collect (good u) (agreementRule (guardCell a) u))
  exact c.use_existence _ e v i

theorem fixed_read (h : a.Valid) {x y : U} (d : FixedHead x y) :
    View (Proves a) x y := by
  refine WithAgreement.read h (Sequent.rules _ _) ?_ (fun _ _ {_} b => False.elim b) d
  intro x y b
  cases b with
  | initial i =>
    cases i
    exact view (r := Proves a) .total
  | collect g c =>
    obtain ⟨q,rfl⟩ := Entry.read g
    obtain rfl := (agree_iff h _ _ _).mp c
    rw [denial_eq]
    have l : Logic (Proves a) := (Sequent.rules _ _).toLogic
    exact view (r := Proves a) ((l.existence_iff _).mp ((Sequent.rules _ _).collect q))

theorem fixed_iff (h : a.Valid) (x y : U) : FixedHead x y ↔ Infer x y := by
  constructor
  · intro d
    obtain ⟨p,q,rfl,rfl,b⟩ := fixed_read h d
    exact compile b
  intro d
  obtain ⟨p,q,rfl,rfl,b⟩ := Infer.read h d
  exact fixed_compile b

end Hstar.Observation.Completion.Reflection.Board
