module

public import Hstar.Oracle.GraphErasure
public import Hstar.Oracle.GraphDeduction
public import Hstar.Oracle.WorkAdmit
public import Hstar.Oracle.WorkAvailable
import Hstar.Oracle.WorkOrbit

/-! # One program assertion for a finite graph theory

The bare deduction theorem needs no model axiom. Existence is used
to discharge the guard, in particular to export contradictions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Sequent Flat Work
open Delta (code Plain Program)
open Formal (first push)
local notation "T" => trivialQ Plain
local notation "Q" => Cell Plain
local notation "D" => Hstar.Membership.Proof

def fact (t : List Sentence) := assume (seq Spell.top (existsModel t))
def theory (b : Bool) (t : List Sentence) := core b ++ [fact t]
def assertion (t : List Sentence) (p : Sentence) :=
  seq Spell.top (push (existsModel t) (every (Spell.imp (model first t) (state first p))))

variable {t : List Sentence} {p : Sentence} {b : Bool} {s : Bundle}

theorem context {r : Q → Q → Prop} (c : Logic r) (z : Term) (t : List Sentence) :
    Graph.Context r language (premises z t) (tr z) (fun i => tr (Fin.elim0 i)) t := by
  induction t with
  | nil =>
    exact ⟨⟨tr (seed z),c.refl _⟩,fun i => Fin.elim0 i,fun _ i => nomatch i⟩
  | cons p t ih =>
    have j := ih.under c (c.right (query z p) _)
    refine ⟨j.inhabited,j.valid,?_⟩
    intro q i
    rcases List.mem_cons.mp i with rfl | i
    · exact c.left _ _
    exact j.known q i

def result (t : List Sentence) (p : Sentence) : Q :=
  (existsArg (premises first t)).meet (arrow (premises first t) (query first p)).all

theorem erase_exists (t : List Sentence) :
    erase (existsArg (premises first t)) = code (existsModel t) := by
  rw [existsArg,erase_neg,erase_all,erase_neg,erase_model]
  rfl

theorem erase_top : erase T = code Spell.top := erase_eq ..

variable (d : core b ⊆ s)
include d

theorem guarded (i : D t p) (z : Term) :
    Proves s (seq (model z t) (state z p)) := by
  rw [entails d,← erase_model,← erase_state]
  exact Graph.deduction (reads d).logic i (context (reads d).logic z t)

theorem assertion_iff :
    Proves s (assertion t p) ↔ entail (Raw.relation (available s)) T (result t p) := by
  rw [assertion,entails d,entail,erase_top,result,erase_meet,erase_exists,
    erase_all,arrow,erase_neg,erase_meet,erase_neg,erase_state,erase_model]
  rfl

theorem exists_iff :
    Proves s (seq Spell.top (existsModel t)) ↔
      entail (Raw.relation (available s)) T (existsArg (premises first t)) := by
  rw [entails d,entail,erase_top,erase_exists]

theorem translate (m : fact t ∈ s) (i : D t p) : Proves s (assertion t p) := by
  have c := (reads d).logic
  apply (assertion_iff d).mpr
  apply c.pair ((exists_iff d).mp (.fire m (fun _ => .k) (fun _ h => nomatch h)))
  apply c.generalizeAll
  apply c.introArrow
  exact c.trans (c.right _ _) (Graph.deduction c i (context c first t))

theorem exportTo {x y : Term} (m : fact t ∈ s)
    (h : Proves s (seq (model first t) (Spell.atom (x.comp Formal.second) (y.comp Formal.second)))) :
    Proves s (.eq x y) := by
  have c := (reads d).logic
  have w := (exists_iff d).mp (.fire m (fun _ => .k) (fun _ e => nomatch e))
  have e : entail (Raw.relation (available s)) (premises first t)
      ((Cell.eq (tr x) (tr y)).pull (basis Plain).tl) := by
    erw [entail,erase_model,Cell.eq_pull,erase_eq (U := Program)]
    exact (entails d _ _).mp h
  have j := c.pull e (repack Plain)
  rw [Cell.pull_pull,show (basis Plain).dot (basis Plain).tl (repack Plain) =
    (basis Plain).tl from (basis Plain).snd _ _] at j
  have k := (covers_iff c.toCore _).mpr w _ j
  rw [← equality_exchange d,entails d]
  erw [entail,erase_top,erase_eq (U := Program)] at k
  exact k

theorem collapse (m : fact t ∈ s) (i : D t p) (j : D t (.neg p))
    (x y : Term) : Proves s (.eq x y) := by
  have c := (reads d).logic
  have a := context c first t
  have h := c.trans (c.pair (Graph.deduction c j a) (Graph.deduction c i a)) (c.clash _)
  apply exportTo d m
  have k := c.trans h (c.explode (Cell.eq (tr (x.comp Formal.second)) (tr (y.comp Formal.second))))
  erw [entail,erase_model,erase_eq (U := Program)] at k
  exact (entails d _ _).mpr k

end Hstar.Observation.Completion.Reflection.Direct
