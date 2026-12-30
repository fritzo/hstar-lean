module

public import Hstar.Oracle.SwitchPrinciple
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FlatValidity
public import Hstar.Oracle.SwitchTest
import Hstar.Oracle.FlatSound
import Hstar.Oracle.SwitchDirect

/-! # Native membership from any certified switch
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Native
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "V" => Bare (Syntax a)
local notation "T" => term a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "Q" => Cell (Bare (Syntax a))
local notation "Y" => T Term.leastFixedPoint
open LocalData (evaluate evaluateDot evaluateBin tags_valid)
open Shallow.Basis (concrete hd_pair tl_pair bin_at)
variable (h : a.OrbitValid)
local notation "ev" => evaluate h
open Generation (box box_at)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "J" => embed (Algebra.denote Term.j)
variable {d p : Syntax a}


open DataTerms (value)
local infixl:70 " ◁ " => app

theorem at_pair (i : Cert a (valid h) d p) :
    Diagonal.Switch (Holds (ev d)) (value Choice.use ◁ ev p) := by
  intro x y hx hy f
  have u : Holds (ev ((B).push (comp d tl) (comp d hd))) (pair y x) := by
    rw [evaluate_push,holds_push,evaluateDot,evaluateDot,eval_hd,eval_tl]
    exact ⟨(holds_dot _ _ _).mpr (by rwa [tl_pair]),(holds_dot _ _ _).mpr (by rwa [hd_pair])⟩
  have j := i.apply u
  rw [evaluate_atom,holds_atom,eval_ap,eval_ap,evaluateDot,eval_hd,
    show ev (B).ci = box from Finite.run_ci (tags_valid h),comp_apply,hd_pair] at j
  have k := congrArg (fun z => app z f) j
  change value Choice.inspect ◁ (value Choice.use ◁ ev p) ◁ (pair y x) ◁ f =
    box ◁ y ◁ f at k
  rw [Diagonal.observe,box_at,show value Formal.first = concrete.hd from eval_hd h,
    show value Formal.second = concrete.tl from eval_tl h,hd_pair,tl_pair] at k
  exact k

theorem member_iff (x y e : Completion) :
    Holds (ev (member a .j)) (pair x (pair y e)) ↔ x ≤ y := by
  simp only [member,evaluate_atom,holds_atom,evaluateBin,bin_at,eval_hd,eval_tl,
    evaluateDot,comp_apply,hd_pair,tl_pair]
  change app (app J x) y = y ↔ _
  rw [j_apply,sup_eq_right]

theorem collect (i : Cert a (valid h) d p) :
    Collect (valid h) d (member a .j) := by
  intro q j
  rw [valid,evaluate_all,eval_agrees,eval_failure]
  have m : Form (ev (member a .j)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  have v := i.1
  rw [evaluate_push,form_push_iff,evaluateDot,evaluateDot,eval_tl,eval_hd] at v
  apply (Semantic.collect_iff (form_tl_iff.mp v.1) m j.1).mpr
  intro e
  obtain ⟨y,hy⟩ := (at_pair h i).direct (Diagonal.linear_use _)
    (fun x => Holds (ev q) (pair x e))
  refine ⟨y,?_⟩
  intro x hx
  rw [member_iff]
  exact hy x hx

theorem model : Core a (valid h) :=
  ⟨sound_rules h,fun _ _ i => collect h i,sound_fixed h⟩

end Native

end Flat

end Hstar.Observation.Completion.Reflection
