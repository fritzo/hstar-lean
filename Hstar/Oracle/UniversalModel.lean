module

public import Hstar.Oracle.DiagonalPrinciple
public import Hstar.Oracle.DiagonalTest
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FlatRelated
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.FlatSound

/-! # Soundness of comprehension on arbitrary certified programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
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
open Generation (box)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "J" => embed (Algebra.denote Term.j)
variable {d p : Syntax a}

private theorem sub_at (x y t : Completion) :
    app (concrete.sub x y) t = app (app x t) (app y t) := subs_apply _ _ _

theorem checks_at (i : Checks a (valid h) d p) :
    Diagonal.Certified (Holds (ev d)) (ev p) := by
  unfold Checks at i
  dsimp only at i
  obtain ⟨j,l,m⟩ := i
  constructor
  · intro x hx
    have t := j.apply hx
    rw [evaluate_atom,holds_atom,eval_sub,sub_at,eval_ap,
      show ev (B).k = K from rfl,show ev (B).i = I from rfl,k_apply,identity_apply] at t
    exact t
  intro x y hx hy
  have u : Holds (ev ((B).push (comp d tl) (comp d hd))) (pair y x) := by
    rw [evaluate_push,holds_push,evaluateDot,evaluateDot,eval_hd,eval_tl]
    exact ⟨(holds_dot _ _ _).mpr (by rwa [tl_pair]),(holds_dot _ _ _).mpr (by rwa [hd_pair])⟩
  have z := l.apply u
  have t := m.apply u
  constructor
  · simp only [evaluate_atom,holds_atom,eval_sub,sub_at,eval_ap,evaluateBin,bin_at,
      eval_hd,eval_tl,hd_pair,tl_pair,show ev (B).k = K from rfl,k_apply,
      show ev (B).bot = BOT from DataTerms.value_bot] at z
    exact z
  simp only [evaluate_atom,holds_atom,evaluateBin,bin_at,evaluateDot,eval_hd,eval_tl,
    comp_apply,hd_pair,tl_pair] at t
  rw [show ev (B).ci = box from Finite.run_ci (tags_valid h)] at t
  exact t

theorem contains_at (x y e : Completion) :
    Holds (ev (member a boxed)) (pair x (pair y e)) ↔ Upper.Contains y x := by
  simp only [member,evaluate_atom,holds_atom,evaluateBin,bin_at,eval_hd,eval_tl,
    evaluateDot,comp_apply,hd_pair,tl_pair]
  change app (app (DataTerms.value (Term.comp .j .box)) x) y = y ↔ _
  rw [DataTerms.value_comp,comp_apply,show DataTerms.value .j = J from rfl,j_apply,
    sup_eq_right,Term.box,DataTerms.value_app]
  rfl

theorem general_sets : CollectOn a (valid h) := by
  intro d t c q i
  rw [valid,evaluate_all,eval_agrees,eval_failure]
  have m : Form (ev (member a boxed)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  apply (Semantic.collect_iff c.1.1 m i.1).mpr
  intro e
  obtain ⟨y,hy⟩ := (checks_at h c).full (fun x => Holds (ev q) (pair x e))
  refine ⟨y,?_⟩
  intro x hx
  rw [contains_at]
  exact hy x hx

theorem general : General a (valid h) :=
  ⟨sound_rules h,general_sets h,sound_fixed h⟩

end Flat

end Hstar.Observation.Completion.Reflection
