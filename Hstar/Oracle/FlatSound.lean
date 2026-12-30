module

public import Hstar.Oracle.FlatCompile
public import Hstar.Oracle.FlatValidity
public import Hstar.Oracle.FlatWitness
public import Hstar.Oracle.LoopCollect
import Hstar.Oracle.LoopInvariant
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FlatRelated

/-! # Full comprehension for every well-formed query, including those outside the compiler image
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
open DataTerms (value)
local notation "X" => Generation.run (value a.z) (value a.s)
variable {op : Term}

theorem eval_implies (x y : U) :
    ev (implies x y) = Semantic.imp (ev x) (ev y) := by
  rw [implies,evaluate_negative,evaluate_push,evaluate_negative]
  rfl

theorem eval_agrees (d m q : U) :
    ev (agrees d m q) = Semantic.matchesOn (ev d) (ev m) (ev q) := by
  simp only [agrees,evaluate_all,evaluate_negative,eval_implies,evaluate_push,Basis.lift,
    evaluateDot,eval_hd,eval_tl]
  rfl

theorem data_at (x : Completion) : Holds (ev (data a)) x ↔ ∃ i, X i = x := by
  rw [data,evaluate_atom,holds_atom]
  exact (LocalData.eqTruth h _ _ x).symm.trans (Loop.guard_at h x)

theorem member_at (y e : Completion) (i : ℕ) :
    Holds (ev (member a op)) (pair (X i) (pair y e)) ↔ Loop.extent a op y i := by
  simp only [member,evaluate_atom,holds_atom,evaluateBin,bin_at,eval_hd,eval_tl,
    evaluateDot,comp_apply,hd_pair,tl_pair]
  rfl

theorem sound_collect (v : Loop.Represents a op) :
    Collect (valid h) (data a) (member a op) := by
  intro q i
  rw [valid,evaluate_all,eval_agrees,eval_failure]
  have d : Form (ev (data a)) := by rw [data,evaluate_atom]; exact Form.atom _ _
  have m : Form (ev (member a op)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  apply (Semantic.collect_iff d m i.1).mpr
  intro e
  obtain ⟨y,hy⟩ := v (fun j => Holds (ev q) (pair (X j) e))
  refine ⟨y,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := (data_at h x).mp hx
  rw [member_at h]
  exact Iff.of_eq (congrFun hy j)

theorem sound (v : Loop.Represents a op) : Theory a op (valid h) :=
  ⟨sound_rules h,sound_collect h v,sound_fixed h⟩

end Flat

end Hstar.Observation.Completion.Reflection
