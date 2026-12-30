module

public import Hstar.Oracle.FreeGuardPrinciple
import Hstar.Oracle.FlatSound
import Hstar.Oracle.FlatRelated
public import Hstar.Oracle.SwitchDirect
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.SwitchModel

/-! # Every program pair presents a carrier with an unboxed power set
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Domain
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


variable (u w : Syntax a)
local notation "L" => ev (guard a u w)
local notation "R" => ev u
local notation "M" => value Choice.use ◁ ev w
local notation "E" => value Choice.inspect ◁ M
local notation "C" => embed (Algebra.denote Term.c)

theorem guard_iff (x : Completion) :
    Holds L x ↔ C ◁ R ◁ x = box ◁ x ∧ R ◁ (value Finite.unc ◁ E ◁ x) = R ◁ box := by
  simp only [guard,check,evaluate_push,holds_push,evaluate_atom,holds_atom,eval_ap,evaluateDot,
    show ev (B).ci = box from Finite.run_ci (tags_valid h),comp_apply,
    show ev (B).k = K from rfl,k_apply]
  rfl

theorem preserves {x : Completion} (i : Holds L x) (f : Completion) : R ◁ f ◁ x = f ◁ x := by
  have t := congrArg (fun p => app p f) ((guard_iff h u w x).mp i).1
  rwa [tran_apply,box_at] at t

theorem switch : Diagonal.Switch (Holds L) M := by
  intro x y i j f
  have t := congrArg (fun p => app p y) ((guard_iff h u w x).mp i).2
  rw [preserves h u w j,preserves h u w j,Finite.unc_at] at t
  have k := congrArg (fun z => app z f) t
  rw [Diagonal.observe,box_at,show value Formal.first = concrete.hd from eval_hd h,
    show value Formal.second = concrete.tl from eval_tl h,hd_pair,tl_pair] at k
  exact k

theorem direct : Diagonal.Direct (Holds L) :=
  (switch h u w).direct (Diagonal.linear_use _)

theorem collect : Collect (valid h) (guard a u w) (member a .j) := by
  intro q j
  rw [valid,evaluate_all,eval_agrees,eval_failure]
  have m : Form (ev (member a .j)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  apply (Semantic.collect_iff (formed (sound_rules h).toSteps u w).1 m j.1).mpr
  intro e
  obtain ⟨y,hy⟩ := direct h u w (fun x => Holds (ev q) (pair x e))
  refine ⟨y,?_⟩
  intro x hx
  rw [Native.member_iff]
  exact hy x hx

theorem model : Core a (valid h) :=
  ⟨sound_rules h,collect h,sound_fixed h⟩

end Domain

end Flat

end Hstar.Observation.Completion.Reflection
