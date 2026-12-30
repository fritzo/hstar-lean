module

public import Hstar.Oracle.ParametricField
public import Hstar.Oracle.SwitchDirect
public import Hstar.Oracle.FlatForm
import Hstar.Oracle.LoopAgreement

/-! # Decoding a comprehension request at every completed environment
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
open Shallow.Basis (concrete hd_pair tl_pair)
open Generation (box box_at)
open DataTerms (value value_app)
local infixl:70 " ◁ " => app
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local notation "C" => value Term.c
local notation "A" => value Parametric.field
local notation "K" => value Term.k

def set (p w x : Completion) : Prop :=
  let q := value Choice.inspect ◁ (value Choice.use ◁ w)
  C ◁ p ◁ x = box ◁ x ∧ p ◁ (value Finite.unc ◁ q ◁ x) = p ◁ box

theorem reads (z : Completion) :
    let e := T ◁ (T ◁ z)
    Decodes (A ◁ z) (set (H ◁ e) (H ◁ (T ◁ e)) (H ◁ z)) := by
  let _ := Loop.algebra
  have i := Parametric.field_at z
  simp only [Loop.denote,Merge.value_first,Merge.value_second,
    show value .box = box from by rw [Term.box,value_app]; rfl] at i
  dsimp only
  change A ◁ z = _ at i
  rw [i]
  exact .meet (.atom _ _) (.atom _ _)

theorem form : Form A := fun z => ⟨_,reads z⟩

theorem holds (x y e : Completion) :
    Holds A (pair x (pair y e)) ↔ set (H ◁ e) (H ◁ (T ◁ e)) x := by
  rw [(reads (pair x (pair y e))).holds,hd_pair,tl_pair,tl_pair]

variable {p w x : Completion}

theorem use {y : Completion} (i : set p w y) (f : Completion) : p ◁ f ◁ y = f ◁ y := by
  have t := congrArg (fun z => app z f) i.1
  change embed (Algebra.denote Term.c) ◁ p ◁ y ◁ f = box ◁ y ◁ f at t
  rwa [tran_apply,box_at] at t

theorem direct (p w : Completion) : Diagonal.Direct (set p w) := by
  apply Diagonal.Switch.direct _ (Diagonal.linear_use w)
  intro x y i j f
  have t := congrArg (fun z => app z y) i.2
  rw [use j,use j,Finite.unc_at] at t
  have k := congrArg (fun z => app z f) t
  rw [Diagonal.observe,box_at,Merge.value_first,Merge.value_second,hd_pair,tl_pair] at k
  exact k

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
