module

public import Hstar.Oracle.LoopAction
public import Hstar.Oracle.MaskOrbit
import Hstar.Oracle.LoopInvariant
public import Hstar.Oracle.UpperPower
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LoopModel
import Hstar.Oracle.LoopRanks

/-! # Arbitrary program actions with all relative subsets give sound comprehension
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open LocalData (tags tags_valid Syntax Truth evaluate)
open Reflection.Finite Sequent DataTerms
open Shallow.Basis (concrete push_at hd_pair tl_pair bin_at)
variable {a : Alphabet} {op : Term} (h : a.OrbitValid)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "ev" => Finite.run (tags_valid h)
local notation "sat" => Finite.Sat (tags_valid h)
local notation "Z" => value a.z
local notation "N" => value a.s
local notation "M" => value a.k
local notation "X" => Generation.run (value a.z) (value a.s)

def extent (a : Alphabet) (op : Term) (p : Completion) (i : ℕ) :=
  app (app (value op) (Generation.run (value a.z) (value a.s) i)) p = p

def Represents (a : Alphabet) (op : Term) := ∀ P : ℕ → Prop, ∃ p, extent a op p = P

theorem order (m : Term) (v : Upper.Sufficient Z N (value m)) :
    Represents a (Term.comp Term.j m) := by
  intro P
  obtain ⟨p,u⟩ := v P
  refine ⟨p,funext fun i => propext ?_⟩
  rw [extent,value_comp,comp_apply,show value .j = embed (Algebra.denote Term.j) from rfl,
    j_apply,sup_eq_right]
  exact u i

include h in
theorem boxed : Represents a (Term.comp Term.j Feedback.boxTerm) := by
  apply order
  rw [Feedback.boxTerm,value_app]
  exact Upper.orbit_power h.toOrbitSplit

theorem direct : Represents MaskStream.alphabet .j := by
  intro P
  obtain ⟨p,u⟩ := Upper.direct_power P
  refine ⟨p,funext fun i => propext ?_⟩
  rw [extent,show value .j = embed (Algebra.denote Term.j) from rfl,j_apply,sup_eq_right]
  have z := u i
  dsimp only at z
  rw [show value .identity = embed (Algebra.denote Term.identity) from rfl,identity_apply] at z
  exact z

local notation "Q" => Cell (Program (tags a))
theorem comprehension (v : Represents a op) :
    Collects (stream a) a (atom op) (Finite.Implies (tags_valid h)) := by
  intro q p b e _
  obtain ⟨y,hy⟩ := v (fun i => sat q (pair (X i) e))
  have m := b (pair y e)
  rw [pull_at _ p,run_tl,tl_pair] at m
  apply m
  let d : Cell U := (stream a).guard a
  let ix := (B).dot (B).hd (B).tl
  let u := Cell.eq ((B).bin (code (tags a) op) (B).hd ix) ix
  have k : (matchSet (stream a) a (atom op) q : Q) =
      bound d (iffQuery u (q.pull ((B).lift (B).tl))) :=
    Image.set_eq (a := a) _ _ _
  erw [k]
  change sat ((bound d (iffQuery u (q.pull ((B).lift (B).tl)))).pull (repack U)) _
  rw [pull_at,repack,run_push,run_hd,run_tl,push_at,hd_pair,tl_pair,bound_at]
  intro x hx
  obtain ⟨i,rfl⟩ := (guard_at h _).mp hx
  simp only [iffQuery,meet_at,arrow_at,u,ix,eq_at,run_bin,run_code,bin_at,run_hd,run_tl,
    run_dot,comp_apply,tl_pair,hd_pair,pull_at,Shallow.Basis.lift,run_push,push_at,
    ← iff_iff_implies_and_implies]
  exact Iff.of_eq (congrFun hy i)

theorem correct (v : Represents a op) {p q : Cell U}
    (d : Derives (stream a) a (atom op) p q) : Finite.Implies (tags_valid h) p q :=
  sound h (count_member h) (comprehension h v) (invariant_valid h) d

end Loop

end Hstar.Observation.Completion.Reflection
