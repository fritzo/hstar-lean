module

public import Hstar.Oracle.CounitClauses
public import Hstar.Oracle.BoundUniversal
public import Hstar.Oracle.RejectionAdjunction
public import Hstar.Oracle.PairInduction
import Hstar.Oracle.UniformRead

/-! # The thirteen clauses support substitution, induction and comprehension
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Rejection
open Raw (relation assign Label)
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Clause Closed)
open RankFold (Computes)
open PointBasis (fork)
variable {a : Alphabet} {h : Unit → Program (tags a) → Prop}
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "r" => relation h

variable (d : Closed rules h)
include d

theorem fire (l : Label) (e : l ≠ .form) (xs : List U) :
    (rule l).Step h (assign xs) :=
  d _ (List.mem_map_of_mem (listed e)) _

theorem seeds : Closed Universal.Bound.seeds h := by
  intro x m ρ
  simp only [Universal.Bound.seeds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact d _ (List.mem_map_of_mem (listed (l := .identity) (by decide))) ρ
  · exact d _ (List.mem_map_of_mem (listed (l := .meet) (by decide))) ρ
  intro i
  have t : h () (comp (conj (ρ 0) (ρ 1)) (fork (ρ 2) (ρ 3))) :=
    fire d .pull (by decide) [conj (ρ 0) (ρ 1),ρ 2,ρ 3] i
  erw [(B).push_dot (ρ 0) (ρ 1)] at t
  exact t


variable (b : Computes (tags a))
include b

theorem pullback {p q : U} (i : r p q) (x : U) : r (comp p x) (comp q x) :=
  Universal.Bound.pullback b (seeds d) i x

theorem logic : Core r where
  test x y := by
    let a0 := (B).atom (B).hd (B).tl
    have u : r a0 a0 := fire d .test (by decide) [] trivial
    have t := pullback d b u (conj x y)
    unfold a0 at t
    rwa [(B).atom_dot,(B).hd_push,(B).tl_push] at t
  trans {p q t} i j := fire d .trans (by decide) [p,q,t] ⟨i,j⟩
  pull := pullback d b
  left {p q} i j := fire d .left (by decide) [p,q] ⟨i,j⟩
  right {p q} i j := fire d .right (by decide) [p,q] ⟨i,j⟩
  meet {p q t} i j := fire d .meet (by decide) [p,q,t] ⟨i,j⟩
  intro {p q} i := fire d .intro (by decide) [p,q] i
  counit {q} i := fire d .elim (by decide) [q] i
  stable {q} i := fire d .stable (by decide) [q] i
  identity := fire d .identity (by decide) [] trivial
  replace {p} i := fire d .replace (by decide) [p] i

theorem read : Pairs.Core a r := by
  refine ⟨steps (logic d b),?_,?_⟩
  · intro q j
    have f : Uniform.collectRule.Step h (assign [q]) := fire d .collect (by decide) [q]
    rw [Uniform.step,show assign [q] 0 = q from rfl] at f
    exact f j
  intro p f
  exact fire d .fixed (by decide) [p,f]

end Rejection

end Flat

end Hstar.Observation.Completion.Reflection
