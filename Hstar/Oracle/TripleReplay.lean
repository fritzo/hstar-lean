module

public import Hstar.Oracle.TripleClauses
public import Hstar.Oracle.PairInduction
import Hstar.Oracle.UniformRead
public import Hstar.Oracle.BoundUniversal

/-! # Substitution on the entire sequent and induction on its two projections
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Pairs
open Raw (relation assign Label labels)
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

theorem fire (l : Label) (ρ : ℕ → Program (tags a)) : (rule l).Step h ρ :=
  d _ (List.mem_map_of_mem (Raw.listed l)) ρ

theorem seeds : Closed Universal.Bound.seeds h := by
  intro x m ρ
  simp only [Universal.Bound.seeds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact fire d .identity ρ
  · exact fire d .meet ρ
  intro i
  have t : h () (comp (conj (ρ 0) (ρ 1)) (fork (ρ 2) (ρ 3))) :=
    fire d .pull (assign [conj (ρ 0) (ρ 1),ρ 2,ρ 3]) i
  erw [(B).push_dot (ρ 0) (ρ 1)] at t
  exact t

theorem logic (b : Computes (tags a)) : Rules r := by
  apply Raw.Logical.logic (o := .identity) (op := .identity)
  intro l ec ef ρ
  by_cases e : l = .pull
  · subst l
    exact fun j => Universal.Bound.pullback b (seeds d) (p := ρ 0) (q := ρ 1) j (ρ 2)
  rw [← Uniform.same ec,← same e ef]
  exact fire d l ρ

theorem read (b : Computes (tags a)) : Core a r := by
  refine ⟨(logic d b).toSteps,?_,?_⟩
  · intro q j
    have f : Uniform.collectRule.Step h (assign [q]) := fire d .collect _
    rw [Uniform.step,show assign [q] 0 = q from rfl] at f
    exact f j
  intro p f
  exact fire d .fixed (assign [p,f])

end Pairs

end Flat

end Hstar.Observation.Completion.Reflection
