module

public import Hstar.Oracle.UniformClauses
public import Hstar.Oracle.ParametricRequest
import Hstar.Oracle.FlatRead
public import Hstar.Oracle.FlatReplay
import Hstar.Oracle.FlatExact

/-! # Reading the parametric comprehension clause in the program quotient
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "eqn" => Shallow.Basis.atom B
local notation "allQ" => Shallow.Basis.all B
local notation "F" => Flat.failure (Syntax a)
local notation "I" => Shallow.Basis.i B
variable {h : Unit → Program (tags a) → Prop}
open UnaryHorn (read)
open Raw (relation read_put read_dot read_atom read_neg read_imp read_deny read_bin)
open Seeded.Clauses (sub)
variable (ρ : ℕ → Program (tags a))
local notation "E" => Expr ℕ

theorem step :
    collectRule.Step h ρ ↔
      relation h (ρ 0) (ρ 0) → relation h (request a (ρ 0)) F := by
  simp only [collectRule,Raw.conclude,UnaryHorn.Clause.Step,Raw.seq,Raw.ok,ask,
    List.Forall,UnaryHorn.Premise.Holds,read_put,read_dot,read_atom,read_neg,read_imp,
    read_deny,read_bin]
  rfl

theorem closed_iff : Closed rules h ↔ Core a (relation h) := by
  constructor
  · intro p
    have c : Raw.Shared .identity .identity h := by
      intro l m
      rw [← same m]
      exact p _ (List.mem_map_of_mem (Raw.listed l))
    refine ⟨c.logic,?_,c.fixedPoint⟩
    intro q j
    have f : collectRule.Step h (Raw.assign [q]) :=
      p _ (List.mem_map_of_mem (Raw.listed .collect)) _
    rw [step,show Raw.assign [q] 0 = q from rfl] at f
    exact f j
  intro c k m σ
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
  by_cases e : l = .collect
  · subst l
    change collectRule.Step h σ
    rw [step]
    exact c.sets _
  rw [same e]
  exact (Raw.shared_iff _ _).mpr ⟨c.toRules,c.fixed⟩ l e σ

theorem least_iff (x y : U) :
    UnaryHorn.Least rules () (a := tags a) (conj x y) ↔
      ∀ r, Core a r → r x y := by
  constructor
  · intro i r t
    have c : Closed rules (Raw.unary r) := closed_iff.mpr (by rw [Raw.relation_unary]; exact t)
    have u : relation (Raw.unary r) x y := i _ c
    rwa [Raw.relation_unary] at u
  exact fun i h c => i _ (closed_iff.mp c)

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
