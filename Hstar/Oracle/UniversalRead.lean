module

public import Hstar.Oracle.UniversalClauses
public import Hstar.Oracle.UniversalPack
import Hstar.Oracle.FlatRead
public import Hstar.Oracle.FlatReplay
import Hstar.Oracle.FlatExact

/-! # Equivalence of the one unary clause with collection on every certified carrier
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal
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

private theorem read_sub (x y : E) :
    read ρ (sub x y) = (B).sub (read ρ x) (read ρ y) := rfl

theorem step :
    collect.Step h ρ ↔
      Packed a (relation h) (ρ 0) (ρ 1) ∧ relation h (ρ 2) (ρ 2) →
      relation h (allQ (agrees (ρ 0) (member a boxed) (ρ 2))) F := by
  simp only [collect,Raw.conclude,UnaryHorn.Clause.Step,certificate,Raw.seq,Raw.ok,agreement,
    List.Forall,UnaryHorn.Premise.Holds,read_put,read_dot,read_atom,read_neg,read_imp,
    read_deny,read_bin,read_sub]
  rfl

theorem closed_iff : Closed rules h ↔ Core a (relation h) := by
  constructor
  · intro p
    have c : Raw.Shared .identity .identity h := by
      intro l m
      rw [← same m]
      exact p _ (List.mem_map_of_mem (Raw.listed l))
    refine ⟨c.logic,?_,c.fixedPoint⟩
    intro d t i q j
    have f : collect.Step h (Raw.assign [d,t,q]) :=
      p _ (List.mem_map_of_mem (Raw.listed .collect)) _
    rw [step,show Raw.assign [d,t,q] 0 = d from rfl,show Raw.assign [d,t,q] 1 = t from rfl,
      show Raw.assign [d,t,q] 2 = q from rfl] at f
    exact f ⟨i,j⟩
  intro c k m σ
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
  by_cases e : l = .collect
  · subst l
    change collect.Step h σ
    rw [step]
    exact fun i => c.sets _ _ i.1 _ i.2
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

end Universal

end Flat

end Hstar.Observation.Completion.Reflection
