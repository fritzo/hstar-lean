module

public import Hstar.Oracle.PolarClauses
import Hstar.Oracle.FlatRead
public import Hstar.Oracle.PolarPrinciple
public import Hstar.Oracle.FlatReplay
import Hstar.Oracle.CounitReplay

/-! # Reading orthogonality and separation in the finite program quotient
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
open LocalData (Syntax tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
open Raw (relation assign read_put read_dot read_atom read_neg read_imp read_deny read_bin)
variable {a : Alphabet} {h : Unit → Program (tags a) → Prop}
local notation "B" => basis (Syntax a)

set_option maxRecDepth 3000 in
theorem step (ρ : ℕ → Program (tags a)) :
    collectRule.Step h ρ ↔
      relation h (ρ 0) (ρ 0) →
      relation h ((B).all (formula a (ρ 0))) (failure (Syntax a)) := by
  simp only [collectRule,Raw.conclude,UnaryHorn.Clause.Step,Raw.seq,Raw.ok,request,
    List.Forall,UnaryHorn.Premise.Holds,read_put,read_dot,read_atom,read_neg,read_imp,
    read_deny,read_bin,formula,member,Hull.skip,Basis.lift]
  have k (t : Term) : UnaryHorn.read ρ (.const t) = LocalData.term a t := rfl
  have v : UnaryHorn.read ρ (.var 0) = ρ 0 := rfl
  have f : UnaryHorn.read ρ Raw.failure = failure (Syntax a) := rfl
  have c : UnaryHorn.read ρ (.app (.const .k) (.const .bottom)) = (B).ap (B).k (B).bot := rfl
  have u : LocalData.term a Formal.first = (B).hd := rfl
  have w : LocalData.term a Formal.second = (B).tl := rfl
  simp only [k,v,c,f,u,w,relation]
  exact Iff.rfl

theorem separation_step (ρ : ℕ → Program (tags a)) :
    separation.Step h ρ ↔ relation h (premise a) (conclusion a) := by
  simp only [separation,Raw.conclude,UnaryHorn.Clause.Step,List.Forall,
    read_put,read_dot,read_atom,read_neg,read_bin,
    premise,conclusion,relation,true_implies]
  rfl

theorem read (d : Closed rules h) (b : RankFold.Computes (tags a)) :
    Core a (relation h) := by
  have t : Rejection.Common a h := by
    intro l i j
    rw [← same j]
    exact d _ (.tail _ (List.mem_map_of_mem (Rejection.listed i)))
  refine ⟨Rejection.steps (Rejection.logic t b),?_,(separation_step (assign [])).mp (d _ (.head _) _),Rejection.induct t⟩
  intro q j
  have f : collectRule.Step h (assign [q]) :=
    d _ (.tail _ (List.mem_map_of_mem (Rejection.listed (l := .collect) (by decide)))) _
  rw [step,show assign [q] 0 = q from rfl] at f
  exact f j

end Double

end Flat

end Hstar.Observation.Completion.Reflection
