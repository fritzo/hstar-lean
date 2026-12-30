module

public import Hstar.Oracle.MixedRules
import Hstar.Oracle.MixedModel

/-! # All unary rules remain available after arbitrary equality feedback
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open UnaryHorn
open Reflection.Finite (Alphabet Program code)
variable {a : Alphabet} {l : Library Unit} {r : List Rule}

def available (r : List Rule) (_ : Unit) (p : Program a) :=
  ∃ x, code a x = p ∧ Derives r (.holds x)

variable (u : lift l ⊆ r)
  (v : ∀ x y, code a x = code a y → Congruence l.equalities x y)
include u v

theorem available_iff (x : Term) :
    available r () (code a x) ↔ Derives r (.holds x) := by
  refine ⟨?_,fun i => ⟨x,rfl,i⟩⟩
  rintro ⟨y,e,i⟩
  exact i.convert ((of_equation (l := l) (v _ _ e)).weaken u)

theorem available_closed : Closed l.clauses (available (a := a) r) := by
  intro c m ρ hs
  obtain ⟨σ,rfl⟩ : ∃ σ, ρ = code a ∘ σ :=
    ⟨fun i => (ρ i).out, funext fun i => (Quotient.out_eq (ρ i)).symm⟩
  refine ⟨_,(read_at a σ c.output).symm,?_⟩
  have j : plain c ∈ lift l := List.mem_append_right _ (List.mem_map_of_mem m)
  apply Derives.fire (u j) σ
  intro p hp
  have d := List.forall_iff_forall_mem.mp hs p hp
  cases p with
  | fact k x =>
    cases k
    rw [Premise.Holds,read_at] at d
    exact (available_iff u v _).mp d
  | eq x y =>
    rw [Premise.Holds,read_at,read_at] at d
    exact (of_equation (l := l) (v _ _ d)).weaken u

end Mixed

end Hstar.Observation.Completion.Reflection
