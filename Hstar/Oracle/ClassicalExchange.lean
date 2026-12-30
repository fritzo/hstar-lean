module

public import Hstar.Oracle.DiagonalCode
public import Hstar.Oracle.LoopDirectBounds
public import Hstar.Oracle.ShortBasis
public import Hstar.Oracle.ShortQuotient
import Hstar.Oracle.OrbitMergeDerive
import Hstar.Oracle.ShortExchange

/-! # Transporting equivalent unary presentations across arbitrary additional clauses
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open UnaryHorn
open Reflection.Finite (code)
open Delta (alphabet Program)
open Loop.Ground (conversion scott_decoder equations)
local notation "A" => LocalData.tags alphabet
abbrev Presentation := List (Clause Unit)

def library (xs : Presentation) : Library Unit := ⟨equations [],xs⟩
def noEquations (xs : Presentation) := ∀ c ∈ xs, c.equations = 0
def present (xs : Presentation) (r : List Rule) :=
  given Audit.Short.law ++ (base ++ (xs.map plain ++ r))

theorem write_as (xs : Presentation) (r : List Rule) (p : Fact) :
    Derives (present xs r) p ↔ Derives (lift (library xs) ++ r) p := by
  have k : base ⊆ base ++ (xs.map plain ++ r) := fun _ i => List.mem_append_left _ i
  apply (swap k p).trans
  apply permute
  intro c
  change _ ↔ c ∈ ((base ++ given Audit.Basis.law) ++ xs.map plain) ++ r
  simp only [List.mem_append]
  tauto

theorem carry {xs ys : Presentation} (i : noEquations xs)
    (m : ∀ h : Unit → Delta.Program → Prop, Closed ys h → Closed xs h)
    (r : List Rule) (p : Fact) :
    Derives (lift (library xs) ++ r) p → Derives (lift (library ys) ++ r) p := by
  let s := lift (library ys) ++ r
  have u : lift (library ys) ⊆ s := fun _ j => List.mem_append_left _ j
  have v : ∀ f g, Reflection.Finite.code A f = Reflection.Finite.code A g → Congruence (library ys).equalities f g :=
    fun _ _ => (conversion scott_decoder ..).mp
  have a := m _ (available_closed u v)
  apply replay
  intro c j
  rcases List.mem_append.mp j with j | j
  · rcases List.mem_append.mp j with j | j
    · exact admit_member (u (List.mem_append_left _ j))
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp j
    intro σ d
    apply (available_iff u v _).mp
    have z := a _ t (Reflection.Finite.code A ∘ σ)
    unfold Clause.Step at z
    rw [read_at] at z
    apply z
    apply List.forall_iff_forall_mem.mpr
    rintro (⟨k,x⟩|⟨x,y⟩) h
    · cases k
      rw [Premise.Holds,read_at]
      exact (available_iff u v _).mpr (d _ h)
    have e := i b t
    unfold Clause.equations at e
    exact (List.countP_eq_zero.mp e _ h rfl).elim
  exact admit_member (List.mem_append_right _ j)

theorem replace_core {xs ys : Presentation} (i : noEquations xs) (j : noEquations ys)
    (m : ∀ h : Unit → Delta.Program → Prop, Closed xs h ↔ Closed ys h)
    (r : List Rule) (p : Fact) :
    Derives (present xs r) p ↔ Derives (present ys r) p := by
  rw [write_as,write_as]
  exact ⟨carry i (fun h => (m h).mpr) r p,carry j (fun h => (m h).mp) r p⟩
end Mixed

end Hstar.Observation.Completion.Reflection
