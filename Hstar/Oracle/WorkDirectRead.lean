module

public import Hstar.Oracle.WorkDirect
public import Hstar.Oracle.WorkAdmit
public import Hstar.Oracle.WorkAvailable

/-! # Reading ordinary proof rules after removing formation pairs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Direct
open Flat UnaryHorn Shallow Sequent
open Delta (Program code alphabet)
open Formal (push first second)
open Spell (atom)
open Raw (assign relation)
open Seeded.Clauses (put)
local infixr:60 " ◆ " => Term.comp
local notation "v" => Expr.var (α := ℕ)
local notation "B" => Sequent.basis Program
variable {b : Bool} {s : Bundle}
variable {a : Plan} (i : theory b a ⊆ s)
local notation "T" => available s
include i

theorem back : Alias.background ⊆ s :=
  fun _ m => i (List.mem_append_left _ (List.mem_append_left _ m))

theorem superset : support ⊆ s :=
  fun _ m => i (List.mem_append_left _ (List.mem_append_right _ m))

theorem self (x : Term) : Proves s (formed x) ↔ Proves s (ok x) := by
  have d : unary formed ok ⊆ s := fun _ m => superset i (List.mem_append_right _ m)
  constructor
  · intro h
    apply Proves.fire (d (.head _)) (fun _ => x)
    exact fun p m => (List.mem_singleton.mp m).symm ▸ h
  intro h
  apply Proves.fire (d (.tail _ (.head _))) (fun _ => x)
  exact fun p m => (List.mem_singleton.mp m).symm ▸ h

theorem start (x y : Term) : Proves s (ok (atom x y)) := by
  apply (self i _).mp
  exact Proves.fire (superset i (List.mem_append_left _ (.tail _ (.head _))))
    (fun n => if n = 0 then x else y) (fun _ h => by cases h)

theorem act (z x : Term) (u : Proves s (proves z)) : Proves s (proves (z ◆ x)) := by
  apply Proves.fire (superset i (List.mem_append_left _ (.head _)))
    (fun n => if n = 0 then z else x)
  exact fun p m => (List.mem_singleton.mp m).symm ▸ u

theorem inputs (w : Alias.Policy) (σ : ℕ → Term) (p : Mixed.Pattern) :
    Proves s (premise w σ p) ↔ Proves s (inject (Mixed.instanceAt σ p)) := by
  unfold premise
  split
  · next h => subst p; exact self i _
  split
  · next h => subst p; exact self i _
  exact Alias.exchange (back i) ..

theorem fire {c : Clause Unit} (m : c ∈ list b) (σ : ℕ → Term) :
    Fires s (raw (Mixed.plain c) σ) := by
  intro h
  have u : row (a c) c ∈ s := i (List.mem_append_right _ (List.mem_map_of_mem m))
  apply (Alias.exchange (back i) (a c) σ (.fact () c.output)).mp
  apply Proves.fire u σ
  intro q e
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp e
  exact (inputs i _ σ p).mpr (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem j))

theorem key (x : Term) : T () (code x) ↔ Proves s (proves x) := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  exact .yes h (Alias.basic (back i) e)

theorem closed : Closed (list b) T := by
  intro c m ρ hs
  obtain ⟨σ,rfl⟩ : ∃ σ, ρ = Reflection.Finite.code (LocalData.tags alphabet) ∘ σ :=
    ⟨fun n => (ρ n).out,funext fun n => (Quotient.out_eq (ρ n)).symm⟩
  refine ⟨_,(Mixed.read_at _ σ c.output).symm,?_⟩
  apply fire i m σ
  apply List.forall_iff_forall_mem.mpr
  intro p hp
  obtain ⟨q,t,rfl⟩ := List.mem_map.mp hp
  have j := List.forall_iff_forall_mem.mp hs q t
  cases q with
  | fact k x =>
    cases k
    change T () (UnaryHorn.read (Reflection.Finite.code (LocalData.tags alphabet) ∘ σ) x) at j
    rw [Mixed.read_at] at j
    exact (key i _).mp j
  | eq x y =>
    change UnaryHorn.read (Reflection.Finite.code (LocalData.tags alphabet) ∘ σ) x =
      UnaryHorn.read (Reflection.Finite.code (LocalData.tags alphabet) ∘ σ) y at j
    rw [Mixed.read_at,Mixed.read_at] at j
    exact Alias.basic (back i) j

end Direct

end Hstar.Observation.Completion.Reflection.Work
