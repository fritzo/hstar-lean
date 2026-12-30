module

public import Hstar.Oracle.MixedNative
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FlatRelated

/-! # One rule for exporting all unconditional equalities
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Exchange
open Mixed
open Delta (alphabet code)
open LocalData (evaluate)
open Loop.Ground (scott)
open Power (Ctx Env)
open DataTerms (value)
local notation "ev" => evaluate validOrbit
local notation "B" => Sequent.basis (LocalData.Syntax alphabet)
local notation "eqn" => Shallow.Basis.atom B
local notation "v" => Expr.var (α := ℕ)

def reflect : Rule :=
  ⟨[Raw.seq (.const Spell.top) (Raw.atom (v 0) (v 1))],.eq (v 0) (v 1)⟩

def key (x y : Term) := Formal.push Spell.top (Spell.atom x y)

theorem key_iff (x y : Term) :
    meaning (value (key x y)) ↔ value x = value y := by
  rw [key,seq]
  let t := code (Term.app .k .bottom)
  change Seq (ev (eqn t t)) (ev (eqn (code x) (code y))) ↔ _
  rw [evaluate_atom,evaluate_atom]
  constructor
  · intro i
    apply ext_app
    intro e
    exact (holds_atom _ _ _).mp (i.apply ((holds_atom _ _ e).mpr rfl))
  intro e
  exact ⟨Form.atom _ _,Form.atom _ _,fun z _ =>
    (holds_atom _ _ z).mpr (congrArg (fun f => app f z) e)⟩

theorem reflect_sound : Sound meaning reflect := by
  intro σ hs
  have j := hs _ (List.Mem.head _)
  exact (key_iff (σ 0) (σ 1)).mp j

def rules := reflect :: lift Native.Bound.theory

theorem length : rules.length = 23 := rfl
theorem model : Models meaning rules := base.cons reflect_sound

variable {r : List Rule} {Γ : Ctx} {x y : Term}

theorem arithmetic_of (i : lift Native.Bound.theory ⊆ r) (m : Models meaning r)
    (p : Power.Source.Formula Γ) :
    let goal := Derives r (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  exact ⟨fun j => (of_unary (l := Native.Bound.theory)
    ((Native.Bound.arithmetic p).1 j)).weaken i,
    fun j => (exactly p).mp (j.sound m)⟩

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives rules (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  arithmetic_of (List.subset_cons_of_subset _ (List.Subset.refl _)) model p

theorem merge (i : reflect ∈ r) (d : Derives r (.holds (key x y))) :
    Derives r (.eq x y) := by
  let σ := fun n : ℕ => if n = 0 then x else y
  apply Derives.fire i σ
  intro p e
  obtain rfl : p = Raw.seq (.const Spell.top) (Raw.atom (v 0) (v 1)) :=
    List.mem_singleton.mp e
  exact d

end Exchange

end Flat

end Hstar.Observation.Completion.Reflection
