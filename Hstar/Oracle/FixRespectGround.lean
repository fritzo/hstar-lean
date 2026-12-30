module

public import Hstar.Oracle.FixRespectList
public import Hstar.Oracle.LoopArithmetic
import Hstar.Oracle.FixRespectLower
import Hstar.Oracle.FixRespectSemantic

/-! # Thirteen clauses with no data programs in the induction clause

The observer, rank reader and membership test are unchanged.
The final clause has one proof premise and no equality premises.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Loop (Represents atom target)
open Loop.Ground (Pairs Decoder equations setup scott scott_valid scott_decoder scott_domain)
open Reflection.Finite (Alphabet)
open Power (Ctx Env)

def theory (a : Alphabet) (op : Term) (d : Pairs) : UnaryHorn.Library Unit :=
  ⟨equations d,clauses a (atom op)⟩

theorem sizes (a : Alphabet) (op : Term) (d : Pairs) :
    (theory a op d).equalities.length = 8 + d.length ∧
      (theory a op d).clauses.length = 13 :=
  ⟨(Loop.Ground.sizes a op d).1,rfl⟩

variable {a : Alphabet} {op : Term} {d : Pairs} {Γ : Ctx}

theorem arithmetic (h : a.OrbitValid) (u : Decoder a d) (v : Represents a op)
    (p : Power.Source.Formula Γ) :
    let goal := (theory a op d).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [Loop.Ground.target_setup (d := d)]
  let b := setup a d
  have k := UnaryHorn.proof_iff (a := LocalData.tags b) (Loop.Ground.conversion u)
    (clauses b (atom op)) () (target b op p.encode)
  exact ⟨fun j => k.mpr (lower (Loop.Ground.reduction u) j),
    fun j => upper (Loop.Ground.valid h u) v p (k.mp j)⟩

def standard := theory scott .j []

theorem standard_sizes : standard.equalities.length = 8 ∧ standard.clauses.length = 13 :=
  ⟨rfl,rfl⟩

theorem standard_arithmetic (p : Power.Source.Formula Γ) :
    let goal := standard.Derives () (target scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  arithmetic scott_valid scott_decoder scott_domain p

end Hstar.Observation.Completion.Reflection.FixRespect
