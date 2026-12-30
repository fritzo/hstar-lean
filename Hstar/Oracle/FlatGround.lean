module

public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.LoopArithmetic
import Hstar.Oracle.SourceTranslation
import Hstar.Oracle.LoopDecoder
public import Hstar.Oracle.FlatClauses
public import Hstar.Oracle.FlatCompile
import Hstar.Oracle.FlatExact
import Hstar.Oracle.FlatSound
import Hstar.Oracle.FlatTruth

/-! # Full source arithmetic with no ranks or equality premises in the reflection clauses
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Ground
open Reflection.Finite (Alphabet)
open LocalData (tags term)
open Loop (Represents direct unboxed)
open Loop.Ground (Pairs Decoder scott scott_valid scott_decoder scott_domain setup
  conversion reduction equations localPairs decoded)
open Power (Ctx Env)
open Spell (env formula target)
local infixr:60 " ◆ " => Term.comp

def theory (a : Alphabet) (op : Term) (d : Pairs) : UnaryHorn.Library Unit :=
  ⟨equations d,Raw.rules a op⟩

theorem sizes (a : Alphabet) (op : Term) (d : Pairs) :
    (theory a op d).equalities.length = 8 + d.length ∧
      (theory a op d).clauses.length = 14 :=
  ⟨(Loop.Ground.sizes a op d).1,rfl⟩

variable {a : Alphabet} {d : Pairs} {op : Term} {Γ : Ctx}

private theorem spell {Γ : Power.Ctx} : (x : Power.Term Γ .num) →
    Spelling.term a x = Spelling.term (setup a d) x
  | .var _ => by rw [Spelling.term,Spelling.term]
  | .zero => by rw [Spelling.term,Spelling.term]; rfl
  | .succ x => by rw [Spelling.term,Spelling.term,spell x]; rfl
  | .add x y => by rw [Spelling.term,Spelling.term,spell x,spell y]; rfl
  | .mul x y => by rw [Spelling.term,Spelling.term,spell x,spell y]; rfl

private theorem spell_formula {Γ : Power.Ctx} : (p : Power.Pred Γ) →
    formula a op p = formula (setup a d) op p
  | .eq x y => by rw [formula,formula,spell (d := d) x,spell (d := d) y]
  | .mem x (.var _) => by rw [formula,formula,spell (d := d) x]
  | .mem x (.name p) => by rw [formula,formula,spell (d := d) x,spell_formula p]
  | .bot => by rw [formula,formula]
  | .meet p q => by rw [formula,formula,spell_formula p,spell_formula q]
  | .imp p q => by rw [formula,formula,spell_formula p,spell_formula q]
  | .all _ p => by rw [formula,formula,spell_formula p]; rfl

/-- The target spelling is independent of the ground conversion list. -/
theorem target_setup {Γ : Power.Ctx} {op : Term} (p : Power.Pred Γ) :
    target a op p = target (setup a d) op p := by
  have v : env a Γ = env (setup a d) Γ := by
    clear p
    induction Γ with
    | nil => rfl
    | cons t Γ ih => rw [env,env,ih]; cases t <;> rfl
  rw [target,target,spell_formula (d := d),v]

theorem theorem_iff (u : Decoder a d) (p : Power.Pred Γ) :
    let b := setup a d
    let s := sorts b op
    (theory a op d).Derives () (target a op p) ↔
      ∀ r, Theory b op r → entail r (s.env Γ) (s.lang.translate p) := by
  dsimp only
  rw [target_setup (d := d)]
  let b := setup a d
  have k := UnaryHorn.proof_iff (a := tags b) (conversion u)
    (Raw.rules b op) () (target b op p)
  change (theory a op d).Derives () (target b op p) ↔
    UnaryHorn.Least (Raw.rules b op) () (a := tags b) (term b (target b op p)) at k
  rw [k,Spell.target_eq,Raw.least_iff]
  rfl

theorem source (h : a.OrbitValid) (u : Decoder a d) (v : Represents a op)
    (p : Power.Source.Formula Γ) :
    let goal := (theory a op d).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  have k := theorem_iff (op := op) u p.encode
  dsimp only at k
  rw [k]
  have i := Loop.Ground.valid h u
  exact ⟨fun j _ c => c.compile (reduction u) j.compile,
    fun j => source_truth i v p (j _ (sound i v))⟩

def standard := theory scott .j []

theorem length : standard.equalities.length = 8 ∧ standard.clauses.length = 14 :=
  ⟨rfl,rfl⟩

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := standard.Derives () (target scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source scott_valid scott_decoder scott_domain p

theorem orbit {a : Alphabet} (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let op := Term.j ◆ a.k
    let goal := (theory a op (localPairs a)).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source h (decoded h) (unboxed h) p

theorem singletons (p : Power.Source.Formula Γ) :
    let a := MaskStream.alphabet
    let goal := (theory a .j (localPairs a)).Derives () (target a .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source MaskStream.valid (decoded MaskStream.valid) direct p

end Ground

end Flat

end Hstar.Observation.Completion.Reflection
