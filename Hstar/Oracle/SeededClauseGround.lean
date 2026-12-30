module

public import Hstar.Oracle.SeededPresentation
public import Hstar.Oracle.SeededClauseModel
import Hstar.Oracle.SeededClauseExact

/-! # Ground Horn derivations on every key of an arithmetic presentation -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Clauses
open Reflection.Finite (Alphabet)
open Power (Ctx Env)
open LocalData (term target)

variable {a : Alphabet} {r : Term → Term → Prop} (h : Ground.Presentation a r)
include h

/-- The only conversion rule for ground proofs uses the presented congruence. -/
theorem ground_iff (k : Predicate) (x : Term) :
    UnaryHorn.Proof (Audit.Generated r) (library a) k x ↔ model a k (term a x) :=
  (UnaryHorn.proof_iff (a := LocalData.tags a) h.convert _ k x).trans (all_keys ..)

theorem source {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let goal := UnaryHorn.Proof (Audit.Generated r) (library a) .proof (target a p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun d => (ground_iff h ..).mpr (h.compile p d),
    fun d => h.correct p (Fused.Proof.embed ((ground_iff h ..).mp d))⟩

end Hstar.Observation.Completion.Reflection.Seeded.Clauses
