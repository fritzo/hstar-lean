module

public import Hstar.Oracle.AuditLocalRelative
public import Hstar.Oracle.PowerArithmeticModel
public import Hstar.Oracle.LayerStrength
import Hstar.Oracle.AuditLocalShape

/-! # The guarded arithmetic compiler with ground program conversion

The ground calculus and its six closed equations suffice on every
canonical infinite polynomial shape. For general orbit alphabets one
additional closed seed equation suffices.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Generation.Layer (Shape)
open LocalData (term target Theorem)
open Reflection.Finite (Alphabet)
open Power (Ctx Pred Env)
local infixl:70 " ▹ " => Term.app

/-- Exact conversion, translation of every source derivation and truth
of every provable closed target for one and the same alphabet. -/
structure Presentation (a : Alphabet) (eq : Term → Term → Prop) : Prop where
  convert : ∀ x y, term a x = term a y ↔ eq x y
  compile : ∀ {Γ : Ctx} (p : Pred Γ), Power.Deriv .full p → Theorem a (target a p)
  correct : ∀ (p : Pred []) (ρ : Env []), Theorem a (target a p) → Power.eval ρ p

theorem strength {t : Alphabet} (h : t.OrbitValid) (seed : Closed (t.k ▹ t.z) .k) :
    Presentation (withAudit t) Basis.Derives :=
  ⟨fun x y => (Finite.code_eq _ x y).trans
    (Basis.tags_exact_iff ((Basis.exact_iff ..).mpr seed) x y),
    fun _ d => LocalData.compile _ d,fun p ρ => LocalData.correct (withAudit_valid h) p ρ⟩

theorem shape_strength {a : Shape} (h : a.based) (r : a.recursive) :
    Presentation (withAudit (a.alphabet .identity .identity)) Basis.Derives :=
  strength (a.canonical.valid h r)
    ((closed_iff ..).mpr (Algebra.reduces_sound (shape_seed_reduce h)))

theorem trees_strength (label : Term) :
    Presentation (withAudit ((Shape.trees label).alphabet .identity .identity)) Basis.Derives :=
  shape_strength rfl rfl

open Basis (relative Assuming)

theorem relative_strength {t : Alphabet} (h : t.OrbitValid) :
    Presentation (relative t) (Assuming t) :=
  ⟨fun x y => (Finite.code_eq _ x y).trans (Basis.relative_iff t x y),
    fun _ d => LocalData.compile _ d,fun p ρ => LocalData.correct (Basis.relative_valid h) p ρ⟩

theorem hierarchy_strength (label : Term) :
    let t := LocalData.hierarchy label
    Presentation (relative t) (Assuming t) :=
  relative_strength (LocalData.admissible label)

end Hstar.Observation.Completion.Reflection.Audit
