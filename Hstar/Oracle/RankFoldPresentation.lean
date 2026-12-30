module

public import Hstar.Oracle.SeededPresentation
public import Hstar.Oracle.RankFoldReader
import Hstar.Oracle.RankFoldMap
import Hstar.Oracle.RankFoldSound

/-! # Full arithmetic on one unary predicate

The thirteen proof clauses use `Accept` as a positive condition on
programs. No additional rank facts or program conversions are required.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Board.Unary (Hom)
open Reflection.Finite (Alphabet Program)
open LocalData (term tags target)
open Seeded.Ground (setup valid)
open Generation.Layer (Shape)
open Power (Ctx Pred Env)
variable {a : Alphabet} {Γ : Ctx}

def Proves (a : Alphabet) (x : Term) := Proof a (Accept a) (term a x)

theorem replay (a : Alphabet) {x : Program (tags (setup a))}
    (d : Proof (setup a) Count x) : Proof (setup a) (Accept (setup a)) x := by
  let t := tags (setup a)
  let f : Hom t t := ⟨id,fun _ => rfl,fun _ _ => rfl⟩
  exact transport (a := setup a) (b := setup a) (s := Accept (setup a)) f
    rfl rfl (accept_count a) d

theorem correct (h : a.OrbitValid) (p : Pred Γ) (ρ : Env Γ)
    (u : Proves a (target a p)) : Power.eval ρ p := by
  rw [Proves,Seeded.target_key] at u
  exact Seeded.entails_open h p ρ (sound h u)

theorem arithmetic (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := setup a
    (Power.Source.Proof [] p → Proves b (target b p.encode)) ∧
      (Proves b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun d => replay a ((source h p).1 d),
    fun d ρ => (p.meaning ρ).mp (correct (valid h) p.encode ρ d)⟩

structure Presentation (a : Alphabet) (extra : Term → Term → Prop) : Prop where
  convert : ∀ x y, term a x = term a y ↔ Audit.Generated extra x y
  compile : ∀ {Γ : Ctx} (p : Power.Source.Formula Γ),
    Power.Source.Proof [] p → Proves a (target a p.encode)
  correct : ∀ {Γ : Ctx} (p : Power.Source.Formula Γ),
    Proves a (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ

theorem present {r : Term → Term → Prop} (h : a.OrbitValid)
    (p : Seeded.Ground.Presentation (setup a) r) :
    Presentation (setup a) r :=
  ⟨p.convert,fun x => (arithmetic h x).1,fun x => (arithmetic h x).2⟩

theorem polynomial {a : Shape} (h : a.based) (u : a.recursive) :
    let t := a.alphabet .identity .identity
    Presentation (setup t) (Seeded.Ground.equations t) :=
  present (a.canonical.valid h u) (Seeded.Ground.polynomial h u)

theorem trees (label : Term) :
    let t := (Shape.trees label).alphabet .identity .identity
    Presentation (setup t) (Seeded.Ground.equations t) :=
  polynomial rfl rfl

theorem general (h : a.OrbitValid) :
    Presentation (setup a) (Seeded.Ground.withSeed a) :=
  present h (Seeded.Ground.general h)

theorem hierarchy (label : Term) :
    let t := LocalData.hierarchy label
    Presentation (setup t) (Seeded.Ground.withSeed t) :=
  general (LocalData.admissible label)

end Hstar.Observation.Completion.Reflection.RankFold
