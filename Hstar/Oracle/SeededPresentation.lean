module

import Hstar.Oracle.AuditLocalShape
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.FeedbackContexts
public import Hstar.Oracle.SeededFused
public import Hstar.Oracle.SeededGround
import Hstar.Oracle.SeededLocalProof

/-! # A twelve-equation presentation on generated data
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Generation.Layer (Shape)
open Reflection.Finite (Alphabet)
open Power (Ctx Env)
open LocalData (term target)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Seeded.Ground

def equations (a : Alphabet) := Audit.recorded (Law a) (initial a)

/-- Both the program congruence and the logical rules use the same alphabet. -/
structure Presentation (a : Alphabet) (extra : Term → Term → Prop) : Prop where
  convert : ∀ x y, term a x = term a y ↔ Audit.Generated extra x y
  compile : ∀ {Γ : Ctx} (p : Power.Source.Formula Γ),
    Power.Source.Proof [] p → Fused.Has a (target a p.encode)
  correct : ∀ {Γ : Ctx} (p : Power.Source.Formula Γ),
    Has a (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ

theorem present {a : Alphabet} {r : Term → Term → Prop} (h : a.OrbitValid)
    (e : ∀ x y, term (setup a) x = term (setup a) y ↔ Audit.Generated r x y) :
    Presentation (setup a) r :=
  ⟨e,fun p => (source h p).1,fun p d ρ =>
    (p.meaning ρ).mp (Seeded.correct (valid h) p.encode ρ d)⟩

theorem polynomial {a : Shape} (h : a.based) (u : a.recursive) :
    let t := a.alphabet .identity .identity
    Presentation (setup t) (equations t) :=
  present (a.canonical.valid h u)
    (Ground.exact ((Audit.closed_iff ..).mpr (Algebra.reduces_sound (Audit.shape_seed_reduce h))))

theorem trees (label : Term) :
    let t := (Shape.trees label).alphabet .identity .identity
    Presentation (setup t) (equations t) :=
  polynomial rfl rfl

open Audit (act compose)
open Hstar.Algebra

theorem decode (a : Alphabet) : (initial a).Same (base a) (a.k ▹ a.z) .k := by
  have d : (initial a).Same (base a) (a.k ◆ (Term.k ▹ a.z)) (Term.k ▹ Term.k) :=
    LocalData.convert (setup a) .seed
  refine Eq.trans (conversion a (x := a.k ▹ a.z) (y := (a.k ◆ (Term.k ▹ a.z)) ▹ Term.k) ?_)
    (Eq.trans (Feedback.Log.pre d Term.k) (conversion a (x := Term.k ▹ Term.k ▹ Term.k) (y := .k) ?_))
  · rw [act,act,compose,act,Algebra.k_apply]
  rw [act,act,Algebra.k_apply]

def withSeed (a : Alphabet) :=
  Audit.recorded (Law a) ((initial a).addEq (a.k ▹ a.z) Term.k)

theorem general {a : Alphabet} (h : a.OrbitValid) : Presentation (setup a) (withSeed a) := by
  apply present h
  intro x y
  let b := base a
  let l := initial a
  let u := a.k ▹ a.z
  have e : Audit.Generated (withSeed a) u .k := .extra (.inr List.mem_cons_self)
  have v := Audit.same_of_seed (a := a) (r := Law a) (l := l.addEq u .k) e x y
  exact Iff.trans ⟨Feedback.Respects.same (Feedback.Simulates.addEq b l u .k).eq,
    Feedback.Respects.same ((Feedback.Simulates.refl b l).eqStep (decode a)).eq⟩ v

theorem hierarchy (label : Term) :
    let a := LocalData.hierarchy label
    Presentation (setup a) (withSeed a) :=
  general (LocalData.admissible label)

end Seeded.Ground

end Hstar.Observation.Completion.Reflection
