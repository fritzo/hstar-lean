module

import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FeedbackSection
public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.FeedbackPrepare

/-! # A single export rule retains all six exchanges and full arithmetic
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

variable {a : Alphabet} {u : Term → Prop}

/-- It suffices for the restriction predicate to contain the three indicated families. -/
theorem implements_project (d : Support a empty) (i : ∀ {r}, Scope a r → u r) :
    Implements a (both a) (project u) where
  read {l b} p j v := ⟨_,p,inward (d.weaken l).ev (d.weaken l).ord j v⟩
  write {l b} p j v := by
    obtain ⟨r,x,y,h,w,e⟩ := (d.weaken l).prepare j v
    exact ⟨_,p.merge (Output.project (i h) x y) w,
      e (.addEq ..) (Log.rememberEq _ _ List.mem_cons_self)⟩

theorem implements_scope (a : Alphabet) :
    Implements (augmented a) (both (augmented a)) (project (Scope (augmented a))) :=
  implements_project (augmented_support a) id

open Power (Ctx Pred Env)
variable {Γ : Ctx} {l : Log} {r : Feedback.Rules}

theorem Log.generalize {s : Power.Base} {p : Pred (s :: Γ)}
    (u : l.Has a (target a p)) : l.Has a (target a (.all s p)) := by
  apply (l.target_iff ..).mpr
  have g := (l.rules a).generalizeBound (p := context (domain (l.extend a)) Γ)
    (g := guardFor (domain (l.extend a)) s)
    (q := conclusion (l.extend a) p) ((l.target_iff a p).mp u)
  rw [conclusion, Language.translate]
  exact g

theorem Reach.open_target (h : a.OrbitValid) (s : Safe r) (d : Reach a r l)
    (p : Pred Γ) (ρ : Env Γ) (u : l.Has a (target a p)) : Power.eval ρ p := by
  induction Γ with
  | nil => exact d.closed h s ρ u
  | cons t Γ ih =>
    let τ : Env Γ := fun i => ρ (.there i)
    have e : @Power.push _ _ τ (ρ .here) = @ρ := by
      funext t i
      cases i <;> rfl
    rw [← e]
    exact ih (.all t p) τ (Log.generalize u) (ρ .here)

theorem source (h : a.OrbitValid) (s : Safe r) (p : Power.Source.Formula Γ) :
    (Power.Source.Proof [] p → Provable a r (target a p.encode)) ∧
      (Provable a r (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) := by
  refine ⟨fun u => ⟨_,.start,empty.compile a u.compile⟩,?_⟩
  rintro ⟨_,d,u⟩ ρ
  exact (p.meaning ρ).mp (d.open_target h s p.encode ρ u)

theorem one_export (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := augmented a
    let s := project (Scope b)
    Implements b (both b) s ∧
      (Power.Source.Proof [] p → Provable b s (target b p.encode)) ∧
      (Provable b s (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨implements_scope _,source (augmented_valid h) (safe_scope (augmented_valid h)) p⟩

end Feedback

end Hstar.Observation.Completion.Reflection
