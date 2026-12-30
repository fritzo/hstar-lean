module

public import Hstar.Oracle.FormationRun
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FeedbackSection
public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.FeedbackSingle

/-! # Full source translation with ordinary formation equations and one induction fact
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

open Power (Ctx Env)

namespace Formation

variable {a : Alphabet} {r : Feedback.Rules} {l : Log} {Γ : Ctx}

private def extend (a : Alphabet) (r : Feedback.Rules) : Feedback.Rules :=
  ⟨fun _ => False,fun b => Basic a b ∨ r.outward b⟩

private theorem validExtension (h : a.OrbitValid) (v : Safe r) : Safe (extend a r) where
  inward e := False.elim e
  outward u := Or.elim u (fun b => (b.correct h).mp) (fun b => v.outward b)

private theorem liftRun (p : Run a r l) : Reach a (extend a r) l := by
  induction p with
  | start => exact reached _ Or.inl
  | merge _ u v ih => exact ih.merge (Or.inr u) (includeSmall v)

theorem source (h : a.OrbitValid) (e : Evaluates empty a) (v : Safe r)
    (p : Power.Source.Formula Γ) :
    (Power.Source.Proof [] p → Proves a r (target a p.encode)) ∧
      (Proves a r (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) := by
  constructor
  · intro d
    exact ⟨_,.start,(Run.start (a := a) (r := r) |>.same_proofs e _).mpr
      ((initial a).compile a d.compile)⟩
  rintro ⟨_,q,u⟩ ρ
  exact (p.meaning ρ).mp ((liftRun q).open_target h (validExtension h v) p.encode ρ
    (includeSmall u))

theorem simulate (d : Support a empty) :
    (∀ x y, EqualAt a (both a) x y → Equates a (project (Scope a)) x y) ∧
    (∀ x, Provable a (both a) x → Proves a (project (Scope a)) x) := by
  have k : Implements a (both a) (project (Scope a)) := implements_project d id
  constructor
  · intro x y p
    obtain ⟨_,v,u⟩ := k.equal p
    obtain ⟨_,t,m⟩ := replay d.ev d.ord (fun v => False.elim v) v
    exact ⟨_,t,Respects.same m.eq u⟩
  intro x p
  obtain ⟨_,v,u⟩ := k.proof p
  obtain ⟨_,t,m⟩ := replay d.ev d.ord (fun v => False.elim v) v
  exact ⟨_,t,(t.same_proofs d.ev x).mpr (m.has u)⟩

theorem one_fact (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := augmented a
    let r := project (Scope b)
    (Power.Source.Proof [] p → Proves b r (target b p.encode)) ∧
      (Proves b r (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source (augmented_valid h) (augmented_support a).ev (safe_scope (augmented_valid h)) p

end Formation
end Feedback

end Hstar.Observation.Completion.Reflection
