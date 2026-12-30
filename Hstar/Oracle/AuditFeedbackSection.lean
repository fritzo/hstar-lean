module

public import Hstar.Oracle.AuditFeedbackGround
import Hstar.Oracle.AuditLocalShape
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FeedbackSection
public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.FeedbackSingle

/-! # One export using ten uniform equations and one equation for the guard

Commutativity and a single comparison with DIV suffice for all masks.
The only data-dependent equation says that composing the guard with
its section leaves the guard unchanged.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open Feedback (sectionTerm SectionLaw Scope project)
open LocalData (restrict target)
open Generation.Layer (Shape)
open DataTerms (value)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "J" => Term.j
local notation "I" => Term.identity
local notation "DIV" => Term.div
local notation "v(" t ")" => (Algebra.denote t : Open)

/-- Add two uniform equations to those needed for imports. -/
inductive ExportLaw : Term → Term → Prop where
  | order {x y} : JoinLaw x y → ExportLaw x y
  | commute : ExportLaw (Term.c ▹ J) J
  | over : ExportLaw (Term.identity.join DIV) DIV

variable {a : Alphabet} {x y : Term} {r : Term → Term → Prop}

theorem ExportLaw.sound (e : ExportLaw x y) : value x = value y := by
  cases e with
  | order m => exact congrArg embed m.sound
  | commute =>
    apply congrArg embed
    apply Behavior.ext
    intro f
    apply Behavior.ext
    intro g
    exact (Algebra.c_apply (Algebra.denote J) f g).trans (sup_comm g f)
  | over =>
    rw [LocalData.order_iff]
    change embed _ ≤ embed _
    exact (embed_le_iff _ _).mpr (Behavior.le_of_app_le fun t =>
      (Behavior.identity_apply t).le.trans (Behavior.le_div t))

theorem over (p : Term) : Generated ExportLaw (p.join (DIV ◆ p)) (DIV ◆ p) := by
  have d := (Generated.order (.distribute I DIV p)).mono (fun e => ExportLaw.order e)
  have u : Generated ExportLaw (I ◆ p) p := .base ((Basis.exact_iff ..).mpr
    ((closed_iff ..).mpr (base open_base (.left p))))
  exact (((Generated.refl J).ap u.symm).ap (.refl _)).trans
    (d.symm.trans (((Generated.refl Term.b).ap (.extra .over)).ap (.refl p)))

theorem read_section (a : Alphabet) :
    Basis.Derives (Term.c ▹ sectionTerm a) ((Term.c ▹ restrict a) ◆ a.fixedTerm) := by
  apply (Basis.exact_iff ..).mpr
  apply (closed_iff ..).mpr
  apply open_base.ext
  intro t
  apply open_base.ext
  intro u
  simp only [sectionTerm,DataTerms.shift,compose,act,Algebra.c_apply,Algebra.b_apply]

/-- A derivation of guard absorption may come from any ground extension
containing the uniform equations. -/
theorem section_support (laws : ∀ {f g}, ExportLaw f g → r f g)
    (guard : Generated r (restrict a ◆ sectionTerm a) (restrict a)) :
    Feedback.Support (background r a) Feedback.empty := by
  have take {u v : Term} (d : Generated r u v) : Feedback.empty.Same (background r a) u v :=
    LocalData.convert _ (.extra (.inl d))
  refine ⟨fun e => take (.base (evaluation e)),
    fun e => take ((Generated.order e).mono (fun h => laws (.order h))),?_⟩
  intro u v e
  cases e with
  | commute f g =>
    apply take
    refine .trans ?_ (((Generated.extra (laws .commute)).ap (.refl g)).ap (.refl f))
    exact Generated.of_open (Algebra.c_apply v(J) v(g) v(f)).symm
  | over p => exact take ((over p).mono laws)
  | read => exact take (.base (read_section a))
  | absorb f =>
    apply take
    refine .trans ?_ (guard.ap (.refl f))
    exact Generated.of_open (compose (restrict a) (sectionTerm a) v(f)).symm

def sectionLaws (a : Alphabet) (x y : Term) :=
  ExportLaw x y ∨ (x = restrict a ◆ sectionTerm a ∧ y = restrict a)

theorem section_valid (h : a.OrbitValid) : (background (sectionLaws a) a).OrbitValid := by
  apply background_valid h
  rintro _ _ (d | ⟨rfl,rfl⟩)
  · exact d.sound
  rw [DataTerms.value_comp,Feedback.section_value,LocalData.restrict_at,Finite.value_fixed]
  exact (Samples.generated h.toOrbitSplit).2

open Power (Ctx Env)

/-- The restriction rule simulates all six original exchanges. Its
ground conversion is exact after every log, even before reachability
has been checked. Arithmetic soundness uses reachable histories. -/
theorem trees_one_export (label : Term) {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let a := (Shape.trees label).alphabet .identity .identity
    let t := background (sectionLaws a) a
    let s := project (Scope t)
    Feedback.Implements t (Feedback.both t) s ∧
      (∀ l f g, Feedback.Log.Same l t f g ↔ Generated (recorded (sectionLaws a) l) f g) ∧
      (Power.Source.Proof [] p → Feedback.Provable t s (target t p.encode)) ∧
      (Feedback.Provable t s (target t p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) := by
  intro a t s
  have h := section_valid (Shape.trees_valid label)
  have d : Feedback.Support t Feedback.empty :=
    section_support (a := a) (fun e => Or.inl e) (.extra (.inr ⟨rfl,rfl⟩))
  have seed : Closed (a.k ▹ a.z) .k := (closed_iff ..).mpr
    (Algebra.reduces_sound (shape_seed_reduce (a := Shape.trees label) rfl))
  exact ⟨Feedback.implements_project d id,same_iff _ seed,
    Feedback.source h (Feedback.safe_scope h) p⟩

end Hstar.Observation.Completion.Reflection.Audit
