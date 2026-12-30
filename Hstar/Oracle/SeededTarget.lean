module

public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.SourceTranslation
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.LocalAdequacy
public import Hstar.Oracle.PowerArithmeticModel
public import Hstar.Oracle.FormationInitial
public import Hstar.Oracle.SeededUnary
import Hstar.Oracle.FormationReduce
import Hstar.Oracle.SeededProof

/-! # Arithmetic with only one datatype-independent rank-zero fact

The finite proof uses the three formation equations, the normalization
equations and one contextual comparison clause. Soundness applies to all
derivations of a target, with arbitrary free variables.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded
open Sequent LocalData Board.Unary
open Reflection.Finite (Alphabet Program)
open Power (Ctx Pred Env)
variable {a : Alphabet} {Γ : Ctx}

def configured (a : Alphabet) : Alphabet :=
  let b := extend a
  (Feedback.Formation.initial b).extend b

theorem configured_valid (h : a.OrbitValid) : (configured a).OrbitValid :=
  ((Feedback.Formation.reached (extend a) (r := Feedback.both (extend a)) id).correct
    (valid h) (Feedback.safe_both (valid h))).extendsValid (valid h)

def Has (a : Alphabet) (x : Term) := Proof a (term a x)

theorem compile (a : Alphabet) {p : Pred Γ} (d : Power.Deriv .full p) :
    Has (configured a) (target (configured a) p) := by
  let b := extend a
  let l := Feedback.Formation.initial b
  have u := (Feedback.Formation.reduce (evaluates a l) (Feedback.Formation.ready b) rfl).contains
    (l.compile b d)
  rw [configured, Feedback.Log.target_extend]
  exact replay (supports a l) u

theorem target_key (a : Alphabet) (p : Pred Γ) :
    term a (target a p) = key (@context (Syntax a) (frame a) (domain a) Γ) (conclusion a p) := by
  have e (u v : Spelling.Raw) : term a (Formal.push u.key v.key) = key (parse a u) (parse a v) := by
    change Board.tuple (term a u.key) (term a v.key) = _
    rw [term, term, Spelling.Raw.key_eq, Spelling.Raw.key_eq]
    rfl
  rw [target, e, env_eq, query_eq]
  rfl

theorem entails_open (h : a.OrbitValid) (p : Pred Γ) (ρ : Env Γ)
    (u : LocalData.Entails h (context (domain a) Γ) (conclusion a p)) :
    Power.eval ρ p := by
  induction Γ with
  | nil =>
    let e := DataTerms.value .bottom
    exact (LocalData.closed_iff h p e ρ).mp (u e (Finite.unit_at (tags_valid h) e))
  | cons s Γ ih =>
    let τ : Env Γ := fun i => ρ (.there i)
    have e : @Power.push _ _ τ (ρ .here) = @ρ := by
      funext t i
      cases i <;> rfl
    rw [← e]
    have logic : Logic (LocalData.Entails h) :=
      rebase_logic (models h).toLogic (term a a.z) (term a a.s) (term a a.fold)
    have g := logic.generalizeBound (p := context (domain a) Γ) (g := guardFor (domain a) s)
        (q := conclusion a p) u
    exact ih (.all s p) τ (by rw [conclusion, Language.translate]; exact g) (ρ .here)

theorem correct (h : a.OrbitValid) (p : Pred Γ) (ρ : Env Γ) (u : Has a (target a p)) :
    Power.eval ρ p := by
  rw [Has, target_key] at u
  exact entails_open h p ρ (u.sound h)

theorem source (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := configured a
    (Power.Source.Proof [] p → Has b (target b p.encode)) ∧
      (Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun d => compile a d.compile,
    fun u ρ => (p.meaning ρ).mp (correct (configured_valid h) p.encode ρ u)⟩

theorem hierarchy_source (label : Term) (p : Power.Source.Formula Γ) :
    let b := configured (hierarchy label)
    (Power.Source.Proof [] p → Has b (target b p.encode)) ∧
      (Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source (admissible label) p

end Hstar.Observation.Completion.Reflection.Seeded
