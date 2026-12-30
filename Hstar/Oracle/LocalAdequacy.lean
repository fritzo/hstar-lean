module

public import Hstar.Oracle.LocalMeaning
import Hstar.Oracle.OrbitData
import Hstar.Oracle.FiniteSemantics
import Hstar.Oracle.OrbitEvaluation

/-! # Exact meaning of the guarded translation, including open set parameters
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow DataTerms Reflection.Finite Sequent

variable {a : Alphabet} (h : a.OrbitValid)
local notation "U" => Syntax a
local notation "Z" => value a.z
local notation "N" => value a.s
local notation "M" => value a.k
local notation "imp" => Finite.Implies (tags_valid h)

local notation "L" => language (domain a)
open Power (Ctx Pred Env)

theorem exact_output {Γ : Ctx} : (p : Pred Γ) → {e : Completion} → {ρ : Env Γ} →
    Splits.Matches Z N M e ρ → (Truth h ((L).translate p) e ↔ Power.eval ρ p)
  | .eq x y, _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.eq _ _) _ ↔ _
    rw [eqTruth,evaluateTerm,evaluateTerm,h.toOrbitSplit.eval_term he,
      h.toOrbitSplit.eval_term he,h.toOrbitSplit.injective.eq_iff]
    rfl
  | .mem x (.var i), _, _, he => by
    rw [Language.translate,memTruth,evaluateTerm,evaluateProj,h.toOrbitSplit.eval_term he,he.sets]
    rfl
  | .mem x (.name p), _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.pull _ _) _ ↔ _
    rw [plugTruth,evaluateTerm,h.toOrbitSplit.eval_term he]
    exact exact_output p (he.num _)
  | .bot, e, _, _ => by
    rw [Language.translate,absurd_eq]
    exact iff_of_false (fail_at (tags_valid h) e) id
  | .meet p q, _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.meet _ _) _ ↔ _
    rw [meetTruth,exact_output p he,exact_output q he]
    rfl
  | .imp p q, _, _, he => by
    rw [Language.translate]
    change Truth h (arrow _ _) _ ↔ _
    rw [arrowTruth,exact_output p he,exact_output q he]
    rfl
  | .all .num p, _, _, he => by
    rw [Language.translate]
    change Truth h (bound (domain a) _) _ ↔ _
    rw [dataTruth,Power.eval]
    exact forall_congr' fun n => exact_output p (he.num n)
  | .all .sets p, _, _, he => by
    rw [Language.translate]
    change Truth h (bound (trivialQ U) _) _ ↔ _
    rw [setTruth,Power.eval]
    constructor
    · intro allS t
      obtain ⟨x,hx⟩ := h.toOrbitSplit.represent t
      rw [← hx]
      exact (exact_output p (he.set x)).mp (allS x)
    exact fun allS x => (exact_output p (he.set x)).mpr (allS _)

/-- The same numeral presentation works for every formula and proof. -/
theorem closed_iff (p : Pred []) (e : Completion) (ρ : Env []) :
    Truth h (conclusion a p) e ↔ Power.eval ρ p :=
  exact_output h p ⟨(fun i => nomatch i), (fun i => nomatch i)⟩

end Hstar.Observation.Completion.Reflection.LocalData
