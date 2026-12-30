module

public import Hstar.Oracle.LoopEvaluation
import Hstar.Oracle.OrbitData

/-! # Truth at every assignment for programs naming sets by fixed points
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Shallow Sequent LocalData
open Power (Ctx Pred Env)
open Reflection.Finite (Alphabet fail_at)
variable {a : Alphabet} {op : Term} (h : a.OrbitValid)
local notation "L" => Sorts.lang (sorts a op)
local notation "U" => Syntax a

theorem exact_output (v : Represents a op) {Γ : Ctx} : (p : Pred Γ) → {e : Completion} → {ρ : Env Γ} →
    Assigns a op e ρ → (Truth h ((L).translate p) e ↔ Power.eval ρ p)
  | .eq x y, _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.eq _ _) _ ↔ _
    rw [eqTruth,value_at h he,value_at h he,h.toOrbitSplit.injective.eq_iff]
    rfl
  | .mem x (.var i), _, _, he => by
    rw [Language.translate,action_at h he]
    rfl
  | .mem x (.name p), _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.pull _ _) _ ↔ _
    rw [plugTruth,value_at h he]
    exact exact_output v p (he.num _)
  | .bot, e, _, _ => by
    rw [Language.translate]
    exact iff_of_false (fail_at (tags_valid h) e) id
  | .meet p q, _, _, he => by
    rw [Language.translate]
    change Truth h (Cell.meet _ _) _ ↔ _
    rw [meetTruth,exact_output v p he,exact_output v q he]
    rfl
  | .imp p q, _, _, he => by
    rw [Language.translate]
    change Truth h (arrow _ _) _ ↔ _
    rw [arrowTruth,exact_output v p he,exact_output v q he]
    rfl
  | .all .num p, _, _, he => by
    rw [Language.translate]
    change Truth h (bound ((stream a).guard a) _) _ ↔ _
    rw [all_at,Power.eval]
    exact forall_congr' fun n => exact_output v p (he.num n)
  | .all .sets p, _, _, he => by
    rw [Language.translate]
    change Truth h (bound (trivialQ U) _) _ ↔ _
    rw [setTruth,Power.eval]
    constructor
    · intro allS t
      obtain ⟨x,hx⟩ := v t
      rw [← hx]
      exact (exact_output v p (he.set x)).mp (allS x)
    exact fun allS x => (exact_output v p (he.set x)).mpr (allS _)


theorem entails_open (v : Represents a op) {Γ : Ctx} (p : Pred Γ) (ρ : Env Γ)
    (u : LocalData.Entails h ((sorts a op).env Γ) ((L).translate p)) :
    Power.eval ρ p := by
  induction Γ with
  | nil =>
    let e := DataTerms.value .bottom
    have d : Assigns a op e ρ := ⟨(fun i => nomatch i),(fun i => nomatch i)⟩
    exact (exact_output h v p d).mp (u e (Finite.unit_at (tags_valid h) e))
  | cons s Γ ih =>
    let τ : Env Γ := fun i => ρ (.there i)
    have e : @Power.push _ _ τ (ρ .here) = @ρ := by
      funext t i
      cases i <;> rfl
    rw [← e]
    have l : Logic (LocalData.Entails h) := rebase_logic (Finite.model (tags_valid h))
      (term a a.z) (term a a.s) (term a a.fold)
    have g := l.generalizeBound (p := (sorts a op).env Γ) (g := (sorts a op).guard s)
        (q := (L).translate p) u
    exact ih (.all s p) τ (by rw [Language.translate]; exact g) (ρ .here)

end Loop

end Hstar.Observation.Completion.Reflection
