module

public import Hstar.Oracle.LoopCollect
import Hstar.Oracle.LoopInvariant
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.OrbitEvaluation

/-! # Open assignments for set parameters interpreted by fixed points
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open LocalData (tags tags_valid Syntax Truth evaluate)
open Reflection.Finite Sequent DataTerms
open Shallow.Basis (concrete push_at hd_pair tl_pair bin_at)
variable {a : Alphabet} {op : Term} (h : a.OrbitValid)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "ev" => Finite.run (tags_valid h)
local notation "sat" => Finite.Sat (tags_valid h)
local notation "Z" => value a.z
local notation "N" => value a.s
local notation "M" => value a.k
local notation "X" => Generation.run (value a.z) (value a.s)

open Power (Ctx Env Var)
open LocalData (evaluateTerm evaluateProj evaluateBin eqTruth)
open Shallow
local notation "G" => Enumerated.language Z N (Splits.fold M)
local notation "L" => Sorts.lang (sorts a op)

structure Assigns (a : Alphabet) (op : Term) (e : Completion) {Γ : Ctx} (ρ : Env Γ) : Prop where
  numbers : ∀ i : Var Γ .num,
    app (proj (Enumerated.language (value a.z) (value a.s) (Splits.fold (value a.k))) i) e =
      Generation.run (value a.z) (value a.s) (ρ i)
  sets : ∀ i : Var Γ .sets,
    extent a op (app (proj (Enumerated.language (value a.z) (value a.s)
      (Splits.fold (value a.k))) i) e) = ρ i

variable {Γ : Ctx} {e : Completion} {ρ : Env Γ}

theorem Assigns.num (he : Assigns a op e ρ) (n : ℕ) :
    Assigns a op (pair (X n) e) (Power.push (s := .num) ρ n) := by
  constructor
  · intro i
    cases i with
    | here => exact hd_pair _ _
    | there i =>
      change app (comp (proj G i) concrete.tl) (pair _ _) = _
      rw [comp_apply,tl_pair]
      exact he.numbers i
  intro i
  cases i with
  | there i =>
    change extent _ _ (app (comp (proj G i) concrete.tl) (pair _ _)) = _
    rw [comp_apply,tl_pair]
    exact he.sets i

theorem Assigns.set (he : Assigns a op e ρ) (p : Completion) :
    Assigns a op (pair p e) (Power.push (s := .sets) ρ (extent a op p)) := by
  constructor
  · intro i
    cases i with
    | there i =>
      change app (comp (proj G i) concrete.tl) (pair _ _) = _
      rw [comp_apply,tl_pair]
      exact he.numbers i
  intro i
  cases i with
  | here =>
    change extent _ _ (app concrete.hd (pair _ _)) = _
    rw [hd_pair]
    rfl
  | there i =>
    change extent _ _ (app (comp (proj G i) concrete.tl) (pair _ _)) = _
    rw [comp_apply,tl_pair]
    exact he.sets i

theorem value_at (he : Assigns a op e ρ) (x : Power.Term Γ .num) :
    app (evaluate h (transNum (basis (Syntax a)) x)) e = X (Power.eval ρ x) := by
  rw [evaluateTerm]
  exact h.toOrbitSplit.eval_by (ρ := ρ) he.numbers x

theorem action_at (he : Assigns a op e ρ) (x : Power.Term Γ .num) (i : Var Γ .sets) :
    Truth h ((L).mem (transNum (basis (Syntax a)) x) (proj (basis (Syntax a)) i)) e ↔
      ρ i (Power.eval ρ x) := by
  let b := basis (Syntax a)
  change Truth h (Cell.eq (b.bin (LocalData.term a op) (transNum b x) (proj b i)) (proj b i)) _ ↔ _
  rw [eqTruth,evaluateBin,bin_at,value_at h he,evaluateProj]
  exact Iff.of_eq (congrFun (he.sets i) _)

theorem all_at (p : Cell (Syntax a)) (e : Completion) :
    Truth h (bound ((stream a).guard a) p) e ↔ ∀ n, Truth h p (pair (X n) e) := by
  have b := bound_at (tags_valid h) ((stream a).guard a) p e
  refine ⟨fun u n => b.mp u _ ((guard_at h _).mpr ⟨n,rfl⟩),fun u => b.mpr ?_⟩
  intro x hx
  obtain ⟨n,rfl⟩ := (guard_at h _).mp hx
  exact u n

end Loop

end Hstar.Observation.Completion.Reflection
