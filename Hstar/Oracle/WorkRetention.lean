module

public import Hstar.Oracle.WorkChallenge
public import Mathlib.Data.Set.Countable
import Hstar.Oracle.LocalReflection

/-! # Exactly the closed witnesses needed for universal native laws
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Shallow.Basis (concrete hd_pair tl_pair)
open Formal (first second pointwise push)
open DataTerms (value value_app value_comp value_bot)
open Merge (value_first value_second value_top pair_at point_at)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Completion.embed (⊥ : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop}

/-- Agreement on the universal closure of every finite law. -/
def Accurate (M : Completion → Prop) := ∀ c : Law, c.validOn M → c.valid

/-- One witness for each solvable *closed* equation is sufficient. -/
def Retains (M : Completion → Prop) :=
  ∀ t : Term, Solution (fun _ => True) t → Solution M t

local notation "X" => Expr.var (0 : ℕ)
local notation "C" => Expr.const (α := ℕ)
local infixl:69 " ◇ " => Expr.app

def denial (t : Term) : Law :=
  ⟨[.eq (C first ◇ (C t ◇ X)) (C second ◇ (C t ◇ X))],.eq (C .bottom) (C .top)⟩

theorem denial_iff (M : Completion → Prop) (t : Term) :
    (denial t).validOn M ↔ ¬ Solution M t := by
  have e (σ : ℕ → Completion) :
      (denial t).inputs.Forall (Atom.meaning σ) ↔ Holds 0 (app (value t) (σ 0)) := by
    change app (value first) (app (value t) (σ 0)) = app (value second) (app (value t) (σ 0)) ↔ _
    rw [value_first,value_second]
    rfl
  have j (σ : ℕ → Completion) : ¬ (denial t).output.meaning σ := by
    change value .bottom ≠ value .top
    rw [value_bot,value_top]
    exact fun h => Behavior.bot_ne_top (embedding.injective h)
  exact ⟨fun h ⟨y,m,k⟩ => j _ (h (fun _ => y) (fun _ => m) ((e _).mpr k)),
    fun h σ m k => (h ⟨_,m 0,(e _).mp k⟩).elim⟩

theorem accurate_iff (m : ClosedPrograms M) : Accurate M ↔ Retains M := by
  constructor
  · intro h t i
    by_contra k
    exact (denial_iff _ t).mp ((denial t).all_iff.mpr (h _ ((denial_iff M t).mpr k))) i
  intro h a j
  apply a.all_iff.mp
  by_contra k
  exact (witness a m).mp (h _ ((witness a everywhere).mpr k)) j

theorem countable_test_set (f : ℕ → Completion) :
    ∃ s : Set Completion, s.Countable ∧ ClosedPrograms s ∧ (∀ i, s (f i)) ∧ Accurate s := by
  obtain ⟨s,b,m,e,h⟩ := small_reflecting f
  refine ⟨s,b,m,e,(accurate_iff m).mpr fun t i => ?_⟩
  obtain ⟨w,_,j⟩ := i
  exact (Reflection.accurate_iff m).mp h 0 (value t) (m.finite _) ⟨w,j⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
