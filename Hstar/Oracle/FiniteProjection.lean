module

public import Hstar.Oracle.BitStreams
public import Hstar.Oracle.StreamWitness
public import Hstar.Oracle.EquationReflection
import Hstar.Oracle.CompletedOrder

/-! # An existential equation that cannot be eliminated

A finite program detects infinitely many true bits by guarded comparison.
A single separating witness detects the complementary property. No pair
of completed programs can eliminate that witness by ordinary comparison.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open PartrecCompiler (num)
open Generation (box box_at)
open Kernel (project)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "V" => embed (Algebra.denote Term.closure)

/-- Return identity on a true bit and bottom on a false bit. -/
def positive := comp (app box BOT) (app box I)

/-- Close the positive test under precomposition by successor. -/
def future := comp (app V (Orbit.shift R)) (app B positive)

theorem future_at {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) (n : ℕ) :
    app (app future x) (embed (num n)) ≠ BOT ↔ ∃ m, n ≤ m ∧ s m = true := by
  have step (i : ℕ) : app R (embed (num (n + i))) = embed (num (n + (i + 1))) := by
    rw [app_embed]
    rfl
  have e : app future x = Orbit.search R (comp positive x) := comp_apply _ _ _
  have orbit := Orbit.search_at R (comp positive x) (fun i => embed (num (n + i))) step
  rw [Nat.add_zero] at orbit
  rw [e, orbit]
  have cell (i) : app (comp positive x) (embed (num (n + i))) =
      if s (n+i) then I else BOT := by
    rw [comp_apply, hx _, positive, comp_apply, box_at, box_at, bit_at]
  constructor
  · intro h
    by_contra hn
    refine h (le_antisymm (iSup_le fun i => ?_) (embed_bot_le _))
    rw [cell, ite_eq_right (show s (n+i) ≠ true from fun he =>
      hn ⟨_, Nat.le_add_right _ _, he⟩)]
  rintro ⟨m,hm,hb⟩ he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  have le := (le_iSup (fun j => app (comp positive x) (embed (num (n+j)))) i).trans_eq he
  rw [cell, ite_eq_left hb] at le
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm le (embed_bot_le _)))

def allTails := app K (app project TOP)
def positiveTails := comp project future

theorem recurring_iff {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) :
    s ∈ recurring ↔ app allTails x ≤ app positiveTails x := by
  rw [allTails, positiveTails, k_apply, comp_apply, all_live]
  exact forall_congr' fun n => (future_at hx n).symm

def finiteLeft := Reflection.probe allTails positiveTails
def finiteRight := app K (pair TOP BOT)

theorem finite_iff {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) :
    s ∈ recurringᶜ ↔ ∃ y, app finiteLeft (pair x y) = app finiteRight (pair x y) := by
  simp only [Set.mem_compl_iff, recurring_iff hx, finiteLeft, finiteRight, k_apply,
    Reflection.not_le_iff]

theorem finite_solvable : Solvable bit recurringᶜ := ⟨finiteLeft, finiteRight, fun _ _ => finite_iff⟩

private theorem spell (b : Behavior) : ∃ t : Term, embed (Algebra.denote t) = embed b := by
  obtain ⟨t,e⟩ := Behavior.exists_term b
  exact ⟨t,congrArg embed e⟩

theorem finite_programs :
    (∃ t : Term, embed (Algebra.denote t) = finiteLeft) ∧
    (∃ t : Term, embed (Algebra.denote t) = finiteRight) := by
  simp only [finiteLeft, finiteRight, Reflection.probe, Shallow.Basis.push,
    Shallow.Basis.hd, Shallow.Basis.tl, Shallow.Basis.concrete, pair, allTails,
    positiveTails, project, future, positive, Orbit.shift, box, comp, app_embed]
  exact ⟨spell _, spell _⟩

theorem projection_strict :
    Solvable bit recurringᶜ ∧ ¬ Expresses bit recurringᶜ :=
  ⟨finite_solvable, finite_not_expresses⟩

end Hstar.Observation.Completion.StreamOrder
