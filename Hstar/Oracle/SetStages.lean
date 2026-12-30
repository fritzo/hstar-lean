module

public import Hstar.Oracle.SetPowerObject
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SetPower

/-! # The power set orbit and the tree quotient enumerate the same sets
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion

open Generation DataPrograms DataTerms
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} (A : DataPrograms α) (i : α)

/-- A semantic index for the successive finite stages. -/
def stage : ℕ → Universe A
  | 0 => obj (empty A i)
  | n+1 => (power i (stage n)).choose

theorem stage_zero : members (stage A i 0) = ∅ := members_empty _ _

theorem stage_succ (n : ℕ) (x : Universe A) :
    x ∈ members (stage A i (n+1)) ↔ members x ⊆ members (stage A i n) := by
  have e : members (stage A i (n+1)) = {z | members z ⊆ members (stage A i n)} :=
    (power i _).choose_spec
  rw [e]
  rfl

theorem stage_mono : Monotone (fun n => members (stage A i n)) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    change members (stage A i 0) ⊆ _
    rw [stage_zero]
    exact Set.empty_subset _
  | succ n ih =>
    intro x h
    exact (stage_succ A i _ _).mpr (((stage_succ A i _ _).mp h).trans ih)

theorem not_self (x : Universe A) : x ∉ members x := by
  apply foundation (P := fun z => z ∉ members z)
  exact fun z ih h => ih z h h

theorem stage_strict : StrictMono (fun n => members (stage A i n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := stage_mono A i (Nat.le_succ n)
  exact lt_of_le_not_ge h fun k => not_self A _ (k ((stage_succ _ _ _ _).mpr Set.Subset.rfl))

theorem stage_covers (x : Universe A) : ∃ n, x ∈ members (stage A i n) := by
  obtain ⟨t,rfl⟩ := onto A x
  induction t using Insertion.induction with
  | e a =>
    refine ⟨1,(stage_succ _ _ 0 _).mpr ?_⟩
    rw [members_empty]
    exact Set.empty_subset _
  | a x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    let k := max m n
    have u : obj x ∈ members (stage A i k) := stage_mono A i (le_max_left _ _) hm
    have v : obj y ∈ members (stage A i (k+1)) :=
      stage_mono A i ((le_max_right m n).trans (Nat.le_succ _)) hn
    refine ⟨k+1,(stage_succ _ _ k _).mpr ?_⟩
    rw [members_add]
    exact Set.insert_subset u ((stage_succ _ _ _ _).mp v)

def start := app (present A) (empty A i).val

theorem run_stage (n : ℕ) :
    run (start A i) (powerObject A) n = (sets A).point (stage A i n) := by
  induction n with
  | zero => exact present_at _
  | succ n ih =>
    rw [run,ih]
    exact powerObject_at _ _ (power i _).choose_spec

theorem stages_enum :
    comp (orbit (start A i) (powerObject A)) (app C (out A)) = (sets A).enum := by
  apply ext_app
  intro p
  rw [comp_apply,orbit_at,(sets A).enumerate]
  simp only [run_stage,tran_apply]
  apply le_antisymm
  · apply iSup_le
    intro n
    exact (elements_le (stage A i n) _ _).mpr fun x _ => le_iSup_of_le x le_rfl
  apply iSup_le
  intro x
  obtain ⟨n,h⟩ := stage_covers A i x
  exact le_iSup_of_le n (elements_mem _ p h)

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def stagesTerm (d : DataTerms) (z : Term) :=
  let a := d.trees.collapse equalTerm ▹ (Term.inl ▹ z)
  ((Term.c ▹ Term.identity ▹ a) ◆ (Term.closure ▹ shift (powerTerm d))) ◆
    (Term.c ▹ outTerm d)

theorem value_stages {d : DataTerms} {z : Term} (h : d.Spells A) (e : value z = A.point i) :
    value (stagesTerm d z) = (sets A).enum := by
  rw [← stages_enum A i]
  simp only [stagesTerm,shift,value_app,value_comp,e,value_present h,value_power h,value_out h]
  rfl

end Hstar.Observation.Completion.Insertion
