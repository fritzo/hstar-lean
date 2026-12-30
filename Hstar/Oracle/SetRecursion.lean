module

public import Hstar.Oracle.EnumRecursion
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.SetElements

/-! # Unrestricted well-founded recursion over finite sets
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation DataPrograms DataTerms
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} {A : DataPrograms α}

def member := app C (Orbit.shift (Orbit.shift (comp scan equal)))

theorem member_signal (x y : Universe A) :
    Signals (app (app member ((sets A).point x)) ((sets A).point y)) (y ∈ members x) := by
  have t (i j : A.Nodes) (hi : obj i = y) (hj : obj j = x) :
      Signals (app (app scan (app equal i.val)) j.val) (y ∈ members x) := by
    subst y x
    apply (some_signal j (P := fun k => obj i = obj k) (fun k _ => equal_signal i k)).congr
    exact ⟨by rintro ⟨k,h,e⟩; exact (Matching.member_at _ _).mpr ⟨k,h,e.symm⟩,
      fun h => by
        obtain ⟨k,hk,e⟩ := (Matching.member_at _ _).mp h
        exact ⟨k,hk,e.symm⟩⟩
  rw [member,tran_apply,Orbit.shift_at]
  constructor
  · intro h
    apply point_const
    intro i hi
    rw [Orbit.shift_at,comp_apply]
    exact point_const _ fun j hj => (t i j hi hj).1 h
  intro h
  apply point_const
  intro i hi
  rw [Orbit.shift_at,comp_apply]
  exact point_const _ fun j hj => (t i j hi hj).2 h

theorem link_iff (x y : Universe A) : (sets A).link member x y ↔ y ∈ members x := by
  constructor
  · intro h
    by_contra k
    exact h ((member_signal x y).2 k)
  intro h n
  exact Plotkin.idB_ne_bot (embedding.injective (((member_signal _ _).1 h).symm.trans n))

theorem member_rows (x : Universe A) (p : Completion) :
    app (app ((sets A).rows member) p) ((sets A).point x) = app (elements x) p := by
  rw [rows_at]
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases h : y ∈ members x
    · rw [(member_signal _ _).1 h,identity_apply]
      exact elements_mem _ p h
    rw [(member_signal _ _).2 h,bot_apply]
    exact embed_bot_le _
  rw [elements_le]
  intro y h
  exact le_iSup_of_le y (by rw [(member_signal _ _).1 h,identity_apply])

theorem member_base (A : DataPrograms α) : (sets A).Clean member := by
  apply (clean_iff _ _).mpr
  intro x y
  rw [gate]
  by_cases h : y ∈ members x
  · rw [(member_signal _ _).1 h,identity_apply]
  rw [(member_signal _ _).2 h,bot_apply]

theorem member_recursion (A : DataPrograms α) : Seeded ((sets A).rows member) := by
  apply rows_seeded
  constructor
  apply foundation
  intro x ih
  exact Acc.intro x fun y h => ih y ((link_iff _ _).mp h)

/-- Only the enumeration of leaf labels occurs here. -/
def universeEnum (d : Completion) :=
  let t := Trees.enumerate d
  comp t (Orbit.shift (app C (DataEnum.scan t equal)))

theorem universe_data {d : Completion} (h : DataEnum d) : DataEnum (universeEnum d) := by
  obtain ⟨_,A,rfl⟩ := h
  exact ⟨_,sets A,rfl⟩

theorem universe_seeded {d : Completion} (h : DataEnum d) (f : Completion) :
    Seeded (DataEnum.body (universeEnum d) member f) := by
  obtain ⟨_,A,rfl⟩ := h
  exact DataEnum.seeded ⟨_,sets A,rfl⟩ (member_base A) (member_recursion A).unique f

def setMemberTerm := Term.app .c (shift (shift (.comp scanTerm equalTerm)))

theorem value_member : value setMemberTerm = member := by
  simp only [setMemberTerm,shift,value_app,value_comp,value_equal,value_scan]
  rfl

theorem value_universe {d : DataTerms} (h : d.Spells A) :
    value (d.trees.quotient equalTerm).enum = universeEnum A.enum :=
  (spells_sets h).enum

end Hstar.Observation.Completion.Insertion
