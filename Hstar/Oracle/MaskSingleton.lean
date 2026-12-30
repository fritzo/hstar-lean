module

public import Hstar.Oracle.MaskRays
public import Hstar.Oracle.MaskBoolean
import Hstar.Oracle.MaskCenter
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.MaskShift

/-! # A two-equation domain test for singletons
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "J" => embed (Algebra.denote Term.j)
namespace MaskStream
open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

def number (i : ℕ) := region {i}

def rayTerm (f : Term) := (Term.closure ▹ f) ◆ f
def fill := Term.j ▹ floorTerm
def othersTerm := fill ◆ (Term.j ▹ rayTerm putR ▹ rayTerm readR)
def seed := fill ▹ zero
def next := fill ◆ putR
def previous := fill ◆ readR

theorem filled (p : Completion) : app (value fill) p = floor ⊔ p := by
  rw [fill,value_app,floor_exact]
  exact j_apply ..

theorem ray_at (f : Term) (x : Completion) :
    app (value (rayTerm f)) x = ray (value f) x := by
  rw [rayTerm,value_comp,comp_apply,value_app]
  rfl

theorem others_exact (p : Completion) : app (value othersTerm) p = others p := by
  rw [othersTerm,value_comp,comp_apply,filled,value_app,value_app,
    show value .j = J from rfl,j_apply,sup_app,ray_at,ray_at]
  rfl

theorem seed_at : value seed = number 0 := by
  rw [seed,value_app,filled,zero,value_app,number,singleton_region]
  rfl

theorem next_at_number (i : ℕ) : app (value next) (number i) = number (i+1) := by
  rw [next,value_comp,comp_apply,filled,number,shift_region,Set.image_singleton]
  rfl

theorem previous_at (i : ℕ) : app (value previous) (number (i+1)) = number i := by
  rw [previous,value_comp,comp_apply,filled,number,tail_region]
  apply congrArg region
  ext j
  exact Nat.succ_injective.eq_iff

theorem different_iff {s : Set ℕ} : different s = sᶜ ↔ ∃ i, s = {i} := by
  constructor
  · intro h
    have a : s.Nonempty := by
      by_contra hn
      have u : 0 ∈ sᶜ := fun e => hn ⟨0,e⟩
      rw [← h] at u
      obtain ⟨k,e,_⟩ := u
      exact hn ⟨k,e⟩
    obtain ⟨i,hi⟩ := a
    refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => ?_⟩⟩
    by_contra u
    have w : i ∈ different s := ⟨j,hj,u⟩
    rw [h] at w
    exact w hi
  rintro ⟨i,rfl⟩
  ext j
  simp only [different,Set.mem_ofPred_eq,Set.mem_singleton_iff,exists_eq_left,
    Set.mem_compl_iff]
  exact ne_comm

theorem number_order (i j : ℕ) : number i ≤ number j ↔ i = j := by
  rw [number,number,region_order,Set.singleton_subset_iff,Set.mem_singleton_iff]

theorem number_mem (i : ℕ) (s : Set ℕ) : number i ≤ region s ↔ i ∈ s := by
  rw [number,region_order,Set.singleton_subset_iff]

theorem number_exact (p : Completion) :
    p ⊔ app (value othersTerm) p = value allTerm ∧ comp p (app (value othersTerm) p) = value floorTerm ↔
      ∃! i, p = number i := by
  rw [complement_exact,others_exact]
  constructor
  · rintro ⟨s,⟨rfl,w⟩,_⟩
    rw [others_at] at w
    obtain ⟨i,rfl⟩ := different_iff.mp (region_injective w)
    exact ⟨i,rfl,fun j u => ((number_order i j).mp u.le).symm⟩
  rintro ⟨i,rfl,_⟩
  rw [number,others_at,different_iff.mpr (show ∃ j, ({i} : Set ℕ) = {j} from ⟨i,rfl⟩)]
  exact center.mp (complement _)

end MaskStream

end Hstar.Observation.Completion
