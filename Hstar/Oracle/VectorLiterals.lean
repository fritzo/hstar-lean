module

public import Hstar.Oracle.VectorTable
public import Hstar.Oracle.ActionFootprint

/-! # A common library of Boolean literals with all suffixes shared -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "S" => Term.s
local notation "R" => (Term.app Term.k Term.identity)

open Reflection.Work.Action (parts base)
open Discovery.Cantor (letter)

def fixedParts := base ∪ parts (cons ▹ K) ∪ parts (cons ▹ R) ∪ parts (S ▹ head) ∪ parts rest

def layer : ℕ → Finset Term
  | 0 => {K}
  | n+1 => (layer n).image (Term.app (cons ▹ K)) ∪ (layer n).image (Term.app (cons ▹ R))

def library : ℕ → Finset Term
  | 0 => fixedParts
  | n+1 => library n ∪ layer (n+1)

theorem layer_card (n : ℕ) : (layer n).card ≤ 2 ^ n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, pow_succ, Nat.mul_two]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans ih)
      (Finset.card_image_le.trans ih))

theorem library_card (n : ℕ) :
    (library n).card + 2 ≤ fixedParts.card + 2 * 2 ^ n := by
  induction n with
  | zero => simp [library]
  | succ n ih =>
    rw [library]
    have e := Finset.card_union_le (library n) (layer (n+1))
    have f := layer_card (n+1)
    rw [pow_succ] at f ⊢
    omega

theorem library_mono : Monotone library := by
  apply monotone_nat_of_le_succ
  intro i
  rw [library]
  exact Finset.subset_union_left

theorem fixed_sub (n : ℕ) : fixedParts ⊆ library n := library_mono (Nat.zero_le n)

theorem layer_mem (l : List Bool) : literal l ∈ layer l.length := by
  induction l with
  | nil => simp [literal,layer]
  | cons a l ih =>
    rw [List.length_cons,layer,literal]
    cases a
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ih)

theorem literal_sub (l : List Bool) : parts (literal l) ⊆ library l.length := by
  induction l with
  | nil => simp [literal,parts]
  | cons a l ih =>
    have h : parts (cons ▹ letter a) ⊆ fixedParts := by
      intro t j
      simp only [fixedParts, Finset.mem_union]
      cases a
      · exact .inl (.inl (.inr j))
      exact .inl (.inl (.inl (.inr j)))
    intro t i
    rw [literal, parts] at i
    rcases Finset.mem_insert.mp i with rfl | i
    · rw [List.length_cons,library]
      exact Finset.mem_union_right _ (layer_mem (a :: l))
    rcases Finset.mem_union.mp i with j | j
    · exact fixed_sub _ (h j)
    exact library_mono (by simp : l.length ≤ (a :: l).length) (ih j)

theorem result_sub {n : ℕ} (F : Vector Bool n → Vector Bool n) (l : List Bool) :
    parts (result F l) ⊆ library n := by
  unfold result
  split
  · simpa only [Vector.length_toList] using literal_sub (F ⟨l.toArray,by simp_all⟩).toList
  simp [parts]

end Hstar.Observation.Completion.ScottData.LeanVec
