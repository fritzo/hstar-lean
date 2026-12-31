module

public import Hstar.Oracle.VectorLiterals

/-! # An exponential upper bound on distinct raw application subterms for any Boolean vector row -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "S" => Term.s

open Reflection.Work.Action (parts base overhead free comp_cost app_cost)

theorem tree_cost {lib : Finset Term} (a : fixedParts ⊆ lib) (n : ℕ) (v : List Bool → Term)
    (h : ∀ l, parts (v l) ⊆ lib) : overhead lib (tree n v) + 7 ≤ 8 * 2 ^ n := by
  have b : base ⊆ lib := by
    intro t j
    apply a
    simp only [fixedParts, Finset.mem_union]
    exact .inl (.inl (.inl (.inl j)))
  have r := free (lib := lib) (t := rest) (fun _ j => a (Finset.mem_union_right _ j))
  have z : parts (S ▹ head) ⊆ lib := by
    intro t j
    exact a (Finset.mem_union_left _ (Finset.mem_union_right _ j))
  have s0 := free z
  have s1 := free (lib := lib) (t := S) (by simp [parts])
  induction n generalizing v with
  | zero =>
    rw [tree]
    have k := app_cost lib K (v [])
    rw [free (h []), free (lib := lib) (t := K) (by simp [parts])] at k
    simp only [pow_zero]
    omega
  | succ n ih =>
    let x := tree n (fun l => v (true :: l))
    let y := tree n (fun l => v (false :: l))
    have p : overhead lib x + 7 ≤ 8 * 2 ^ n := ih _ (fun _ => h _)
    have q : overhead lib y + 7 ≤ 8 * 2 ^ n := ih _ (fun _ => h _)
    have px := comp_cost b x rest
    have qy := comp_cost b y rest
    have i := app_cost lib (S ▹ head) (x ◆ rest)
    have j := app_cost lib S (S ▹ head ▹ (x ◆ rest))
    have k := app_cost lib (S ▹ (S ▹ head ▹ (x ◆ rest))) (y ◆ rest)
    rw [pow_succ]
    change overhead lib (S ▹ (S ▹ head ▹ (x ◆ rest)) ▹ (y ◆ rest)) + 7 ≤ _
    omega

theorem part_cost (lib : Finset Term) (t : Term) :
    (parts t).card ≤ overhead lib t + lib.card := by
  have h : parts t ⊆ (parts t \ lib) ∪ lib := by
    intro x i
    by_cases k : x ∈ lib
    · exact Finset.mem_union_right _ k
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨i,k⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le ..)

theorem upper {n : ℕ} (F : Vector Bool n → Vector Bool n) :
    (parts (compile F)).card + 9 ≤ fixedParts.card + 10 * 2 ^ n := by
  have h := part_cost (library n) (compile F)
  have i := tree_cost (fixed_sub n) n (result F) (result_sub F)
  have j := library_card n
  unfold compile at h ⊢
  omega

end Hstar.Observation.Completion.ScottData.LeanVec
