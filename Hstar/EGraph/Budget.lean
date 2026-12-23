module

public import Hstar.EGraph.Checkpoint
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Optimal storage under separate rule and scan budgets

Exhaustive reference search for small libraries. Charge each scan by the
number of rule and assignment pairs. Checkpoint extraction is common to
all alternatives and priced separately.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

open Compression

def scan (u : Finset Term) (rs : Library) := (theory rs).card * u.card ^ 3

def rounds (u : Finset Term) (rs : Library) (work : Nat) :=
  min (u.card ^ 2) (work / scan u rs)

def served (u : Finset Term) (rs : Library) (work : Nat) :=
  checkpoint u rs (rounds u rs work)

variable {u : Finset Term} {rs lib : Library} {w : Table} {work t : Nat}

theorem affordable (u : Finset Term) (rs : Library) (work : Nat) :
    rounds u rs work * scan u rs ≤ work :=
  (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

theorem capped (h : t * scan u rs ≤ work) :
    min (u.card ^ 2) t ≤ rounds u rs work := by
  by_cases hu : u.card = 0
  · simp [rounds, hu]
  have hp : 0 < (theory rs).card := Finset.card_pos.mpr ⟨reflRule, by simp [theory]⟩
  have hs : 0 < scan u rs := Nat.mul_pos hp (pow_pos (Nat.pos_of_ne_zero hu) _)
  exact min_le_min_left _ ((Nat.le_div_iff_mul_le hs).mpr h)

theorem best_round (names : Nat) (hw : Covered w u) (h : t * scan u rs ≤ work) :
    nodes names w (served u rs work) ≤ nodes names w (checkpoint u rs t) := by
  refine (checkpoint_mono names hw (Finset.Subset.refl _) (Finset.Subset.refl _) (capped h)).trans ?_
  rcases le_total (u.card ^ 2) t with ht | ht
  · rw [min_eq_left ht, checkpoint_final u rs le_rfl, checkpoint_final u rs ht]
  · rw [min_eq_right ht]

structure Problem where
  names : Nat
  terms : Finset Term
  workload : Table
  covered : Covered workload terms
  library : Library
  price : Rule → Nat

namespace Problem

variable (P : Problem)

def candidates (bits : Nat) := P.library.powerset.filter fun s => cost P.price s ≤ bits

def counts (bits work : Nat) := (P.candidates bits).image fun s =>
  nodes P.names P.workload (served P.terms s work)

theorem nonempty (bits work : Nat) : (P.counts bits work).Nonempty := by
  apply Finset.Nonempty.image
  exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp [cost]⟩⟩

def best (bits work : Nat) := (P.counts bits work).min' (P.nonempty bits work)

theorem attained (bits work : Nat) :
    ∃ s ⊆ P.library, cost P.price s ≤ bits ∧ ∃ t : Nat, t * scan P.terms s ≤ work ∧
      nodes P.names P.workload (checkpoint P.terms s t) = P.best bits work := by
  have hm : P.best bits work ∈ P.counts bits work := Finset.min'_mem _ _
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hm
  obtain ⟨hl, hc⟩ := Finset.mem_filter.mp hs
  exact ⟨s, Finset.mem_powerset.mp hl, hc, _, affordable _ _ _, he⟩

theorem best_le {bits : Nat} (hl : rs ⊆ P.library) (hc : cost P.price rs ≤ bits)
    (ht : t * scan P.terms rs ≤ work) :
    P.best bits work ≤ nodes P.names P.workload (checkpoint P.terms rs t) := by
  refine le_trans ?_ (best_round _ P.covered ht)
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨rs, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hl, hc⟩, rfl⟩)

theorem antitone {b₁ b₂ t₁ t₂ : Nat} (hb : b₁ ≤ b₂) (ht : t₁ ≤ t₂) :
    P.best b₂ t₂ ≤ P.best b₁ t₁ := by
  obtain ⟨s, hs, hc, n, hn, he⟩ := P.attained b₁ t₁
  exact (P.best_le hs (hc.trans hb) (hn.trans ht)).trans he.le

theorem reaches (bits work : Nat) :
    10 * P.best bits work ≤ 11 * optimal P.names P.workload ↔
      ∃ s ⊆ P.library, cost P.price s ≤ bits ∧ ∃ t : Nat, t * scan P.terms s ≤ work ∧
        10 * nodes P.names P.workload (checkpoint P.terms s t) ≤
          11 * optimal P.names P.workload := by
  constructor
  · intro h
    obtain ⟨s, hs, hc, t, ht, he⟩ := P.attained bits work
    exact ⟨s, hs, hc, t, ht, he.symm ▸ h⟩
  · rintro ⟨s, hs, hc, t, ht, h⟩
    exact (Nat.mul_le_mul_left _ (P.best_le hs hc ht)).trans h

theorem semantic_lower (sound : ∀ r ∈ P.library, r.Sound) (bits work : Nat) :
    optimal P.names P.workload ≤ P.best bits work := by
  classical
  obtain ⟨s, hs, _, t, _, he⟩ := P.attained bits work
  rw [← he]
  exact nodes_le P.covered _ _ (checkpoint_sound (fun r hr => sound r (hs hr)) t)

theorem eventual (bits work : Nat)
    (large : P.terms.card ^ 2 * scan P.terms P.library ≤ work) :
    10 * P.best bits work ≤ 11 * optimal P.names P.workload ↔
      ∃ s ⊆ P.library, cost P.price s ≤ bits ∧ Fits P.names P.terms P.workload s := by
  rw [reaches]
  constructor
  · rintro ⟨s, hs, hc, t, _, h⟩
    exact ⟨s, hs, hc, (Nat.mul_le_mul_left 10 (checkpoint_bound _ P.covered s t)).trans h⟩
  · rintro ⟨s, hs, hc, h⟩
    have hsub : theory s ⊆ theory P.library :=
      Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hs)
    have ht := Nat.mul_le_mul_left (P.terms.card ^ 2)
      (Nat.mul_le_mul_right (P.terms.card ^ 3) (Finset.card_le_card hsub))
    exact ⟨s, hs, hc, P.terms.card ^ 2, ht.trans large, by rw [checkpoint_final _ _ le_rfl]; exact h⟩

end Problem
end Hstar.EGraph.Horn
