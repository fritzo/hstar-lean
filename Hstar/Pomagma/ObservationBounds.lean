module

import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedTypes
import Mathlib.Data.Fintype.BigOperators
public import Hstar.Pomagma.Completed
public import Mathlib.Data.Set.Finite.Basic
import Hstar.Pomagma.CompletedClosureTable

/-! # Compositional output and observation bounds for lowering -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed.Lowering

open Observation Completion

local notation "P" => embed (Algebra.denote Term.intersection)
local notation "R" => embed (Algebra.denote Term.typeArrow)
local notation "TOP" => embed (Top.top : Behavior)

/-- A table entry may itself be a semantic predicate. Only the two
numeric bounds need to survive proof erasure. -/
structure Certified (c : Completion) (outputs tests : Nat) : Prop where
  finite : finiteClosure c
  size : finite.2.toFinset.card ≤ outputs
  order : ∃ (α : Type) (t : Finset α) (holds : Completion → α → Prop),
    t.card ≤ tests ∧ ∀ u ∈ Set.range (app c), ∀ v ∈ Set.range (app c),
      u ≤ v ↔ ∀ i ∈ t, holds v i → holds u i

namespace Certified

variable {c d : Completion} {k n l m : Nat}

private theorem nonTop (hc : finiteClosure c) (hs : hc.2.toFinset.card ≤ k) :
    ∃ ys : Finset Completion, ys.card ≤ k - 1 ∧ ∀ x, app c x = TOP ∨ app c x ∈ ys := by
  classical
  have ht : TOP ∈ hc.2.toFinset :=
    hc.2.mem_toFinset.mpr ⟨TOP, (le_embed_top _).antisymm (extensive hc.1 _)⟩
  refine ⟨hc.2.toFinset.erase TOP, ?_, fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
  · rw [Finset.card_erase_of_mem ht]
    omega
  · exact Finset.mem_erase.mpr ⟨hx, hc.2.mem_toFinset.mpr ⟨x, rfl⟩⟩

theorem of_size (hc : finiteClosure c) (hs : hc.2.toFinset.card ≤ k) :
    Certified c k (k - 1) := by
  obtain ⟨ys, hy, hr⟩ := nonTop hc hs
  refine ⟨hc, hs, Completion, ys, (· ≤ ·), hy, ?_⟩
  rintro u _ _ ⟨x, rfl⟩
  refine ⟨fun h _ _ he => h.trans he, fun h => ?_⟩
  rcases hr x with ht | ht
  · rw [ht]
    exact le_embed_top _
  exact h _ ht le_rfl

theorem restrict (hc : Certified c k n) (hd : isClosure d) (hle : c ≤ d) :
    Certified d k n := by
  have sub : Set.range (app d) ⊆ Set.range (app c) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨app d x, by rw [← Completion.comp_apply, absorb_right hd hc.finite.1 hle]⟩
  have hf := finiteClosure_of_le hc.finite hd hle
  obtain ⟨α, t, p, ht, hp⟩ := hc.order
  refine ⟨hf, le_trans (Finset.card_le_card ?_) hc.size, α, t, p, ht,
    fun u hu v hv => hp u (sub hu) v (sub hv)⟩
  exact fun _ hx => hc.finite.2.mem_toFinset.mpr (sub (hf.2.mem_toFinset.mp hx))

theorem meet (hc : Certified c k n) (f : Completion) : Certified (app (app P c) f) k n :=
  hc.restrict (finiteClosure_intersection hc.finite f).1 (by
    rw [intersection_apply]
    exact le_sup_left.trans (below_V _))

theorem curry (hc : Certified c k n) : Certified (app P c) (2 ^ (k - 1)) (k - 1) := by
  classical
  obtain ⟨ys, hy, hr⟩ := nonTop hc.finite hc.size
  refine ⟨finiteClosure_intersection_curried hc.finite,
    (curried_card hc.finite ys hr).trans (Nat.pow_le_pow_right (by decide) hy),
    Completion, ys, fun u z => app u z = z, hy, ?_⟩
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  rw [fixedTable_order hc.finite.1 (hc.meet f).finite.1 (hc.meet g).finite.1
    (by rw [intersection_apply]; exact le_sup_left.trans (below_V _)) ys hr]
  simp only [fixedTable, Finset.subset_iff, Finset.mem_filter]
  exact ⟨fun h _ h₁ h₂ => (h ⟨h₁, h₂⟩).2, fun h _ hx => ⟨hx.1, h _ hx.1 hx.2⟩⟩

private theorem arrowSize (hc : Certified c k n) (hd : Certified d l m) :
    (finiteClosure_arrow hc.finite hd.finite).2.toFinset.card ≤ l ^ k := by
  classical
  let xs := hc.finite.2.toFinset
  let ys := hd.finite.2.toFinset
  let fs := (finiteClosure_arrow hc.finite hd.finite).2.toFinset
  let tab : ↥fs → ↥xs → ↥ys := fun u x => ⟨app u.val x.val, by
    obtain ⟨f, hf⟩ := (finiteClosure_arrow hc.finite hd.finite).2.mem_toFinset.mp u.property
    rw [← hf, arrow_apply]
    exact hd.finite.2.mem_toFinset.mpr ⟨_, rfl⟩⟩
  have hinj : Function.Injective tab := by
    intro u v he
    obtain ⟨f, hf⟩ := (finiteClosure_arrow hc.finite hd.finite).2.mem_toFinset.mp u.property
    obtain ⟨g, hg⟩ := (finiteClosure_arrow hc.finite hd.finite).2.mem_toFinset.mp v.property
    apply Subtype.ext
    apply ext_app
    intro x
    have hx := congrArg (fun t => (t ⟨app c x, hc.finite.2.mem_toFinset.mpr ⟨x, rfl⟩⟩).val) he
    dsimp only [tab] at hx
    rw [← hf, ← hg] at hx ⊢
    simpa only [arrow_apply, idempotent hc.finite.1] using hx
  have bound := Fintype.card_le_of_injective tab hinj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at bound
  have pos : 0 < ys.card := Finset.card_pos.mpr ⟨_, hd.finite.2.mem_toFinset.mpr ⟨d, rfl⟩⟩
  exact bound.trans ((Nat.pow_le_pow_left hd.size _).trans
    (Nat.pow_le_pow_right (pos.trans_le hd.size) hc.size))

theorem arr (hc : Certified c k n) (hd : Certified d l m) :
    Certified (app (app R c) d) (l ^ k) (k * m) := by
  obtain ⟨α, t, p, ht, hp⟩ := hd.order
  let xs := hc.finite.2.toFinset
  refine ⟨finiteClosure_arrow hc.finite hd.finite, arrowSize hc hd, Completion × α,
    xs ×ˢ t, fun u q => p (app u q.1) q.2, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hc.size ht
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  simp only [arrow_apply]
  constructor
  · intro h q hq
    have he := app_mono h (le_refl q.1)
    rw [arrow_apply, arrow_apply] at he
    exact (hp _ ⟨_, rfl⟩ _ ⟨_, rfl⟩).mp he _ (Finset.mem_product.mp hq).2
  · intro h
    apply le_of_app_le
    intro x
    rw [arrow_apply, arrow_apply]
    apply (hp _ ⟨_, rfl⟩ _ ⟨_, rfl⟩).mpr
    intro i hi
    have he := h (app c x, i) (Finset.mem_product.mpr
      ⟨hc.finite.2.mem_toFinset.mpr ⟨x, rfl⟩, hi⟩)
    simpa only [idempotent hc.finite.1] using he

end Certified

end Hstar.Pomagma.Completed.Lowering
