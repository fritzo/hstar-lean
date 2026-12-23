module

public import Hstar.EGraph.Horn
import Hstar.Solvability

/-!
# Marginal savings from extensional equations on sparse application tables

One new equality removes at least one entry for each distinct old argument
class shared by the two functions. The old classes can already incorporate
other rules. No density assumption on the application table is needed.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

open Compression Pattern

variable {u v : Finset Term} {rs ss : Finset Rule} {w : Table} {f g : Term}

/-- Count only common arguments, with duplicates removed by the old class key. -/
theorem shared_savings {Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    (n : Nat) (hw : Covered w u) (old : Term → Y) (new : Term → Z)
    (coarser : ∀ a ∈ u, ∀ b ∈ u, old a = old b → new a = new b)
    (before : old f ≠ old g) (after : new f = new g)
    (args : Finset Term) (common : ∀ a ∈ args, (f, a) ∈ w ∧ (g, a) ∈ w) :
    nodes n w new + (args.image old).card ≤ nodes n w old := by
  let removed := {old g} ×ˢ args.image old
  let keep := w.filter fun p => Prod.map old old p ∉ removed
  have sub : keep ⊆ w := Finset.filter_subset _ _
  have he : w.image (Prod.map new new) ⊆ keep.image (Prod.map new new) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    by_cases h : Prod.map old old p ∈ removed
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h₂
      obtain ⟨hf, hg⟩ := common a ha
      have ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (hw hp)
      have ⟨hg₁, ha'⟩ := Finset.mem_product.mp (hw hg)
      refine Finset.mem_image.mpr ⟨(f, a), Finset.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩
      · exact fun h => before (Finset.mem_singleton.mp (Finset.mem_product.mp h).1)
      · exact Prod.ext (after.trans (coarser _ hg₁ _ hp₁ (Finset.mem_singleton.mp h₁).symm))
          (coarser _ ha' _ hp₂ he)
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, rfl⟩
  have hr : removed ⊆ w.image (Prod.map old old) := by
    rintro ⟨x₁, x₂⟩ h
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h₂
    exact Finset.mem_image.mpr
      ⟨(g, a), (common a ha).2, Prod.ext (Finset.mem_singleton.mp h₁).symm he⟩
  have hk : keep.image (Prod.map old old) ⊆ w.image (Prod.map old old) \ removed := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem _ (sub hp), (Finset.mem_filter.mp hp).2⟩
  have h₁ := Finset.card_le_card he
  have h₂ := nodes_le (n := n) (w := keep) (u := u) (Finset.Subset.trans sub hw) old new coarser
  have h₃ := Finset.card_le_card hk
  have h₄ := Finset.card_sdiff_add_card_eq_card hr
  have h₅ : removed.card = (args.image old).card := by simp [removed]
  unfold nodes at *
  omega

/-- Extensional expansion, λa. f a, written in the fixed vocabulary. -/
def expand (f : Term) : Term := .app (.app .s (.app .k f)) .identity

theorem expand_eq (f : Term) : denoteTerm (expand f) = denoteTerm f := by
  apply Algebra.ext
  intro a
  change Algebra.app (Algebra.app (Algebra.app CombinatoryAlgebra.s
    (Algebra.app CombinatoryAlgebra.k (denoteTerm f))) (Algebra.denote .identity)) a = _
  unfold Algebra.app
  rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
  exact congrArg (Algebra.app (denoteTerm f)) (Algebra.identity_apply a)

def etaPattern := app (app (.const .s) (app (.const .k) x)) (.const .identity)

def etaRules : Finset Rule := {⟨[], etaPattern, x⟩, ⟨[], x, etaPattern⟩}

theorem eta_sound : ∀ r ∈ etaRules, r.Sound := by
  intro r hr e _
  simp only [etaRules, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact (expand_eq e.1).le
  · exact (expand_eq e.1).ge

theorem eta_merge (hf : f ∈ u) (hg : expand f ∈ u) :
    row u (rs ∪ etaRules) f = row u (rs ∪ etaRules) (expand f) := by
  apply (row_eq hf hg).mpr
  have he : (f, f, f) ∈ assignments u := by simp [assignments, hf]
  constructor
  · exact infer (r := ⟨[], x, etaPattern⟩) (rs := theory (rs ∪ etaRules))
      (by simp [theory, etaRules]) he (by simp) (Finset.mem_product.mpr ⟨hf, hg⟩)
  · exact infer (r := ⟨[], etaPattern, x⟩) (rs := theory (rs ∪ etaRules))
      (by simp [theory, etaRules]) he (by simp) (Finset.mem_product.mpr ⟨hg, hf⟩)

/-- Savings over an arbitrary previous saturated theory. The only novelty
test is one comparison of old rows. -/
theorem eta_savings (n : Nat) (hw : Covered w u) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (args : Finset Term) (common : ∀ a ∈ args, (f, a) ∈ w ∧ (expand f, a) ∈ w) :
    nodes n w (row u (rs ∪ etaRules)) + (args.image (row u rs)).card ≤
      nodes n w (row u rs) := by
  apply shared_savings n hw _ _ _ before (eta_merge hf hg) args common
  have hd : db u rs ⊆ db u (rs ∪ etaRules) :=
    closure_mono (Finset.Subset.refl _) (Finset.insert_subset_insert _
      (Finset.insert_subset_insert _ Finset.subset_union_left))
  intro a ha b hb he
  obtain ⟨hab, hba⟩ := (row_eq ha hb).mp he
  exact (row_eq ha hb).mpr ⟨hd hab, hd hba⟩

end Hstar.EGraph.Horn
