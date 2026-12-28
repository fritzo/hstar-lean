module

public import Hstar.Oracle.CutTerms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.BoundPairs

/-! # Restricting paired quantification to canonical numerical names -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Raw

local notation "BOT" => embed (⊥ : Behavior)

/-- Return the join of all outputs at nonzero inputs. -/
def image (p : Raw) : Raw :=
  bind (neg (all (neg (le (var 1) (ren (up Nat.succ) p)))))

/-- Replace a representative by the largest value having the same numerical zeros. -/
def canonical : Raw := collect (ap (var 1) (var 0))

/-- Bind a canonical name and its strongest negative test together. -/
def pairs (f : Raw) := image ((f.shift.ap canonical.ann).ap canonical)

theorem run_image (p : Raw) (ρ : Store) :
    run ρ p.image = ⨆ x : {x : Completion // x ≠ BOT}, run (cons x.val ρ) p := by
  let b := all (neg (le (var 1) (ren (up Nat.succ) p)))
  have sat (y : Completion) : run (cons y ρ) b = BOT ↔
      ∀ x, x ≠ BOT → ¬ y ≤ run (cons x ρ) p := by
    have he (x) : cons x (cons y ρ) ∘ up Nat.succ = cons x ρ := by
      funext i; cases i <;> rfl
    simp only [b, all_iff, neg_iff, ne_eq, le_iff, run_ren, he, run, cons]
  change cut (fun y => run (cons y ρ) b.neg) = _
  apply le_antisymm
  · apply cut_le.mpr
    intro y hy
    rw [neg_iff, ne_eq, sat] at hy
    push Not at hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact le_iSup_of_le ⟨x,hx⟩ hxy
  · refine iSup_le fun x => le_iSup_of_le ⟨run (cons x.val ρ) p, ?_⟩ le_rfl
    rw [neg_iff, ne_eq, sat]
    exact fun h => h x.val x.property le_rfl

theorem run_canonical (x : Completion) (ρ : Store) :
    run (cons x ρ) canonical = name (reads x) := by
  rw [canonical, run_collect]
  rfl

theorem run_pairs (f : Raw) (ρ : Store) :
    run ρ f.pairs = ⨆ p : ℕ → Prop,
      app (app (run ρ f) (annihilator (name p))) (name p) := by
  rw [pairs, run_image]
  simp only [run, run_shift, run_ann, run_canonical]
  apply le_antisymm
  · exact iSup_le fun x => le_iSup_of_le (reads x.val) le_rfl
  · refine iSup_le fun p => le_iSup_of_le ⟨name p, name_ne p⟩ ?_
    have he : reads (name p) = p := funext fun n => propext (reads_name p n)
    rw [he]

theorem pairs_le (f : Raw) (ρ : Store) :
    run ρ f.pairs ≤ app (embed (Algebra.denote boundPairs)) (run ρ f) := by
  rw [run_pairs, boundPairs_apply]
  exact iSup_le fun p => le_iSup_of_le (name p) le_rfl

theorem pairs_inf (f : Raw) (ρ : Store) (g : (ℕ → Prop) → Completion)
    (h : ∀ p, app (app (run ρ f) (annihilator (name p))) (name p) = annihilator (g p)) :
    run ρ f.pairs = annihilator (⨅ p, g p) := by
  rw [run_pairs]
  simp only [h]
  apply le_antisymm
  · exact iSup_le fun p => le_annihilator_iff.mpr
      (annihilator_apply_of_le (iInf_le g p))
  apply le_of_app_le
  intro y
  rw [iSup_app_left]
  by_cases hy : y ≤ ⨅ p, g p
  · rw [annihilator_apply_of_le hy]
    exact embed_bot_le _
  rw [le_iInf_iff] at hy
  obtain ⟨p, hp⟩ := not_forall.mp hy
  exact (le_embed_top _).trans (le_iSup_of_le p (annihilator_apply_of_not_le hp).ge)

end Hstar.Observation.Completion.Cut.Raw
