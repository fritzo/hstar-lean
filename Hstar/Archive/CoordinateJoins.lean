module

public import Hstar.ArgumentMasks
public import Hstar.Bohm.NaryEta
import Hstar.AdjointPairs
import Hstar.Bohm.RenamedSpineMeet
import Hstar.Eta.Projections
import Hstar.NormalReadback
import Hstar.Pair.Approximation
import Hstar.Semi
import Mathlib.Data.List.Forall2

/-!
# Joint reconstruction of identity and finite coordinate maps

The coordinate map may duplicate or omit inputs. A shared admissible
section lies below the BOT mask retaining exactly the fixed coordinates.
Its paired TOP mask is generated and covers the entire joined pair.
-/

@[expose] public section

namespace Hstar

def mapInputs {n : Nat} (σ : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.snoc (fun i => (σ i).castSucc) (Fin.last n)

theorem mapInputs_env {n : Nat} (σ : Fin n → Fin n)
    (env : Fin n → Observation.Behavior) (f : Observation.Behavior) :
    (fun i : Fin (n + 1) => (Fin.snoc env f : Fin (n + 1) → Observation.Behavior) (mapInputs σ i)) =
      (Fin.snoc (fun i => env (σ i)) f : Fin (n + 1) → Observation.Behavior) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [mapInputs, Fin.snoc_last]
  · simp only [mapInputs, Fin.snoc_castSucc]

def Bohm.etaMapped (b : Bohm 0) (n : Nat) (σ : Fin n → Fin n) : Bohm 0 :=
  ((b.etaBody (n + 1)).rename (mapInputs σ)).bindAll

namespace Observation.Behavior

def CoordinateAction (n : Nat) (σ : Fin n → Fin n) (r : Behavior) : Prop :=
  ∀ (f : Behavior) (env : Fin n → Behavior),
    applyList (app r f) (List.ofFn env).reverse =
      applyList f (List.ofFn (fun i => env (σ i))).reverse

theorem denote_etaMapped (b : Bohm 0) (n : Nat) (σ : Fin n → Fin n)
    (r : Behavior) (hact : CoordinateAction n σ r) :
    (b.etaMapped n σ).denote Fin.elim0 = Algebra.comp r (b.denote Fin.elim0) := by
  apply ext
  intro f
  apply le_antisymm
  all_goals
    apply le_of_applyList_fin n
    intro env
    have hh := Bohm.denote_bindAll ((b.etaBody (n + 1)).rename (mapInputs σ)) (Fin.snoc env f)
    rw [reverse_ofFn_snoc, applyList, Bohm.denote_rename, mapInputs_env,
      Bohm.denote_etaBody, reverse_ofFn_snoc, applyList] at hh
    rw [Bohm.etaMapped, hh, comp_apply, hact]

private theorem etaPending_diagonal (n : Nat) (σ : Fin n → Fin n)
    (env : Fin n → Behavior) (f : Behavior) :
    ((etaPending n).map (fun i => (i, i))).map
        (renamedSpineValue (mapInputs σ) (Fin.snoc env f)) =
      (List.ofFn (maskValues (fun i => decide (σ i = i)) ⊥ env)).reverse := by
  simp only [etaPending, List.map_reverse, List.map_ofFn, Function.comp_def]
  congr 2
  funext i
  simp only [renamedSpineValue, mapInputs, Fin.snoc_castSucc, Fin.castSucc_inj,
    maskValues, decide_eq_true_eq]

theorem bohm_coordinate_bound (n : Nat) (σ : Fin n → Fin n) (r : Behavior)
    (hact : CoordinateAction n σ r) (b : Bohm 0)
    (hi : b.denote Fin.elim0 ≤ Algebra.denote .identity)
    (hr : Algebra.Admissible r (b.denote Fin.elim0)) :
    b.denote Fin.elim0 ≤ argumentMask n (fun i => decide (σ i = i)) .bottom := by
  let body := b.etaBody (n + 1)
  have h₁ : etaCompare body.weight body (Fin.last n) (etaPending n) = true := by
    have hh := (identityCompare_iff (body.weight + n + 1) body.bindAll
      (by rw [Bohm.bindAll_weight]; omega)).mpr
      (by change (b.etaNary (n + 1)).denote Fin.elim0 ≤ _; rw [Bohm.denote_etaNary]; exact hi)
    rwa [identityCompare_bindAll] at hh
  have h₂ : etaCompare body.weight (body.rename (mapInputs σ)) (Fin.last n) (etaPending n) = true := by
    have hw : (b.etaMapped n σ).weight ≤ body.weight + n + 1 := by
      rw [Bohm.etaMapped, Bohm.bindAll_weight, Bohm.weight_rename]
      change body.weight + (n + 1) ≤ body.weight + n + 1
      omega
    have hh := (identityCompare_iff (body.weight + n + 1) (b.etaMapped n σ) hw).mpr (by
      rw [denote_etaMapped b n σ r hact]
      exact hr)
    rwa [Bohm.etaMapped, identityCompare_bindAll] at hh
  let ps := (etaPending n).map (fun i => (i, i))
  have hps₁ : ps.map Prod.fst = etaPending n := by
    simp only [ps, List.map_map, Function.comp_def, List.map_id']
  have hps₂ : ps.map Prod.snd = etaPending n := by
    simp only [ps, List.map_map, Function.comp_def, List.map_id']
  have hc₁ : etaCompare body.weight body (Fin.last n) (ps.map Prod.fst) = true := by
    rwa [hps₁]
  have hc₂ : etaCompare body.weight (body.rename (mapInputs σ))
      (mapInputs σ (Fin.last n)) (ps.map Prod.snd) = true := by
    simpa only [hps₂, mapInputs, Fin.snoc_last] using h₂
  apply Algebra.le_of_app_le
  intro f
  apply le_of_applyList_fin n
  intro env
  have hh := etaCompare_renamed_spine_meet body.weight body (mapInputs σ) (Fin.last n) ps hc₁ hc₂
    (Fin.snoc env f)
  rw [Bohm.denote_etaBody, reverse_ofFn_snoc, applyList, Fin.snoc_last,
    etaPending_diagonal] at hh
  change applyList (app (b.denote Fin.elim0) f) (List.ofFn env).reverse ≤
    applyList (app (argumentMask n (fun i => decide (σ i = i)) .bottom) f) (List.ofFn env).reverse
  rw [argumentMask_apply, denote_bottom]
  exact hh

/-- Density retains both admissibility constraints through one finite tree. -/
theorem coordinate_section_bound (n : Nat) (σ : Fin n → Fin n) (r s : Behavior)
    (hact : CoordinateAction n σ r) (hi : s ≤ Algebra.denote .identity)
    (hr : Algebra.Admissible r s) :
    s ≤ argumentMask n (fun i => decide (σ i = i)) .bottom := by
  apply le_of_bohm_bounds
  intro b hb
  exact bohm_coordinate_bound n σ r hact b (hb.trans hi)
    ((Algebra.comp_mono le_rfl hb).trans hr)

theorem identity_le_argumentMask_top (n : Nat) (keep : Fin n → Bool) :
    (Algebra.denote .identity : Behavior) ≤ argumentMask n keep .top := by
  apply Algebra.le_of_app_le
  intro f
  apply le_of_applyList_fin n
  intro env
  change applyList (app (Algebra.denote .identity) f) (List.ofFn env).reverse ≤
    applyList (app (argumentMask n keep .top) f) (List.ofFn env).reverse
  rw [identity_apply, argumentMask_apply, denote_top]
  apply applyList_mono₂ le_rfl
  apply List.rel_reverse
  apply rel_ofFn
  intro i
  cases hk : keep i <;>
    simp only [maskValues, hk, Bool.false_eq_true, ite_false, ite_true]
  · exact _root_.le_top
  · exact le_rfl

theorem coordinate_le_argumentMask_top (n : Nat) (σ : Fin n → Fin n) (r : Behavior)
    (hact : CoordinateAction n σ r) :
    r ≤ argumentMask n (fun i => decide (σ i = i)) .top := by
  apply Algebra.le_of_app_le
  intro f
  apply le_of_applyList_fin n
  intro env
  change applyList (app r f) (List.ofFn env).reverse ≤
    applyList (app (argumentMask n (fun i => decide (σ i = i)) .top) f) (List.ofFn env).reverse
  rw [hact, argumentMask_apply, denote_top]
  apply applyList_mono₂ le_rfl
  apply List.rel_reverse
  apply rel_ofFn
  intro i
  by_cases hi : σ i = i
  · simp only [maskValues, hi, decide_true, ite_true]
    exact le_rfl
  · simp only [maskValues, hi, decide_false, Bool.false_eq_true, ite_false]
    exact _root_.le_top

/-- A single generated adjunction covers both branches with their shared section. -/
theorem admissible_identity_coordinate_join_le_extended (n : Nat) (σ : Fin n → Fin n)
    (r s : Behavior) (hact : CoordinateAction n σ r)
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ r) s) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ r) s ≤ extendedPairs := by
  obtain ⟨hi, hr⟩ := (Algebra.admissible_sup_left _ _ _).mp h
  have hi' : s ≤ Algebra.denote .identity := by
    simpa only [Algebra.Admissible, Algebra.identity_comp] using hi
  have hs := coordinate_section_bound n σ r s hact hi' hr
  have hret := sup_le (identity_le_argumentMask_top n (fun i => decide (σ i = i)))
    (coordinate_le_argumentMask_top n σ r hact)
  exact (pair_mono hret hs).trans (argumentMask_extended n (fun i => decide (σ i = i))).le_extendedPairs

end Observation.Behavior
end Hstar
