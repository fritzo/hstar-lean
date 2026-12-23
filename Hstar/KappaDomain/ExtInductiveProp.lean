module

public import Hstar.KappaDomain.ExtSeparated

/-!
# Inductive predicates in the retract

Observe a positive answer by applying the selector to the greatest and
least graphs. Closed countermodels supply the negative evidence.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

local notation "TOP" => Top.top

variable {K : KappaCard.{u}} {A : Set K.ExtDomain}

def observeE (K : KappaCard.{u}) (a p : K.ExtDomain) :=
  K.appE (K.appE (K.appE p a) TOP) ⊥

def positivesE (K : KappaCard.{u}) (A : Set K.ExtDomain) : K.ExtDomain →o Set A where
  toFun p := {a | K.baseZero ∈ (K.observeE a.val p).val}
  monotone' := fun _ _ h a ha =>
    K.app_mono_left _ (K.app_mono_left _ (K.app_mono_left a.val.val h)) ha

theorem cont_positivesE (hc : #A < K.κ) {g : Set A → K.ExtDomain} (hg : Monotone g) :
    K.IsKappaContE (fun x => g (K.positivesE A x)) := by
  intro x b
  have hop (a : A) : K.IsKappaContE (K.observeE a.val) :=
    K.contE_app (K.contE_app (K.contE_left a.val) (K.contE_const TOP)) (K.contE_const ⊥)
  constructor
  · intro hb
    have test (a : A) : K.Detect x
        (fun y => a ∈ K.positivesE A (K.toExt x) → a ∈ K.positivesE A (K.toExt y)) := by
      by_cases ha : a ∈ K.positivesE A (K.toExt x)
      · obtain ⟨w, hw, h⟩ := (hop a x K.baseZero).mp ha
        exact ⟨w, hw, fun _ hy _ => IsKappaCont.mono (hop a) hy h⟩
      · exact ⟨K.emptySmall, Set.empty_subset _, fun _ _ h => (ha h).elim⟩
    obtain ⟨w, hw, h⟩ := detect_all hc test
    exact ⟨w, hw, hg (fun a ha => h _ (Set.Subset.refl _) a ha) hb⟩
  · rintro ⟨w, hw, hb⟩
    exact hg ((K.positivesE A).monotone (K.app_mono_right _ hw)) hb

variable (hA : K.IsKappaSepE A) (F : Set A →o Set A)

open Classical in
noncomputable def evidenceE (S : Set A) : K.ExtDomain :=
  K.extFunE hA fun x =>
    if h : x ∈ A then
      (if (⟨x, h⟩ : A) ∈ S then K.combK_E else ⊥) ⊔
      (if ∃ T : Set A, F T ⊆ T ∧ (⟨x, h⟩ : A) ∉ T then K.combF_E else ⊥)
    else ⊥

open Classical in
lemma appE_evidenceE (S : Set A) (a : A) :
    K.appE (evidenceE hA F S) a.val =
      (if a ∈ S then K.combK_E else ⊥) ⊔
      (if ∃ T : Set A, F T ⊆ T ∧ a ∉ T then K.combF_E else ⊥) := by
  rw [evidenceE, K.appE_extFunE _ _ a.property, dite_eq_left a.property]

lemma positivesE_evidenceE (S : Set A) : K.positivesE A (evidenceE hA F S) = S := by
  ext a
  change K.baseZero ∈ (K.observeE a.val _).val ↔ _
  rw [observeE, appE_evidenceE]
  split_ifs <;> simp_all [K.appE_sup, K.appE_combK, K.appE_combF, K.appE_bot,
    K.val_botE, K.val_topE]

lemma extFunE_mono {f g : K.ExtDomain → K.ExtDomain} (h : ∀ x, f x ≤ g x) :
    K.extFunE hA f ≤ K.extFunE hA g := by
  apply K.app_mono_right K.extRetract
  unfold extFun
  apply K.lam_mono
  intro x
  apply Set.iUnion_mono
  intro a
  split
  · exact h _
  · exact Set.Subset.refl _

lemma evidenceE_mono : Monotone (evidenceE hA F) := by
  intro S T h
  apply extFunE_mono
  intro x
  split
  · rename_i hx
    refine sup_le_sup ?_ le_rfl
    by_cases ha : (⟨x, hx⟩ : A) ∈ S
    · simp [ha, show (⟨x, hx⟩ : A) ∈ T from h ha]
    · simp [ha]
  · exact le_rfl

noncomputable def inductiveStepE (hc : #A < K.κ) :=
  K.lamE (fun p => evidenceE hA F (F (K.positivesE A p)))
    (cont_positivesE hc ((evidenceE_mono hA F).comp F.monotone))

variable (hc : #A < K.κ)

lemma appE_inductiveStepE (p : K.ExtDomain) :
    K.appE (inductiveStepE hA F hc) p = evidenceE hA F (F (K.positivesE A p)) :=
  K.appE_lamE _ p

/-- Curry's Y computes exactly the evidence for the least rule-closed set. -/
theorem inductiveE_eq_lfp :
    K.appE K.combY_E (inductiveStepE hA F hc) = evidenceE hA F F.lfp := by
  let p := K.appE K.combY_E (inductiveStepE hA F hc)
  have hp : evidenceE hA F (F (K.positivesE A p)) = p :=
    (appE_inductiveStepE hA F hc p).symm.trans (K.appE_combY_fix _)
  apply le_antisymm
  · apply K.appE_combY_le
    rw [appE_inductiveStepE hA F hc, positivesE_evidenceE, F.map_lfp]
  · have h : F (K.positivesE A p) = K.positivesE A p := by
      exact (positivesE_evidenceE hA F _).symm.trans (congrArg (K.positivesE A) hp)
    rw [h] at hp
    exact ((evidenceE_mono hA F) (F.lfp_le h.le)).trans_eq hp

open Classical in
/-- A total Boolean answer even for cyclic rules with no derivation. -/
theorem appE_inductive (a : A) :
    K.appE (K.appE K.combY_E (inductiveStepE hA F hc)) a.val =
      if a ∈ F.lfp then K.combK_E else K.combF_E := by
  rw [inductiveE_eq_lfp hA F hc, appE_evidenceE]
  by_cases h : a ∈ F.lfp
  · have hn : ¬ ∃ T : Set A, F T ⊆ T ∧ a ∉ T := by
      rintro ⟨T, ht, hn⟩
      exact hn (F.lfp_le ht h)
    simp [h, hn]
  · have hn : ∃ T : Set A, F T ⊆ T ∧ a ∉ T := ⟨_, F.map_lfp.le, h⟩
    simp [h, hn]

end Hstar.KappaDomain.KappaCard
