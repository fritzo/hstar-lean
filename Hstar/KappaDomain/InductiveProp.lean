module

public import Hstar.KappaDomain.Separated
import Hstar.KappaDomain.Scott

/-!
# Inductive predicates with flat Boolean answers

A monotone operator on subsets of a small separated index set specifies
positive rules. Recursion propagates evidence for truth. A closed set
excluding an index certifies falsity independently of the recursive input.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

variable {K : KappaCard.{u}} {A : Set K.Dom}

/-- The positive observations of a possibly partial predicate. -/
def positives (K : KappaCard.{u}) (A : Set K.Dom) : K.Dom →o Set A where
  toFun p := {a | K.witKAtom ∈ K.app p a.val}
  monotone' := fun _ _ h a ha => K.app_mono_left a.val h ha

/-- Any monotone use of the positive observations is continuous for small A. -/
theorem cont_positives (hc : #A < K.κ) {g : Set A → K.Dom} (hg : Monotone g) :
    K.IsKappaCont (fun x => g (K.positives A x)) := by
  intro x b
  constructor
  · intro hb
    have test (a : A) : K.Detect x (fun y => a ∈ K.positives A x → a ∈ K.positives A y) := by
      by_cases ha : a ∈ K.positives A x
      · obtain ⟨w, hw, h⟩ := (K.isKappaCont_app_left a.val x K.witKAtom).mp ha
        exact ⟨w, hw, fun _ hy _ => K.app_mono_left a.val hy h⟩
      · exact ⟨K.emptySmall, Set.empty_subset _, fun _ _ h => (ha h).elim⟩
    obtain ⟨w, hw, h⟩ := detect_all hc test
    exact ⟨w, hw, hg (fun a ha => h _ (Set.Subset.refl _) a ha) hb⟩
  · rintro ⟨w, hw, hb⟩
    exact hg ((K.positives A).monotone hw) hb

variable (hA : K.IsKappaSep A) (F : Set A →o Set A)

open Classical in
/-- Positive and negative evidence are accumulated independently. -/
noncomputable def evidence (S : Set A) : K.Dom :=
  K.extFun hA fun x =>
    if h : x ∈ A then
      (if (⟨x, h⟩ : A) ∈ S then K.combK else ∅) ∪
      (if ∃ T : Set A, F T ⊆ T ∧ (⟨x, h⟩ : A) ∉ T then K.combF else ∅)
    else ∅

open Classical in
lemma app_evidence (S : Set A) (a : A) :
    K.app (evidence hA F S) a.val =
      (if a ∈ S then K.combK else ∅) ∪
      (if ∃ T : Set A, F T ⊆ T ∧ a ∉ T then K.combF else ∅) := by
  rw [evidence, K.app_extFun _ _ a.property, dite_eq_left a.property]

lemma positives_evidence (S : Set A) : K.positives A (evidence hA F S) = S := by
  ext a
  change K.witKAtom ∈ K.app _ a.val ↔ _
  rw [app_evidence]
  split_ifs <;> simp_all [K.witKAtom_mem_combK, K.witKAtom_not_mem_combF]

lemma evidence_mono : Monotone (evidence hA F) := by
  intro S T h
  unfold evidence extFun
  apply K.lam_mono
  intro x
  apply Set.iUnion_mono
  intro a
  split
  · simp only [dite_eq_left a.property]
    refine Set.union_subset_union ?_ (Set.Subset.refl _)
    by_cases ha : a ∈ S
    · simp [ha, show a ∈ T from h ha]
    · simp [ha]
  · exact Set.Subset.refl _

/-- One step of a positive inductive definition, with negative certificates. -/
noncomputable def inductiveStep : K.Dom :=
  K.lam fun p => evidence hA F (F (K.positives A p))

lemma app_inductiveStep (hc : #A < K.κ) (p : K.Dom) :
    K.app (inductiveStep hA F) p = evidence hA F (F (K.positives A p)) :=
  K.app_lam (cont_positives hc ((evidence_mono hA F).comp F.monotone)) p

/-- Curry's Y computes exactly the evidence for the least rule-closed set. -/
theorem inductive_eq_lfp (hc : #A < K.κ) :
    K.app K.combY (inductiveStep hA F) = evidence hA F F.lfp := by
  let p := K.app K.combY (inductiveStep hA F)
  have hp : evidence hA F (F (K.positives A p)) = p :=
    (app_inductiveStep hA F hc p).symm.trans (K.app_combY_fix _)
  apply le_antisymm
  · apply K.app_combY_le_of_prefix
    rw [app_inductiveStep hA F hc, positives_evidence, F.map_lfp]
  · have h : F (K.positives A p) = K.positives A p := by
      exact (positives_evidence hA F _).symm.trans (congrArg (K.positives A) hp)
    rw [h] at hp
    exact ((evidence_mono hA F) (F.lfp_le h.le)).trans_eq hp

open Classical in
/-- A total Boolean answer even for cyclic rules with no derivation. -/
theorem app_inductive (hc : #A < K.κ) (a : A) :
    K.app (K.app K.combY (inductiveStep hA F)) a.val =
      if a ∈ F.lfp then K.combK else K.combF := by
  rw [inductive_eq_lfp hA F hc, app_evidence]
  by_cases h : a ∈ F.lfp
  · have hn : ¬ ∃ T : Set A, F T ⊆ T ∧ a ∉ T := by
      rintro ⟨T, ht, hn⟩
      exact hn (F.lfp_le ht h)
    simp [h, hn]
  · have hn : ∃ T : Set A, F T ⊆ T ∧ a ∉ T := ⟨_, F.map_lfp.le, h⟩
    simp [h, hn]

end Hstar.KappaDomain.KappaCard
