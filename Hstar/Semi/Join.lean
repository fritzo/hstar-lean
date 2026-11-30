module

public import Hstar.Semi.Candidate

/-!
# Join preservation for the independent SEMI candidate

The generated retractions preserve binary joins. This property passes to
their aggregate conjugation action and then to its corrected closure V.
It supplies the finite-join part of the Böhm-tree separation argument.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open scoped Algebra

def PreservesJoin (f : Behavior) : Prop :=
  ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y

theorem identity_preservesJoin : PreservesJoin (Algebra.denote .identity) := by
  intro x y
  rw [identity_apply, identity_apply, identity_apply]

theorem bot_preservesJoin : PreservesJoin ⊥ := by
  intro x y
  rw [bot_apply, bot_apply, bot_apply, sup_idem]

theorem top_preservesJoin : PreservesJoin ⊤ := by
  intro x y
  rw [top_apply, top_apply, top_apply, sup_idem]

theorem k_preservesJoin : PreservesJoin (Algebra.denote .k) := by
  intro x y
  apply ext
  intro z
  rw [k_apply, sup_app, k_apply, k_apply]

theorem comp_preservesJoin {f g : Behavior} (hf : PreservesJoin f) (hg : PreservesJoin g) :
    PreservesJoin (Algebra.comp f g) := by
  intro x y
  rw [comp_apply, comp_apply, comp_apply, hg, hf]

theorem post_preservesJoin {f : Behavior} (hf : PreservesJoin f) :
    PreservesJoin (app (Algebra.denote .b) f) := by
  intro g h
  apply ext
  intro x
  change app (Algebra.comp f (g ⊔ h)) x = app (Algebra.comp f g ⊔ Algebra.comp f h) x
  rw [comp_apply, sup_app, hf, sup_app, comp_apply, comp_apply]

theorem pre_preservesJoin (f : Behavior) : PreservesJoin (app (Algebra.denote .cb) f) := by
  intro g h
  apply Algebra.ext
  intro x
  change (Algebra.denote .cb : Behavior) ⬝ f ⬝ (g ⊔ h) ⬝ x =
    (Algebra.denote .cb ⬝ f ⬝ g ⊔ Algebra.denote .cb ⬝ f ⬝ h) ⬝ x
  simp only [Algebra.cb_apply, OrderedAlgebra.sup_app]

theorem copy_preservesJoin : PreservesJoin (Algebra.denote .w) := by
  intro f g
  apply Algebra.ext
  intro x
  change (Algebra.denote .w : Behavior) ⬝ (f ⊔ g) ⬝ x =
    (Algebra.denote .w ⬝ f ⊔ Algebra.denote .w ⬝ g) ⬝ x
  simp only [Algebra.w_apply, OrderedAlgebra.sup_app]

theorem exchange_preservesJoin : PreservesJoin (Algebra.denote .c) := by
  intro f g
  apply Algebra.ext
  intro x
  apply Algebra.ext
  intro y
  change (Algebra.denote .c : Behavior) ⬝ (f ⊔ g) ⬝ x ⬝ y =
    (Algebra.denote .c ⬝ f ⊔ Algebra.denote .c ⬝ g) ⬝ x ⬝ y
  simp only [Algebra.c_apply, OrderedAlgebra.sup_app]

theorem joinArgs_preservesJoin : PreservesJoin (Algebra.denote .joinArgs) := by
  intro f g
  apply Algebra.ext
  intro x
  apply Algebra.ext
  intro y
  change (Algebra.denote .joinArgs : Behavior) ⬝ (f ⊔ g) ⬝ x ⬝ y =
    (Algebra.denote .joinArgs ⬝ f ⊔ Algebra.denote .joinArgs ⬝ g) ⬝ x ⬝ y
  simp only [Algebra.joinArgs_apply, OrderedAlgebra.sup_app]

theorem lower_preservesJoin : PreservesJoin lower := by
  intro x y
  rw [lower_apply, sup_app, lower_apply, lower_apply]

theorem push_preservesJoin : PreservesJoin push := by
  intro x y
  rw [push_apply, sup_app, push_apply, push_apply]

theorem pull_preservesJoin : PreservesJoin pull := by
  intro x y
  rw [pull_apply, pull_apply, pull_apply, k_preservesJoin]
  exact ((sup_sup_sup_comm (app (Algebra.denote .k) x) div (app (Algebra.denote .k) y) div).trans
    (congrArg (fun z => (app (Algebra.denote .k) x ⊔ app (Algebra.denote .k) y) ⊔ z)
      (sup_idem div))).symm

theorem closure_preservesJoin {a : Behavior} (ha : PreservesJoin a) :
    PreservesJoin (closure a) := by
  intro x y
  apply le_antisymm
  · apply closure_le a (sup_le_sup (le_closure a x) (le_closure a y))
    rw [ha]
    exact sup_le_sup (map_closure_le a x) (map_closure_le a y)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem div_preservesJoin : PreservesJoin div := closure_preservesJoin k_preservesJoin

theorem pairSeeds_preservesJoin {p : PairData} (hp : p ∈ pairSeeds) :
    PreservesJoin p.1 ∧ PreservesJoin p.2 := by
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨identity_preservesJoin, identity_preservesJoin⟩
  · change PreservesJoin (Algebra.denote .bottom) ∧ PreservesJoin (Algebra.denote .top)
    rw [denote_bottom, denote_top]
    exact ⟨bot_preservesJoin, top_preservesJoin⟩
  · change PreservesJoin (Algebra.denote .div) ∧ PreservesJoin (Algebra.denote .bottom)
    rw [denote_div, denote_bottom]
    exact ⟨div_preservesJoin, bot_preservesJoin⟩
  · exact ⟨copy_preservesJoin, joinArgs_preservesJoin⟩
  · exact ⟨exchange_preservesJoin, exchange_preservesJoin⟩
  · exact ⟨lower_preservesJoin, k_preservesJoin⟩
  · exact ⟨push_preservesJoin, pull_preservesJoin⟩

theorem GeneratedPair.preservesJoin {p : PairData} (hp : GeneratedPair p) :
    PreservesJoin p.1 ∧ PreservesJoin p.2 := by
  induction hp with
  | seed hp => exact pairSeeds_preservesJoin hp
  | post _ ih => exact ⟨post_preservesJoin ih.1, post_preservesJoin ih.2⟩
  | pre => exact ⟨pre_preservesJoin _, pre_preservesJoin _⟩
  | comp _ _ ih ih' => exact ⟨comp_preservesJoin ih.1 ih'.1, comp_preservesJoin ih'.2 ih.2⟩

theorem conjugation_join {r t : Behavior} (hr : PreservesJoin r) (f g : Behavior) :
    Algebra.comp r (Algebra.comp (f ⊔ g) t) =
      Algebra.comp r (Algebra.comp f t) ⊔ Algebra.comp r (Algebra.comp g t) := by
  apply ext
  intro x
  rw [comp_apply, comp_apply, sup_app, hr, sup_app,
    comp_apply, comp_apply, comp_apply, comp_apply]

theorem semiStep_preservesJoin : PreservesJoin semiStep := by
  intro f g
  apply le_antisymm
  · apply (semiStep_le_iff _ _).mpr
    intro p hp
    rw [conjugation_join hp.preservesJoin.1]
    exact sup_le_sup (hp.conjugation_le f) (hp.conjugation_le g)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem semiCandidate_preservesJoin : PreservesJoin semiCandidate :=
  closure_preservesJoin semiStep_preservesJoin

theorem semiCandidate_join (f g : Behavior) :
    app semiCandidate (f ⊔ g) = app semiCandidate f ⊔ app semiCandidate g :=
  semiCandidate_preservesJoin f g

end Hstar.Observation.Behavior
