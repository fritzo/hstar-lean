module

public import Hstar.Plotkin.Algebraic

/-!
# Typed SKJ elements are elements of Plotkin's model

The recursive retract onto flat codes has finite unfoldings that truncate by
depth, and lifting them to higher types realizes the finite projections of the
model. Because a
convergent observation of the fixed point uses a finite unfolding, every typed
TOP-free SKJ program denotes a continuous function.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior OmegaCompletePartialOrder Ty
open Hstar.Plotkin (idB id_app idB_ne_bot stepB stepB_apply)
open scoped Algebra

/-! ## The flat retract acts by truncation -/

/-- `r` acts on codes of flat terms as `g`. -/
def ActsAs (r : Behavior) (g : Part Term →𝒄 Part Term) : Prop :=
  ∀ d : Part Term, app r (termCode.val d) = termCode.val (g d)

theorem trunc_none (k : ℕ) : trunc k Part.none = Part.none := by
  apply Part.eq_none_iff.mpr
  intro v hv
  exact Part.notMem_none v (mem_truncFun.mp hv).1

theorem trunc_some (k : ℕ) (t : Term) :
    termCode.val (trunc k (Part.some t)) = if depth t < k then quote t else ⊥ := by
  by_cases h : depth t < k
  · have : trunc k (Part.some t) = Part.some t :=
      Part.eq_some_iff.mpr (mem_truncFun.mpr ⟨Part.mem_some t, h⟩)
    rw [this, termCode_some, ite_eq_left h]
  · have : trunc k (Part.some t) = Part.none := by
      apply Part.eq_none_iff.mpr
      intro v hv
      obtain ⟨hm, hlt⟩ := mem_truncFun.mp hv
      rw [Part.mem_some_iff.mp hm] at hlt
      exact h hlt
    rw [this, termCode_none, ite_eq_right h]

theorem unfold_actsAs (k : ℕ) : ActsAs (unfold flatStep k) (trunc k) := by
  intro d
  rcases Part.eq_none_or_eq_some d with rfl | ⟨t, rfl⟩
  · rw [trunc_none, termCode_none, unfold_flat_bot]
  · rw [termCode_some, unfold_flat, trunc_some]

theorem flatCode_actsAs : ActsAs flatCode ContinuousHom.id := by
  intro d
  rcases Part.eq_none_or_eq_some d with rfl | ⟨t, rfl⟩
  · change app flatCode (termCode.val Part.none) = termCode.val Part.none
    rw [termCode_none, flatCode_bot]
  · change app flatCode (termCode.val (Part.some t)) = termCode.val (Part.some t)
    rw [termCode_some, flatCode_quote]

/-! ## Lifting to higher types -/

/-- `\la lb r f y. lb r (f (la r y))`. -/
def liftArrowTerm : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (Expr.abstract (Expr.abstract
    (.app (.app (.var (some (some (some none)))) (.var (some (some none))))
      (.app (.var (some none))
        (.app (.app (.var (some (some (some (some none))))) (.var (some (some none))))
          (.var none)))))))))

/-- The lift of a map on numerals to each type. -/
def lift : Ty → Behavior
  | .o => app (Algebra.denote .k) idB
  | .iota => idB
  | .arr a b => app (app (Algebra.denote liftArrowTerm) (lift a)) (lift b)

theorem lift_arr_apply (a b : Ty) (r f y : Behavior) :
    app (app (app (lift (.arr a b)) r) f) y =
      app (app (lift b) r) (app f (app (app (lift a) r) y)) := by
  change (Algebra.denote liftArrowTerm : Behavior) ⬝ lift a ⬝ lift b ⬝ r ⬝ f ⬝ y = _
  simp only [liftArrowTerm, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval,
    Algebra.extend]
  rfl

theorem realizes_lift {r : Behavior} {g : Part Term →𝒄 Part Term} (hr : ActsAs r g) :
    ∀ (σ : Ty) {d : σ.dom} {u : Behavior}, Realizes σ d u →
      Realizes σ (pmap g σ d) (app (app (lift σ) r) u)
  | .o, d, u, hu => by
      change app (app (app (Algebra.denote .k) idB) r) u = boolCode.val d
      rw [k_apply, id_app]
      exact hu
  | .iota, d, u, hu => by
      change app (app idB r) u = termCode.val (g d)
      rw [id_app, show u = termCode.val d from hu]
      exact hr d
  | .arr a b, f, u, hu => fun p v hv => by
      rw [lift_arr_apply]
      exact realizes_lift hr b (hu _ _ (realizes_lift hr a hv))

/-! ## Identification with Plotkin's model (PL5b) -/

theorem exists_realizer_of_finite {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) :
    ∃ t, Realizes σ d t := by
  obtain ⟨t, _, ht, _⟩ := hasRealizer hd
  exact ⟨t, ht⟩

theorem rel_realizes : ∀ σ : Ty,
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → d ≤ e → Rel σ x y) ∧
    (∀ {x}, Rel σ x x → ∃ d, Realizes σ d x) ∧
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → Rel σ x y → d ≤ e)
  | .o => by
      refine ⟨fun hx hy h => ⟨_, _, hx, hy, h⟩, ?_, ?_⟩
      · rintro x ⟨d, _, hd, _, _⟩
        exact ⟨d, hd⟩
      · rintro d e x y hx hy ⟨d', e', hd, he, h⟩
        change x = boolCode.val d at hx
        change y = boolCode.val e at hy
        apply boolCode.val_le_iff.mp
        rw [← hx, ← hy, hd, he]
        exact boolCode.val_mono h
  | .iota => by
      refine ⟨fun hx hy h => ⟨_, _, hx, hy, h⟩, ?_, ?_⟩
      · rintro x ⟨d, _, hd, _, _⟩
        exact ⟨d, hd⟩
      · rintro d e x y hx hy ⟨d', e', hd, he, h⟩
        change x = termCode.val d at hx
        change y = termCode.val e at hy
        apply termCode.val_le_iff.mp
        rw [← hx, ← hy, hd, he]
        exact termCode.val_mono h
  | .arr a b => by
      obtain ⟨ia, ea, oa⟩ := rel_realizes a
      obtain ⟨ib, eb, ob⟩ := rel_realizes b
      have real (k : ℕ) (d : a.dom) : ∃ t, Realizes a (proj k a d) t :=
        exists_realizer_of_finite (finiteEl_proj k a d)
      choose T hT using real
      have rT (k : ℕ) (d : a.dom) : Rel a (T k d) (T k d) := ia (hT k d) (hT k d) le_rfl
      refine ⟨?_, ?_, ?_⟩
      · intro f g x y hx hy hfg u v huu hvv huv
        obtain ⟨p, hp⟩ := ea huu
        obtain ⟨q, hq⟩ := ea hvv
        have hpq : p ≤ q := oa hp hq huv
        exact ib (hx p u hp) (hy q v hq) ((ap_mono f hpq).trans (le_arr.mp hfg q))
      · intro x hx
        have value (k : ℕ) (d : a.dom) : ∃ r, Realizes b r (app x (T k d)) :=
          eb (hx _ _ (rT k d) (rT k d) (rT k d))
        choose φ hφ using value
        have φ_le {k m : ℕ} {d e : a.dom} (h : proj k a d ≤ proj m a e) : φ k d ≤ φ m e :=
          ob (hφ k d) (hφ m e) (hx _ _ (rT k d) (rT m e) (ia (hT k d) (hT m e) h))
        let chainAt (d : a.dom) : Chain b.dom :=
          ⟨fun k => φ k d, fun _ _ h => φ_le (proj_mono h a d)⟩
        let F : a.dom → b.dom := fun d => ωSup (chainAt d)
        have hF_mono : Monotone F := fun d e hde =>
          ωSup_le _ _ fun k => (φ_le ((proj k a).monotone hde)).trans (le_ωSup (chainAt e) k)
        have hF_cont : ∀ (c : Chain a.dom) (z : b.dom), (∀ i, F (c i) ≤ z) → F (ωSup c) ≤ z := by
          intro c z hz
          refine ωSup_le _ _ fun k => ?_
          obtain ⟨i, hi⟩ := compact_proj k a (ωSup c) c (proj_le k a _)
          have hle : proj k a (ωSup c) ≤ proj k a (c i) := by
            rw [← proj_idem k a (ωSup c)]
            exact (proj k a).monotone hi
          exact (φ_le hle).trans ((le_ωSup (chainAt (c i)) k).trans (hz i))
        refine ⟨mkC F hF_mono hF_cont, ?_⟩
        intro d u hu
        have huu : Rel a u u := ia hu hu le_rfl
        obtain ⟨r, hr⟩ := eb (hx u u huu huu huu)
        have hup : F d ≤ r := ωSup_le _ _ fun k =>
          ob (hφ k d) hr (hx _ _ (rT k d) huu (ia (hT k d) hu (proj_le k a d)))
        have hdown : r ≤ F d := by
          refine le_of_proj_le b fun j => ?_
          obtain ⟨_, cq, _, hcq⟩ := hasRealizer (finiteEl_proj j b r)
          have hqr : proj j b r ≤ r := proj_le j b r
          -- the retract of `u` realizes the same element
          have hu' : Realizes a d (app (app (lift a) flatCode) u) := by
            have := realizes_lift flatCode_actsAs a hu
            rwa [pmap_id] at this
          have hu'u : Rel a (app (app (lift a) flatCode) u) (app (app (lift a) flatCode) u) :=
            ia hu' hu' le_rfl
          obtain ⟨r', hr'⟩ := eb (hx _ _ hu'u hu'u hu'u)
          have hrr' : r ≤ r' := ob hr hr' (hx _ _ huu hu'u (ia hu hu' le_rfl))
          have hval : app cq (app x (app (app (lift a) flatCode) u)) = idB :=
            (hcq r' _ hr').1 (hqr.trans hrr')
          let G : Behavior := Algebra.comp cq (Algebra.comp x (stepB (lift a) u))
          have hG (w : Behavior) : app G w = app cq (app x (app (app (lift a) w) u)) := by
            simp only [G, Observation.Behavior.comp_apply, stepB_apply]
          -- a convergent observation of the retract uses a finite unfolding
          obtain ⟨k, hk⟩ : ∃ k, app G (unfold flatStep k) ≠ ⊥ := by
            by_contra hall
            have hle : app G flatCode ≤ ⊥ := (app_fixed_le_iff G flatStep ⊥).mpr fun n =>
              (not_not.mp fun hne => hall ⟨n, hne⟩).le
            rw [hG, hval] at hle
            exact idB_ne_bot (le_bot_iff.mp hle)
          have huk : Realizes a (proj k a d)
              (app (app (lift a) (unfold flatStep k)) u) :=
            realizes_lift (unfold_actsAs k) a hu
          have hukr : Rel a (app (app (lift a) (unfold flatStep k)) u)
              (app (app (lift a) (unfold flatStep k)) u) := ia huk huk le_rfl
          obtain ⟨s, hs⟩ := eb (hx _ _ hukr hukr hukr)
          have hsφ : s ≤ φ k d :=
            ob hs (hφ k d) (hx _ _ hukr (rT k d) (ia huk (hT k d) le_rfl))
          have hqs : proj j b r ≤ s := by
            by_contra hne
            exact hk (by rw [hG]; exact (hcq s _ hs).2 hne)
          exact hqs.trans (hsφ.trans (le_ωSup (chainAt d) k))
        change Realizes b (F d) (app x u)
        rw [le_antisymm hup hdown]
        exact hr
      · intro f g x y hx hy hxy
        refine le_arr.mpr fun p => ?_
        refine (ap_mono f (le_ωSup_approx a p)).trans (ap_ωSup_le f _ _ fun k => ?_)
        exact (ob (hx _ _ (hT k p)) (hy _ _ (hT k p))
          (hxy _ _ (rT k p) (rT k p) (rT k p))).trans (ap_mono g (proj_le k a p))

/-- PL5b: typed TOP-free SKJ elements modulo the logical order embed in
Plotkin's model, with every compact element in the image. -/
theorem model_embedding (σ : Ty) :
    (∀ d : σ.dom, Compact d → ∃ t : Term, Realizes σ d (Algebra.denote t)) ∧
    (∀ x, Rel σ x x ↔ ∃ d, Realizes σ d x) ∧
    (∀ x, Rel σ x x → ∃! d, Realizes σ d x) ∧
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → (Rel σ x y ↔ d ≤ e)) := by
  obtain ⟨i, e, o⟩ := rel_realizes σ
  refine ⟨fun d hd => finite_definability (finiteEl_iff_compact.mpr hd),
    fun x => ⟨e, fun ⟨d, hd⟩ => i hd hd le_rfl⟩, ?_, fun hx hy => ⟨o hx hy, i hx hy⟩⟩
  intro x hx
  obtain ⟨d, hd⟩ := e hx
  exact ⟨d, hd, fun d' hd' => le_antisymm (o hd' hd hx) (o hd hd' hx)⟩

end Hstar.PlotkinFlat
