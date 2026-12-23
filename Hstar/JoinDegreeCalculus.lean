module

public import Hstar.JoinDegree
import Hstar.ObservationContinuity
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Calculus of finite join degrees

A degree bounds how many input alternatives suffice to violate a proposed
upper bound. Composition multiplies these bounds, and joining functions
takes their maximum.
-/

@[expose] public section

namespace Hstar.Observation.Behavior.JoinDegree

variable {k l : Nat} {f g : Behavior}

theorem mono (h : JoinDegree k f) (hkl : k ≤ l) : JoinDegree l f := by
  intro s z hn
  obtain ⟨t, ht, hc, he⟩ := h s z hn
  exact ⟨t, ht, hc.trans hkl, he⟩

theorem zero_iff : JoinDegree 0 f ↔ ∀ x, app f x = app f ⊥ := by
  constructor
  · intro h x
    apply le_antisymm _ (app_mono le_rfl _root_.bot_le)
    by_contra hn
    obtain ⟨t, _, hc, he⟩ := h {x} (app f ⊥) (by simpa using hn)
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at he
    simp at he
  · intro h s z hn
    exact ⟨∅, by simp, by simp, by simpa [h (s.sup id)] using hn⟩

theorem sup (hf : JoinDegree k f) (hg : JoinDegree l g) : JoinDegree (max k l) (f ⊔ g) := by
  intro s z hn
  simp only [sup_app, sup_le_iff] at hn ⊢
  by_cases h : app f (s.sup id) ≤ z
  · obtain ⟨t, ht, hc, he⟩ := hg s z (fun e => hn ⟨h, e⟩)
    exact ⟨t, ht, hc.trans (le_max_right _ _), fun e => he e.2⟩
  · obtain ⟨t, ht, hc, he⟩ := hf s z h
    exact ⟨t, ht, hc.trans (le_max_left _ _), fun e => he e.1⟩

/-- Keep original indices, including when several indices denote the same alternative. -/
theorem indexed (hf : JoinDegree k f) {ι : Type} (s : Finset ι) (v : ι → Behavior)
    (z : Behavior) (hn : ¬ app f (s.sup v) ≤ z) :
    ∃ t ⊆ s, t.card ≤ k ∧ ¬ app f (t.sup v) ≤ z := by
  classical
  obtain ⟨u, hu, hc, he⟩ := hf (s.image v) z (by simpa [Finset.sup_image] using hn)
  have pick (x : ↥u) : ∃ i ∈ s, v i = x.val := Finset.mem_image.mp (hu x.property)
  choose i hi hv using pick
  refine ⟨u.attach.image i, Finset.image_subset_iff.mpr (fun x _ => hi x),
    Finset.card_image_le.trans (by simpa using hc), ?_⟩
  intro h
  apply he
  refine (app_mono le_rfl (Finset.sup_le fun x hx => ?_)).trans h
  exact (hv ⟨x, hx⟩).ge.trans (Finset.le_sup
    (Finset.mem_image_of_mem i (Finset.mem_attach u ⟨x, hx⟩)))

/-- Reassemble the intermediate value from all small subfamilies, then
select a bounded number of these subfamilies and take their union. -/
theorem comp (hf : JoinDegree k f) (hg : JoinDegree l g) :
    JoinDegree (k * l) (Algebra.comp f g) := by
  classical
  intro s z hn
  rw [Behavior.comp_apply] at hn
  let small := s.powerset.filter fun t => t.card ≤ l
  let v := fun t : Finset Behavior => app g (t.sup id)
  have hl : app g (s.sup id) ≤ small.sup v := by
    by_contra h
    obtain ⟨t, ht, hc, he⟩ := hg _ _ h
    exact he (Finset.le_sup (f := v) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hc⟩))
  obtain ⟨u, hu, hc, he⟩ := hf.indexed small v z (fun h => hn ((app_mono le_rfl hl).trans h))
  refine ⟨u.biUnion id, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (hu ht)).1 h
  · exact (Finset.card_biUnion_le_card_mul u id l fun _ ht =>
      (Finset.mem_filter.mp (hu ht)).2).trans (Nat.mul_le_mul_right _ hc)
  · rw [Behavior.comp_apply]
    intro h
    apply he
    refine (app_mono le_rfl (Finset.sup_le fun t ht => app_mono le_rfl
      (Finset.sup_mono ?_))).trans h
    exact fun x hx => Finset.mem_biUnion.mpr ⟨t, ht, hx⟩

/-- Pointwise application. First choose the function alternatives using
additivity in function position. The resulting function must itself have a
degree bound before we can thin its argument. -/
theorem subs {d : Nat} (hf : JoinDegree k f) (hg : JoinDegree l g)
    (hd : ∀ y, JoinDegree d (app f y)) :
    JoinDegree (k + d * l) (app (app (Algebra.denote .s) f) g) := by
  classical
  intro s z hn
  have he (y : Behavior) : app (app (app (Algebra.denote .s) f) g) y =
      app (app f y) (app g y) := Algebra.s_apply f g y
  rw [he] at hn
  let arg := app g (s.sup id)
  have ha : PreservesJoin (evalAt arg) := by
    intro x y
    rw [evalAt_apply, evalAt_apply, evalAt_apply, sup_app]
  have hleft := ((joinDegree_one_iff _).mpr ha).comp hf
  rw [one_mul] at hleft
  obtain ⟨u, hu, hku, hne⟩ := hleft s z (by rwa [Behavior.comp_apply, evalAt_apply])
  rw [Behavior.comp_apply, evalAt_apply] at hne
  obtain ⟨v, hv, hlv, hbad⟩ := ((hd (u.sup id)).comp hg) s z (by rwa [Behavior.comp_apply])
  rw [Behavior.comp_apply] at hbad
  refine ⟨u ∪ v, Finset.union_subset hu hv,
    (Finset.card_union_le _ _).trans (Nat.add_le_add hku hlv), ?_⟩
  rw [he, Finset.sup_union]
  exact fun h => hbad ((app_mono (app_mono le_rfl le_sup_left)
    (app_mono le_rfl le_sup_right)).trans h)

/-- Saturation preserves degree one, including for non-strict maps. -/
theorem closure_one (h : JoinDegree 1 f) : JoinDegree 1 (closure f) := by
  apply (joinDegree_one_iff _).mpr
  intro x y
  apply le_antisymm _ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply closure_le f (sup_le_sup (le_closure _ _) (le_closure _ _))
  rw [(joinDegree_one_iff _).mp h]
  exact sup_le_sup (map_closure_le _ _) (map_closure_le _ _)

/-- A strict, surjective, additive input map preserves the exact degree.
Choose preimages independently for the original alternatives. -/
theorem comp_surjective_iff (hg : PreservesJoin g) (hb : app g ⊥ = ⊥)
    (hs : Function.Surjective (app g)) :
    JoinDegree k (Algebra.comp f g) ↔ JoinDegree k f := by
  classical
  constructor
  · intro h s z hn
    choose v hv using hs
    have he (t : Finset Behavior) : app (Algebra.comp f g) (t.sup v) = app f (t.sup id) := by
      rw [Behavior.comp_apply]
      congr 1
      induction t using Finset.induction_on with
      | empty => simpa using hb
      | insert x t _ ih => rw [Finset.sup_insert, Finset.sup_insert, hg, hv, ih]; rfl
    obtain ⟨t, ht, hc, ht'⟩ := h.indexed s v z (by rwa [he])
    exact ⟨t, ht, hc, by rwa [he] at ht'⟩
  · intro hf
    simpa using hf.comp ((joinDegree_one_iff _).mpr hg)

/-- A trace cover controls arbitrary consumers via all finite joins.
No degree or join preservation hypothesis is needed. -/
theorem app_le_of_finite_joins {ι : Type} (v : ι → Behavior) {x z : Behavior}
    (hc : ∀ args ∈ x.traces, ∃ i, args ∈ (v i).traces)
    (hall : ∀ s : Finset ι, app f (s.sup v) ≤ z) : app f x ≤ z := by
  classical
  obtain ⟨a, rfl⟩ := ofCode_surjective x
  obtain ⟨g, rfl⟩ := ofCode_surjective f
  obtain ⟨b, rfl⟩ := ofCode_surjective z
  let family := {u : Code | ∃ s : Finset ι, ofCode u = s.sup v}
  have mem (s : Finset ι) : ∃ u ∈ family, ofCode u = s.sup v := by
    obtain ⟨u, hu⟩ := ofCode_surjective (s.sup v)
    exact ⟨u, ⟨s, hu⟩, hu⟩
  have hdir : ∀ u ∈ family, ∀ w ∈ family, ∃ d ∈ family, Less u d ∧ Less w d := by
    rintro u ⟨s, hu⟩ w ⟨t, hw⟩
    obtain ⟨d, hd, he⟩ := mem (s ∪ t)
    refine ⟨d, hd, ?_⟩
    change ofCode u ≤ ofCode d ∧ ofCode w ≤ ofCode d
    rw [hu, hw, he, Finset.sup_union]
    exact ⟨le_sup_left, le_sup_right⟩
  have hp : ∀ args, Probe a args → ∃ u ∈ family, Probe u args := by
    intro args ha
    obtain ⟨i, hi⟩ := hc args ha
    obtain ⟨u, hu, he⟩ := mem {i}
    refine ⟨u, hu, ?_⟩
    change args ∈ (ofCode u).traces
    rwa [he, Finset.sup_singleton]
  obtain ⟨d, hd, _⟩ := mem ∅
  change Less (.app g a) b
  intro c h
  obtain ⟨u, ⟨s, hu⟩, ho⟩ := context_profile_cover ⟨d, hd⟩ hdir hp
    (c.compose (.appRight g .hole)) (by simpa only [Context.fill_compose, Context.fill] using h)
  have hl : app (ofCode g) (ofCode u) ≤ ofCode b := by
    rw [hu]
    exact hall s
  change Less (.app g u) b at hl
  exact hl c (by simpa only [Context.fill_compose, Context.fill] using ho)

/-- One finite observation has a bounded witness even for an infinite cover.
Only coverage is required, so the alternatives may overapproximate x. -/
theorem of_cover (hf : JoinDegree k f) {ι : Type} (v : ι → Behavior) {x z : Behavior}
    (hc : ∀ args ∈ x.traces, ∃ i, args ∈ (v i).traces) (hn : ¬ app f x ≤ z) :
    ∃ t : Finset ι, t.card ≤ k ∧ ¬ app f (t.sup v) ≤ z := by
  classical
  by_contra! hall
  apply hn
  apply app_le_of_finite_joins v hc
  intro s
  by_contra he
  obtain ⟨t, _, ht, hne⟩ := hf.indexed s v _ he
  exact hne (hall t ht)

/-- Each witness index retains both fields of a single admissible pair. -/
abbrev Instance := {p : Behavior × Behavior // Algebra.Admissible p.1 p.2}

def callback (g : Behavior) (p : Instance) : Behavior := app (app g p.val.1) p.val.2

theorem callback_cover (g : Behavior) (args : List Code) :
    args ∈ (app aConstructor g).traces ↔ ∃ p, args ∈ (callback g p).traces := by
  rw [aConstructor_callback_trace_iff]
  exact ⟨fun ⟨r, s, h, ho⟩ => ⟨⟨(r, s), h⟩, ho⟩,
    fun ⟨p, ho⟩ => ⟨_, _, p.property, ho⟩⟩

theorem aConstructor_iff (hf : JoinDegree k f) (g z : Behavior) :
    app f (app aConstructor g) ≤ z ↔
      ∀ t : Finset Instance, t.card ≤ k → app f (t.sup (callback g)) ≤ z := by
  constructor
  · intro h t _
    refine (app_mono le_rfl (Finset.sup_le fun p _ => ?_)).trans h
    exact (traces_le_iff _ _).mp fun args ha => (callback_cover g args).mpr ⟨p, ha⟩
  · intro h
    by_contra hn
    obtain ⟨t, ht, he⟩ := hf.of_cover (callback g) (fun args => (callback_cover g args).mp) hn
    exact he (h t ht)

end Hstar.Observation.Behavior.JoinDegree
