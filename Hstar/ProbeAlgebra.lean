module

public import Hstar.ProbeTopology
import Hstar.CombinatorEquations

/-! # Independent application of irreducible families -/

@[expose] public section

namespace Hstar.Observation.Positive

open Behavior (app)

/-- Separate continuity suffices because the two choices are independent. -/
theorem irreducible_image₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {s : Set X} {t : Set Y} (hs : IsIrreducible s)
    (ht : IsIrreducible t) {f : X → Y → Z} (hl : ∀ y, Continuous fun x => f x y)
    (hr : ∀ x, Continuous (f x)) : IsIrreducible (Set.image2 f s t) := by
  obtain ⟨x, hx⟩ := hs.1
  obtain ⟨y, hy⟩ := ht.1
  refine ⟨⟨_, x, hx, y, hy, rfl⟩, ?_⟩
  rintro u v hu hv ⟨_, ⟨a, ha, b, hb, rfl⟩, h₁⟩ ⟨_, ⟨c, hc, d, hd, rfl⟩, h₂⟩
  obtain ⟨i, hi, hu', hv'⟩ := hs.2 _ _ (hu.preimage (hl b)) (hv.preimage (hl d))
    ⟨a, ha, h₁⟩ ⟨c, hc, h₂⟩
  obtain ⟨j, hj, h₃, h₄⟩ := ht.2 _ _ (hu.preimage (hr i)) (hv.preimage (hr i))
    ⟨b, hb, hu'⟩ ⟨d, hd, hv'⟩
  exact ⟨_, ⟨i, hi, j, hj, rfl⟩, h₃, h₄⟩

theorem continuous_apply (f : Behavior) : Continuous (app f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := Behavior.exists_term (Algebra.comp (Algebra.denote p) f)
  have he : app f ⁻¹' success p = success q := by
    ext x
    change app (Algebra.denote p) (app f x) ≠ ⊥ ↔ app (Algebra.denote q) x ≠ ⊥
    rw [hq, Behavior.comp_apply]
  rw [he]
  exact isOpen_success q

theorem continuous_eval (x : Behavior) : Continuous fun f => app f x := by
  simpa only [show (fun f => app (Behavior.box x) f) = (fun f => app f x) from
    funext (Behavior.box_apply x)] using (show Continuous (fun f => app (Behavior.box x) f)
      from continuous_apply _)

/-- A point of the sobrification, ordered by inclusion. -/
abbrev Point := {W : Set Behavior // IsIrreducible W ∧ IsClosed W}

namespace Point

def ofSet (s : Set Behavior) (h : IsIrreducible s) : Point :=
  ⟨closure s, h.closure, isClosed_closure⟩

def unit (x : Behavior) : Point := ofSet {x} isIrreducible_singleton

/-- Interpret a continuous observation of one shared environment. -/
def push (f : Behavior → Behavior) (hf : Continuous f) (X : Point) : Point :=
  ofSet (f '' X.val) (X.property.1.image f hf.continuousOn)

theorem push_comp (f g : Behavior → Behavior) (hf : Continuous f) (hg : Continuous g)
    (X : Point) : push f hf (push g hg X) = push (f ∘ g) (hf.comp hg) X := by
  apply Subtype.ext
  change closure (f '' closure (g '' X.val)) = closure ((f ∘ g) '' X.val)
  rw [closure_image_closure hf, Set.image_image]
  rfl

def ap (X Y : Point) : Point :=
  ofSet (Set.image2 app X.val Y.val)
    (irreducible_image₂ X.property.1 Y.property.1 continuous_eval continuous_apply)

theorem ap_val (X Y : Point) :
    (ap X Y).val = closure (Set.image2 app X.val Y.val) := rfl

theorem reduce (s t : Set Behavior) :
    closure (Set.image2 app (closure s) (closure t)) = closure (Set.image2 app s t) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (Set.image2_subset_iff.mpr fun x hx y hy =>
      ⟨x, subset_closure hx, y, subset_closure hy, rfl⟩))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h : closure s ⊆ (fun z => app z y) ⁻¹' closure (Set.image2 app s t) := by
    refine closure_minimal (fun a ha => ?_) (isClosed_closure.preimage (continuous_eval y))
    exact closure_minimal (s := t) (t := app a ⁻¹' closure (Set.image2 app s t))
      (fun b hb => subset_closure ⟨a, ha, b, hb, rfl⟩)
      (isClosed_closure.preimage (continuous_apply a)) hy
  exact h hx

theorem of_val (X : Point) : ofSet X.val X.property.1 = X :=
  Subtype.ext X.property.2.closure_eq

theorem identity (X : Point) : ap (unit (Algebra.denote .identity)) X = X := by
  rw [← of_val X]
  apply Subtype.ext
  simp only [unit, ap_val, ofSet, reduce]
  congr 1
  ext z
  simp [Behavior.identity_apply]

theorem erase (X Y : Point) : ap (ap (unit (Algebra.denote .k)) X) Y = X := by
  rw [← of_val X, ← of_val Y]
  apply Subtype.ext
  simp only [unit, ap_val, ofSet, reduce]
  congr 1
  apply Set.eq_of_forall_subset_iff
  intro s
  simp only [Set.forall_mem_image2, Set.mem_singleton_iff,
    forall_eq, Behavior.k_apply, Set.subset_def]
  obtain ⟨y, hy⟩ := Y.property.1.1
  exact ⟨fun h x hx => h x hx y hy, fun h x hx _ _ => h x hx⟩

theorem compose (F G X : Point) :
    ap (ap (ap (unit (Algebra.denote .b)) F) G) X = ap F (ap G X) := by
  rw [← of_val F, ← of_val G, ← of_val X]
  apply Subtype.ext
  simp only [unit, ap_val, ofSet, reduce]
  congr 1
  apply Set.eq_of_forall_subset_iff
  intro s
  simp only [Set.image2_subset_iff, Set.forall_mem_image2, Set.mem_singleton_iff,
    forall_eq, Behavior.b_eval]

theorem exchange (F X Y : Point) :
    ap (ap (ap (unit (Algebra.denote .c)) F) X) Y = ap (ap F Y) X := by
  rw [← of_val F, ← of_val X, ← of_val Y]
  apply Subtype.ext
  simp only [unit, ap_val, ofSet, reduce]
  congr 1
  apply Set.eq_of_forall_subset_iff
  intro s
  simp only [Set.image2_subset_iff, Set.forall_mem_image2, Set.mem_singleton_iff,
    forall_eq, Behavior.tran_apply]
  exact ⟨fun h f hf y hy x hx => h f hf x hx y hy, fun h f hf x hx y hy => h f hf y hy x hx⟩

theorem ap_unit (f x : Behavior) : ap (unit f) (unit x) = unit (app f x) := by
  apply Subtype.ext
  simp only [unit, ap_val, ofSet, reduce, Set.image2_singleton]

theorem shared (f g : Behavior) (X : Point) :
    (ap (ap (ap (unit (Algebra.denote .s)) (unit f)) (unit g)) X).val =
      closure ((fun x => app (app f x) (app g x)) '' X.val) := by
  rw [ap_unit, ap_unit]
  conv_lhs => rw [← of_val X]
  simp only [unit, ap_val, ofSet, reduce, Set.image2_singleton_left]
  exact congrArg (fun k => closure (k '' X.val)) (funext (Behavior.subs_apply f g))

theorem lower (X : Point) {x y : Behavior} (hy : y ∈ X.val) (h : x ≤ y) : x ∈ X.val := by
  rw [← witnesses_table X.property.1 X.property.2]
  exact fun p hp => ⟨y, hy, Behavior.lhsAccepts_mono p h hp⟩

theorem ap_mem {F X : Point} {f x : Behavior} (hf : f ∈ F.val) (hx : x ∈ X.val) :
    app f x ∈ (ap F X).val := subset_closure ⟨f, hf, x, hx, rfl⟩

theorem unit_mem (x : Behavior) : x ∈ (unit x).val := subset_closure (Set.mem_singleton x)

theorem ap_le (F X Z : Point) :
    ap F X ≤ Z ↔ ∀ f ∈ F.val, ∀ x ∈ X.val, app f x ∈ Z.val :=
  ⟨fun h _ hf _ hx => h (ap_mem hf hx), fun h =>
    closure_minimal (Set.image2_subset_iff.mpr h) Z.property.2⟩

theorem unit_le (x : Behavior) (Z : Point) : unit x ≤ Z ↔ x ∈ Z.val :=
  ⟨fun h => h (unit_mem x), fun h => closure_minimal (Set.singleton_subset_iff.mpr h) Z.property.2⟩

theorem subs_le (F G X : Point) :
    ap (ap (ap (unit (Algebra.denote .s)) F) G) X ≤ ap (ap F X) (ap G X) := by
  rw [← of_val F, ← of_val G, ← of_val X]
  apply show ∀ Y Z : Point, Y.val ⊆ Z.val → Y ≤ Z from fun _ _ h => h
  simp only [unit, ap_val, ofSet, reduce]
  apply closure_mono
  simp only [Set.subset_def, Set.forall_mem_image2, Set.mem_singleton_iff, forall_eq,
    Behavior.subs_apply]
  exact fun f hf g hg x hx => ⟨_, ⟨f, hf, x, hx, rfl⟩, _, ⟨g, hg, x, hx, rfl⟩, rfl⟩

theorem subs_of_directed (F G X : Point) (hd : DirectedOn (· ≤ ·) X.val) :
    ap (ap (ap (unit (Algebra.denote .s)) F) G) X = ap (ap F X) (ap G X) := by
  refine le_antisymm (subs_le F G X) ?_
  let Z := ap (ap (ap (unit (Algebra.denote .s)) F) G) X
  change (ap (ap F X) (ap G X)).val ⊆ Z.val
  rw [ap_val, ap_val, ap_val, reduce]
  apply closure_minimal _ Z.property.2
  rintro _ ⟨_, ⟨f, hf, x, hx, rfl⟩, _, ⟨g, hg, y, hy, rfl⟩, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
  have ha := ap_mem (ap_mem (ap_mem (unit_mem (Algebra.denote .s)) hf) hg) hz
  rw [Behavior.subs_apply] at ha
  exact Z.lower ha (Behavior.app_mono (Behavior.app_mono le_rfl hxz)
    (Behavior.app_mono le_rfl hyz))

/-- A single duplication test detects exactly the directed families. -/
theorem directed_iff_test (X : Point) :
    DirectedOn (· ≤ ·) X.val ↔
      ap (ap (ap (unit (Algebra.denote .s)) (unit (Algebra.denote .j)))
        (unit (Algebra.denote .identity))) X =
      ap (ap (unit (Algebra.denote .j)) X) (ap (unit (Algebra.denote .identity)) X) := by
  refine ⟨subs_of_directed _ _ X, fun h x hx y hy => ?_⟩
  have he := congrArg Subtype.val h
  rw [shared, identity] at he
  simp only [Behavior.identity_apply, Behavior.j_apply, sup_idem, Set.image_id',
    X.property.2.closure_eq] at he
  have hm := ap_mem (ap_mem (unit_mem (Algebra.denote .j)) hx) hy
  rw [Behavior.j_apply, ← he] at hm
  exact ⟨_, hm, le_sup_left, le_sup_right⟩

theorem realizable_iff_subs (X : Point) :
    (∃ v, Completion.answers v = table X.val) ↔
      ∀ F G, ap (ap (ap (unit (Algebra.denote .s)) F) G) X = ap (ap F X) (ap G X) := by
  rw [realizable_table_iff X.property.1 X.property.2]
  exact ⟨fun h F G => subs_of_directed F G X h, fun h => (directed_iff_test X).mpr (h _ _)⟩

end Point
end Hstar.Observation.Positive
