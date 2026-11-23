module

public import Hstar.FlatCode
public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Plotkin's model over flat codes

Plotkin's continuous function spaces over flat booleans and flat SKJ codes. His
flat naturals are replaced by another countable flat domain, the closed terms.
Finite elements are built from ground values, step functions and pointwise
least upper bounds, as in his Lemma 4.4. Every finite element has a closed SKJ
realizer, and the logical order on TOP-free behaviors is the contextual order
under typed SKJ observers.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior OmegaCompletePartialOrder
open Hstar.Plotkin (idB id_app idB_ne_bot stepB stepB_apply atArg atArg_apply allTests
  allTests_id allTests_bot)

/-! ## Continuous domains -/

structure Dom where
  carrier : Type
  [ord : OmegaCompletePartialOrder carrier]

attribute [instance] Dom.ord

instance : CoeSort Dom Type := ⟨Dom.carrier⟩

def Dom.arrow (A B : Dom) : Dom where
  carrier := A →𝒄 B

inductive Ty
  | o | iota
  | arr (a b : Ty)
  deriving DecidableEq, Repr

namespace Ty

def dom : Ty → Dom
  | o => ⟨Part Bool⟩
  | iota => ⟨Part Term⟩
  | arr a b => a.dom.arrow b.dom

def ap {a b : Ty} (f : (arr a b).dom) (d : a.dom) : b.dom :=
  (show a.dom →𝒄 b.dom from f) d

theorem ap_mono {a b : Ty} (f : (arr a b).dom) {d e : a.dom} (h : d ≤ e) : ap f d ≤ ap f e :=
  (show a.dom →𝒄 b.dom from f).monotone h

theorem le_arr {a b : Ty} {f g : (arr a b).dom} : f ≤ g ↔ ∀ d, ap f d ≤ ap g d := Iff.rfl

/-- The constant function, as an element of the model. -/
def const (a : Ty) {b : Ty} (z : b.dom) : (arr a b).dom :=
  (show a.dom →𝒄 b.dom from ContinuousHom.const z)

@[simp] theorem ap_const (a : Ty) {b : Ty} (z : b.dom) (d : a.dom) : ap (const a z) d = z := rfl

end Ty

open Ty

/-! ## Realizers -/

def Realizes : (σ : Ty) → σ.dom → Behavior → Prop
  | .o, d, x => x = boolCode.val d
  | .iota, d, x => x = termCode.val d
  | .arr a b, f, x => ∀ d u, Realizes a d u → Realizes b (ap f d) (app x u)

/-- `h` is the pointwise least upper bound of `f` and `g`. -/
def PLub : (σ : Ty) → σ.dom → σ.dom → σ.dom → Prop
  | .o, f, g, h => IsLUB ({f, g} : Set (Part Bool)) h
  | .iota, f, g, h => IsLUB ({f, g} : Set (Part Term)) h
  | .arr _ b, f, g, h => ∀ x, PLub b (ap f x) (ap g x) (ap h x)

theorem isLUB_pair_le {α : Type} [PartialOrder α] {f g h e : α} (hl : IsLUB ({f, g} : Set α) h) :
    h ≤ e ↔ f ≤ e ∧ g ≤ e :=
  ⟨fun he => ⟨(hl.1 (Set.mem_insert _ _)).trans he,
      (hl.1 (Set.mem_insert_of_mem _ rfl)).trans he⟩,
    fun ⟨h1, h2⟩ => hl.2 (by rintro x (rfl | rfl) <;> assumption)⟩

theorem plub_le : ∀ (σ : Ty) {f g h e : σ.dom}, PLub σ f g h → (h ≤ e ↔ f ≤ e ∧ g ≤ e)
  | .o, _, _, _, _, hl => isLUB_pair_le (α := Part Bool) hl
  | .iota, _, _, _, _, hl => isLUB_pair_le (α := Part Term) hl
  | .arr _ b, _, _, _, _, hl => by
      constructor
      · intro he
        exact ⟨le_arr.mpr fun x => ((plub_le b (hl x)).mp (le_arr.mp he x)).1,
          le_arr.mpr fun x => ((plub_le b (hl x)).mp (le_arr.mp he x)).2⟩
      · rintro ⟨h1, h2⟩
        exact le_arr.mpr fun x => (plub_le b (hl x)).mpr ⟨le_arr.mp h1 x, le_arr.mp h2 x⟩

theorem realizes_plub : ∀ (σ : Ty) {f g h : σ.dom} {x y : Behavior}, PLub σ f g h →
    Realizes σ f x → Realizes σ g y → Realizes σ h (x ⊔ y)
  | .o, _, _, _, _, _, hl, hx, hy => by
      change _ = _ at hx hy ⊢
      rw [hx, hy]
      exact (boolCode.val_lub hl).symm
  | .iota, _, _, _, _, _, hl, hx, hy => by
      change _ = _ at hx hy ⊢
      rw [hx, hy]
      exact (termCode.val_lub hl).symm
  | .arr _ b, _, _, _, _, _, hl, hx, hy => fun d u hu => by
      rw [sup_app]
      exact realizes_plub b (hl d) (hx d u hu) (hy d u hu)

theorem realizes_bot : ∀ (σ : Ty) {d : σ.dom}, (∀ y : σ.dom, d ≤ y) → Realizes σ d ⊥
  | .o, d, hd => by
      change ⊥ = boolCode.val d
      have hn : ¬ (show Part Bool from d).Dom := fun hx =>
        Part.notMem_none _ (hd (show Part Bool from Part.none) _ (Part.get_mem hx))
      exact (boolCode.val_of_not_dom hn).symm
  | .iota, d, hd => by
      change ⊥ = termCode.val d
      have hn : ¬ (show Part Term from d).Dom := fun hx =>
        Part.notMem_none _ (hd (show Part Term from Part.none) _ (Part.get_mem hx))
      exact (termCode.val_of_not_dom hn).symm
  | .arr a b, f, hf => fun d u _ => by
      rw [bot_apply]
      exact realizes_bot b fun y => le_arr.mp (hf (const a y)) d

/-! ## Finite definability (PL4) -/

/-- Plotkin's finite elements: ground values, steps, and consistent joins. -/
inductive FiniteEl : (σ : Ty) → σ.dom → Prop
  | bool (d : Part Bool) : FiniteEl .o d
  | code (d : Part Term) : FiniteEl .iota d
  | step {a b : Ty} {p : a.dom} {q : b.dom} {h : (Ty.arr a b).dom} :
      FiniteEl a p → FiniteEl b q → (∀ x, p ≤ x → ap h x = q) →
      (∀ x, ¬ p ≤ x → ∀ y, ap h x ≤ y) → FiniteEl (.arr a b) h
  | join {a b : Ty} {f g h : (Ty.arr a b).dom} :
      FiniteEl (.arr a b) f → FiniteEl (.arr a b) g → PLub (.arr a b) f g h →
      FiniteEl (.arr a b) h

/-- A realizer together with a semiboolean test for lying above the element. -/
def HasRealizer (σ : Ty) (d : σ.dom) : Prop :=
  ∃ t c : Behavior, Realizes σ d t ∧ ∀ (e : σ.dom) (x : Behavior), Realizes σ e x →
    (d ≤ e → app c x = idB) ∧ (¬ d ≤ e → app c x = ⊥)

theorem hasRealizer {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) : HasRealizer σ d := by
  induction hd with
  | bool d =>
      refine ⟨boolCode.val d, boolCode.partTest d, rfl, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      exact boolCode.partTest_spec d e
  | code d =>
      refine ⟨termCode.val d, termCode.partTest d, rfl, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      exact termCode.partTest_spec d e
  | @step a b p q h _ _ hup hlow ihp ihq =>
      obtain ⟨tp, cp, htp, hcp⟩ := ihp
      obtain ⟨tq, cq, htq, hcq⟩ := ihq
      refine ⟨stepB cp tq, atArg tp cq, ?_, ?_⟩
      · intro e u hu
        rw [stepB_apply]
        by_cases hpe : p ≤ e
        · rw [(hcp e u hu).1 hpe, id_app, hup e hpe]
          exact htq
        · rw [(hcp e u hu).2 hpe, bot_apply]
          exact realizes_bot b (hlow e hpe)
      · intro g k hk
        have hiff : h ≤ g ↔ q ≤ ap g p := by
          constructor
          · intro hle
            have := le_arr.mp hle p
            rwa [hup p le_rfl] at this
          · intro hle
            refine le_arr.mpr fun x => ?_
            by_cases hpx : p ≤ x
            · rw [hup x hpx]
              exact hle.trans (ap_mono g hpx)
            · exact hlow x hpx _
        have hv := hcq (ap g p) (app k tp) (hk p tp htp)
        rw [atArg_apply]
        exact ⟨fun hle => hv.1 (hiff.mp hle), fun hle => hv.2 fun hq => hle (hiff.mpr hq)⟩
  | @join a b f g h _ _ hl ihf ihg =>
      obtain ⟨tf, cf, htf, hcf⟩ := ihf
      obtain ⟨tg, cg, htg, hcg⟩ := ihg
      refine ⟨tf ⊔ tg, allTests [cf, cg], realizes_plub (.arr a b) hl htf htg, ?_⟩
      intro e x hx
      have hiff := plub_le (.arr a b) (e := e) hl
      have hf := hcf e x hx
      have hg := hcg e x hx
      constructor
      · intro hle
        obtain ⟨h1, h2⟩ := hiff.mp hle
        apply allTests_id
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hf.1 h1
        · exact hg.1 h2
      · intro hle
        have tri (c : Behavior) (hc : c ∈ [cf, cg]) : app c x = idB ∨ app c x = ⊥ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · by_cases h1 : f ≤ e
            · exact Or.inl (hf.1 h1)
            · exact Or.inr (hf.2 h1)
          · by_cases h2 : g ≤ e
            · exact Or.inl (hg.1 h2)
            · exact Or.inr (hg.2 h2)
        apply allTests_bot _ _ tri
        by_cases h1 : f ≤ e
        · have h2 : ¬ g ≤ e := fun h2 => hle (hiff.mpr ⟨h1, h2⟩)
          exact ⟨cg, by simp, hg.2 h2⟩
        · exact ⟨cf, by simp, hf.2 h1⟩

/-- PL4: every finite element of Plotkin's model has a closed SKJ realizer. -/
theorem finite_definability {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) :
    ∃ t : Term, Realizes σ d (Algebra.denote t) := by
  obtain ⟨x, _, hx, _⟩ := hasRealizer hd
  obtain ⟨t, rfl⟩ := exists_term x
  exact ⟨t, hx⟩

/-! ## The contextual order -/

/-- The logical order on hereditarily TOP-free behaviors. -/
def Rel : Ty → Behavior → Behavior → Prop
  | .o, x, y => ∃ d e : Part Bool, x = boolCode.val d ∧ y = boolCode.val e ∧ d ≤ e
  | .iota, x, y => ∃ d e : Part Term, x = termCode.val d ∧ y = termCode.val e ∧ d ≤ e
  | .arr a b, f, g => ∀ u v, Rel a u u → Rel a v v → Rel a u v → Rel b (app f u) (app g v)

theorem rel_trans : ∀ (σ : Ty) {x y z : Behavior}, Rel σ y y → Rel σ x y → Rel σ y z → Rel σ x z
  | .o, _, _, _, _, ⟨d, e, hx, hy, h⟩, ⟨e', k, hy', hz, h'⟩ => by
      have : e ≤ e' := boolCode.val_le_iff.mp (by rw [← hy, hy'])
      exact ⟨d, k, hx, hz, h.trans (this.trans h')⟩
  | .iota, _, _, _, _, ⟨d, e, hx, hy, h⟩, ⟨e', k, hy', hz, h'⟩ => by
      have : e ≤ e' := termCode.val_le_iff.mp (by rw [← hy, hy'])
      exact ⟨d, k, hx, hz, h.trans (this.trans h')⟩
  | .arr _ b, _, _, _, hy, hxy, hyz => fun u v huu hvv huv =>
      rel_trans b (hy v v hvv hvv hvv) (hxy u v huu hvv huv) (hyz v v hvv hvv hvv)

theorem rel_o_le {x y : Behavior} (h : Rel .o x y) : x ≤ y := by
  obtain ⟨d, e, rfl, rfl, hde⟩ := h
  exact boolCode.val_mono hde

/-- Turns a semiboolean test into a boolean observer. -/
theorem observer_of_test {σ : Ty} {c : Behavior}
    (hc : ∀ u v, Rel σ u u → Rel σ v v → Rel σ u v →
      (app c u = idB ∨ app c u = ⊥) ∧ (app c v = idB ∨ app c v = ⊥) ∧
        (app c u = idB → app c v = idB)) :
    Rel (.arr σ .o) (stepB c (Algebra.denote .k)) (stepB c (Algebra.denote .k)) := by
  have hk : (Algebra.denote .k : Behavior) = boolCode.val (Part.some true) := by
    rw [boolCode.val_of_mem (Part.mem_some true)]
    simp [boolCode]
  have hb : (⊥ : Behavior) = boolCode.val Part.none :=
    (boolCode.val_of_not_dom (by simp)).symm
  intro u v huu hvv huv
  rw [stepB_apply, stepB_apply]
  obtain ⟨h1, h2, h3⟩ := hc u v huu hvv huv
  rcases h1 with h1 | h1
  · rw [h1, h3 h1, id_app]
    exact ⟨_, _, hk, hk, le_rfl⟩
  · rw [h1, bot_apply]
    rcases h2 with h2 | h2
    · rw [h2, id_app]
      exact ⟨_, _, hb, hk, fun w hw => absurd hw (Part.notMem_none w)⟩
    · rw [h2, bot_apply]
      exact ⟨_, _, hb, hb, le_rfl⟩

theorem ground_observer {α : Type} (C : GroundCode α) (σ : Ty)
    (hσ : ∀ x y, Rel σ x y ↔ ∃ d e : Part α, x = C.val d ∧ y = C.val e ∧ d ≤ e)
    {x y : Behavior} (d e : Part α) (hd : x = C.val d) (he : y = C.val e) (hne : ¬ Rel σ x y) :
    ∃ c, Rel (.arr σ .o) c c ∧ ¬ app c x ≤ app c y := by
  have hnle : ¬ d ≤ e := fun h => hne ((hσ x y).mpr ⟨d, e, hd, he, h⟩)
  have tri (a : Part α) : app (C.partTest d) (C.val a) = idB ∨
      app (C.partTest d) (C.val a) = ⊥ := by
    by_cases h : d ≤ a
    · exact Or.inl ((C.partTest_spec d a).1 h)
    · exact Or.inr ((C.partTest_spec d a).2 h)
  refine ⟨stepB (C.partTest d) (Algebra.denote .k), observer_of_test ?_, ?_⟩
  · intro u v _ _ huv
    obtain ⟨a, b, rfl, rfl, hab⟩ := (hσ u v).mp huv
    refine ⟨tri a, tri b, fun h => ?_⟩
    by_cases hda : d ≤ a
    · exact (C.partTest_spec d b).1 (hda.trans hab)
    · rw [(C.partTest_spec d a).2 hda] at h
      exact absurd h.symm idB_ne_bot
  · rw [stepB_apply, stepB_apply, hd, he, (C.partTest_spec d d).1 le_rfl,
      (C.partTest_spec d e).2 hnle, id_app, bot_apply]
    intro hle
    exact Plotkin.Flat.not_tt_le_bot (Plotkin.Flat.le_of_toB_le hle)

/-- Any failure of the logical order is detected by a typed SKJ observer. -/
theorem exists_observer : ∀ (σ : Ty) {x y : Behavior}, Rel σ x x → Rel σ y y → ¬ Rel σ x y →
    ∃ c, Rel (.arr σ .o) c c ∧ ¬ app c x ≤ app c y
  | .o, x, y, ⟨d, _, hd, _, _⟩, ⟨e, _, he, _, _⟩, hne => by
      exact ground_observer boolCode .o (fun _ _ => Iff.rfl) d e hd he hne
  | .iota, x, y, ⟨d, _, hd, _, _⟩, ⟨e, _, he, _, _⟩, hne => by
      exact ground_observer termCode .iota (fun _ _ => Iff.rfl) d e hd he hne
  | .arr a b, f, g, hf, hg, hne => by
      have : ∃ v, Rel a v v ∧ ¬ Rel b (app f v) (app g v) := by
        by_contra hall
        apply hne
        intro u v huu hvv huv
        have hfv : Rel b (app f v) (app g v) :=
          not_not.mp fun h => hall ⟨v, hvv, h⟩
        exact rel_trans b (hf v v hvv hvv hvv) (hf u v huu hvv huv) hfv
      obtain ⟨v, hvv, hnv⟩ := this
      obtain ⟨c, hc, hsep⟩ := exists_observer b (hf v v hvv hvv hvv) (hg v v hvv hvv hvv) hnv
      refine ⟨atArg v c, ?_, ?_⟩
      · intro h k hh hk hhk
        rw [atArg_apply, atArg_apply]
        exact hc _ _ (hh v v hvv hvv hvv) (hk v v hvv hvv hvv) (hhk v v hvv hvv hvv)
      · rwa [atArg_apply, atArg_apply]

/-- The logical order is contextual order under typed SKJ observers, at all
types over booleans and codes. -/
theorem full_abstraction {σ : Ty} {x y : Behavior} (hx : Rel σ x x) (hy : Rel σ y y) :
    Rel σ x y ↔ ∀ c, Rel (.arr σ .o) c c → app c x ≤ app c y := by
  constructor
  · intro hxy c hc
    exact rel_o_le (hc x y hx hy hxy)
  · intro hc
    by_contra hne
    obtain ⟨c, hrel, hsep⟩ := exists_observer σ hx hy hne
    exact hsep (hc c hrel)

end Hstar.PlotkinFlat
