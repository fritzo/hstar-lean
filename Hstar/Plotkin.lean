module

public import Hstar.BoolTables
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Finite.Prod

/-!
# Plotkin's standard model in SKJ

Plotkin's standard model of the types over the flat booleans consists of finite
posets of monotone functions. Every element is realized by a closed SKJ term,
with join in place of his parallel conditional. The hereditarily TOP-free
elements of SKJ modulo the logical order are isomorphic to his model, which
gives full abstraction at these types. His continuous existential is a one-line
term using join and recursion.
-/

@[expose] public section

namespace Hstar.Plotkin

open Observation Observation.Behavior

/-! ## The flat booleans -/

inductive Flat
  | bot | tt | ff
  deriving DecidableEq, Repr

namespace Flat

instance : PartialOrder Flat where
  le a b := a = bot ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c := by
    rintro (rfl | rfl) (h | h) <;> simp_all
  le_antisymm a b := by
    rintro (rfl | rfl) (h | h) <;> simp_all

theorem le_def (a b : Flat) : a ≤ b ↔ a = bot ∨ a = b := Iff.rfl

theorem finite : Finite Flat :=
  Finite.of_injective (fun a : Flat => match a with | bot => (0 : Fin 3) | tt => 1 | ff => 2)
    (by intro a b; cases a <;> cases b <;> simp)

instance : Finite Flat := finite

def toVal : Flat → BoolTables.BoolVal
  | bot => .bot
  | tt => .tt
  | ff => .ff

def toB (a : Flat) : Behavior := a.toVal.toB

theorem toB_mono {a b : Flat} (h : a ≤ b) : a.toB ≤ b.toB := by
  rcases h with rfl | rfl
  · exact _root_.bot_le
  · exact le_rfl

theorem not_tt_le_bot : ¬ tt ≤ bot := by
  rintro (h | h) <;> cases h

theorem le_of_toB_le {a b : Flat} (h : a.toB ≤ b.toB) : a ≤ b := by
  have := BoolTables.BoolVal.le_of_toB_le h
  revert this
  cases a <;> cases b <;> first
    | exact fun _ => Or.inl rfl
    | exact fun _ => Or.inr rfl
    | exact fun h => absurd h (by decide)

end Flat

/-! ## Plotkin's finite domains -/

structure Dom where
  carrier : Type
  [ord : PartialOrder carrier]
  [fin : Finite carrier]

attribute [instance] Dom.ord Dom.fin

instance : CoeSort Dom Type := ⟨Dom.carrier⟩

theorem Dom.finite_hom (A B : Dom) : Finite (A →o B) :=
  Finite.of_injective (fun f : A →o B => (f : A → B)) DFunLike.coe_injective

def Dom.arrow (A B : Dom) : Dom where
  carrier := A →o B
  fin := Dom.finite_hom A B

inductive Ty
  | o
  | arr (a b : Ty)
  deriving DecidableEq, Repr

namespace Ty

def dom : Ty → Dom
  | o => ⟨Flat⟩
  | arr a b => a.dom.arrow b.dom

/-- Application in Plotkin's model. -/
def ap {a b : Ty} (f : (arr a b).dom) (d : a.dom) : b.dom :=
  (show a.dom →o b.dom from f) d

/-- A monotone function, as an element of Plotkin's model. -/
def mk {a b : Ty} (g : a.dom → b.dom) (hg : Monotone g) : (arr a b).dom :=
  (show a.dom →o b.dom from ⟨g, hg⟩)

@[simp] theorem ap_mk {a b : Ty} (g : a.dom → b.dom) (hg : Monotone g) (d : a.dom) :
    ap (mk g hg) d = g d := rfl

theorem ap_mono {a b : Ty} (f : (arr a b).dom) {d e : a.dom} (h : d ≤ e) : ap f d ≤ ap f e :=
  (show a.dom →o b.dom from f).monotone h

theorem le_arr {a b : Ty} {f g : (arr a b).dom} : f ≤ g ↔ ∀ d, ap f d ≤ ap g d := Iff.rfl

theorem ext_arr {a b : Ty} {f g : (arr a b).dom} (h : ∀ d, ap f d = ap g d) : f = g :=
  le_antisymm (le_arr.mpr fun d => (h d).le) (le_arr.mpr fun d => (h d).ge)

end Ty

open Ty

/-! ## Realizers -/

/-- `x` realizes the element `d` of Plotkin's model. -/
def Realizes : (σ : Ty) → σ.dom → Behavior → Prop
  | .o, d, x => x = Flat.toB d
  | .arr a b, f, x => ∀ d u, Realizes a d u → Realizes b (ap f d) (app x u)

/-- `x` lies below every realizer of `e`, on realized arguments. -/
def Below : (σ : Ty) → Behavior → σ.dom → Prop
  | .o, x, e => x ≤ Flat.toB e
  | .arr a b, x, f => ∀ d u, Realizes a d u → Below b (app x u) (ap f d)

theorem below_bot : ∀ (σ : Ty) (e : σ.dom), Below σ ⊥ e
  | .o, _ => _root_.bot_le
  | .arr _ b, f => fun d _ _ => by
      rw [bot_apply]
      exact below_bot b (ap f d)

theorem below_sup : ∀ (σ : Ty) {x y : Behavior} {e : σ.dom},
    Below σ x e → Below σ y e → Below σ (x ⊔ y) e
  | .o, _, _, _, hx, hy => sup_le hx hy
  | .arr _ b, _, _, _, hx, hy => fun d u hu => by
      rw [sup_app]
      exact below_sup b (hx d u hu) (hy d u hu)

theorem below_of_realizes : ∀ (σ : Ty) {d e : σ.dom} {x : Behavior},
    Realizes σ d x → d ≤ e → Below σ x e
  | .o, _, _, _, hx, h => by
      change _ = _ at hx
      subst hx
      exact Flat.toB_mono h
  | .arr _ b, _, _, _, hx, h => fun p u hu =>
      below_of_realizes b (hx p u hu) (le_arr.mp h p)

theorem realizes_sup : ∀ (σ : Ty) {e : σ.dom} {x y : Behavior},
    Below σ x e → Realizes σ e y → Realizes σ e (x ⊔ y)
  | .o, _, _, _, hx, hy => by
      change _ = _ at hy
      subst hy
      exact sup_eq_right.mpr hx
  | .arr _ b, _, _, _, hx, hy => fun d u hu => by
      rw [sup_app]
      exact realizes_sup b (hx d u hu) (hy d u hu)

theorem finset_sup_app {ι : Type} (s : Finset ι) (f : ι → Behavior) (x : Behavior) :
    app (s.sup f) x = s.sup (fun i => app (f i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bot_apply x
  | insert i s _ ih => simp [Finset.sup_insert, sup_app, ih]

theorem below_finset_sup {ι : Type} (σ : Ty) (s : Finset ι) (f : ι → Behavior) (e : σ.dom)
    (h : ∀ i ∈ s, Below σ (f i) e) : Below σ (s.sup f) e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact below_bot σ e
  | insert i s _ ih =>
      rw [Finset.sup_insert]
      exact below_sup σ (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## Step functions and tests -/

abbrev idB : Behavior := Algebra.denote .identity

theorem id_app (x : Behavior) : app idB x = x := Observation.Behavior.identity_apply x

theorem idB_ne_bot : idB ≠ (⊥ : Behavior) := by
  intro he
  have h : (Algebra.denote .k : Behavior) = ⊥ := by
    rw [← id_app (Algebra.denote .k), he, bot_apply]
  have hle : Flat.toB .tt ≤ Flat.toB .bot := h.le
  exact Flat.not_tt_le_bot (Flat.le_of_toB_le hle)

/-- `\x. c x t`. -/
def stepB (c t : Behavior) : Behavior :=
  app (app (Algebra.denote .s) c) (app (Algebra.denote .k) t)

theorem stepB_apply (c t x : Behavior) : app (stepB c t) x = app (app c x) t := by
  change app (app (app (Algebra.denote .s) c) (app (Algebra.denote .k) t)) x = _
  rw [show app (app (app (Algebra.denote .s) c) (app (Algebra.denote .k) t)) x =
    app (app c x) (app (app (Algebra.denote .k) t) x) from Algebra.s_apply _ _ _, k_apply]

/-- `\h. c (h u)`. -/
def atArg (u c : Behavior) : Behavior :=
  app (app (Algebra.denote .s) (app (Algebra.denote .k) c))
    (app (app (Algebra.denote .s) idB) (app (Algebra.denote .k) u))

theorem atArg_apply (u c h : Behavior) : app (atArg u c) h = app c (app h u) := by
  have h1 : app (app (app (Algebra.denote .s) idB) (app (Algebra.denote .k) u)) h =
      app (app idB h) (app (app (Algebra.denote .k) u) h) := Algebra.s_apply _ _ _
  have h2 : app (atArg u c) h = app (app (app (Algebra.denote .k) c) h)
      (app (app (app (Algebra.denote .s) idB) (app (Algebra.denote .k) u)) h) :=
    Algebra.s_apply _ _ _
  rw [h2, h1, k_apply, k_apply, id_app]

/-- Sequential conjunction of semiboolean tests. -/
def allTests : List Behavior → Behavior
  | [] => app (Algebra.denote .k) idB
  | c :: cs => app (app (Algebra.denote .s) c) (allTests cs)

theorem allTests_cons_apply (c : Behavior) (cs : List Behavior) (x : Behavior) :
    app (allTests (c :: cs)) x = app (app c x) (app (allTests cs) x) :=
  Algebra.s_apply _ _ _

theorem allTests_id (l : List Behavior) (x : Behavior) (h : ∀ c ∈ l, app c x = idB) :
    app (allTests l) x = idB := by
  induction l with
  | nil => exact k_apply _ _
  | cons c cs ih =>
      rw [allTests_cons_apply, h c (by simp), id_app]
      exact ih fun c' hc' => h c' (by simp [hc'])

theorem allTests_bot (l : List Behavior) (x : Behavior)
    (h : ∀ c ∈ l, app c x = idB ∨ app c x = ⊥) (hb : ∃ c ∈ l, app c x = ⊥) :
    app (allTests l) x = ⊥ := by
  induction l with
  | nil => simp at hb
  | cons c cs ih =>
      rw [allTests_cons_apply]
      rcases h c (by simp) with hc | hc
      · rw [hc, id_app]
        apply ih fun c' hc' => h c' (by simp [hc'])
        obtain ⟨c', hc', hb'⟩ := hb
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact absurd (hc.symm.trans hb') idB_ne_bot
        · exact ⟨c', hc'', hb'⟩
      · rw [hc, bot_apply]

/-! ## Finite definability (PL1) -/

/-- The semiboolean test for lying above a ground value. -/
def groundTest : Flat → Behavior
  | .bot => app (Algebra.denote .k) idB
  | .tt => stepB (stepB idB idB) ⊥
  | .ff => stepB (stepB idB ⊥) idB

theorem groundTest_spec (d e : Flat) :
    (d ≤ e → app (groundTest d) e.toB = idB) ∧ (¬ d ≤ e → app (groundTest d) e.toB = ⊥) := by
  have hk (x y : Behavior) : app (app (Flat.toB .tt) x) y = x := k_apply x y
  have hf (x y : Behavior) : app (app (Flat.toB .ff) x) y = y := falseSelector_apply x y
  have hb (x y : Behavior) : app (app (Flat.toB .bot) x) y = ⊥ := by
    change app (app ⊥ x) y = ⊥
    rw [bot_apply, bot_apply]
  cases d <;> cases e <;>
    simp [groundTest, stepB_apply, id_app, hk, hf, hb, k_apply, Flat.le_def]


/-- Every element has a realizer and a semiboolean test for lying above it. -/
theorem exists_realizer_test : ∀ (σ : Ty) (d : σ.dom), ∃ t c : Behavior,
    Realizes σ d t ∧ ∀ (e : σ.dom) (x : Behavior), Realizes σ e x →
      (d ≤ e → app c x = idB) ∧ (¬ d ≤ e → app c x = ⊥)
  | .o, d => by
      refine ⟨Flat.toB d, groundTest d, rfl, ?_⟩
      intro e x hx
      change x = Flat.toB e at hx
      subst hx
      exact groundTest_spec d e
  | .arr a b, f => by
      classical
      have iha := exists_realizer_test a
      have ihb := exists_realizer_test b
      choose ta ca hta hca using iha
      choose tb cb htb hcb using fun p => ihb (ap f p)
      cases nonempty_fintype a.dom
      refine ⟨Finset.univ.sup fun p => stepB (ca p) (tb p),
        allTests (Finset.univ.toList.map fun p => atArg (ta p) (cb p)), ?_, ?_⟩
      · intro e u hu
        rw [finset_sup_app]
        have hle : app (stepB (ca e) (tb e)) u ≤
            Finset.univ.sup fun p => app (stepB (ca p) (tb p)) u :=
          Finset.le_sup (f := fun p => app (stepB (ca p) (tb p)) u) (Finset.mem_univ e)
        rw [← sup_eq_left.mpr hle]
        apply realizes_sup
        · apply below_finset_sup
          intro p _
          rw [stepB_apply]
          by_cases hp : p ≤ e
          · rw [((hca p e u hu).1 hp), id_app]
            exact below_of_realizes b (htb p) (ap_mono f hp)
          · rw [((hca p e u hu).2 hp), bot_apply]
            exact below_bot b _
        · rw [stepB_apply, (hca e e u hu).1 le_rfl, id_app]
          exact htb e
      · intro g h hh
        have item (p : a.dom) :
            (ap f p ≤ ap g p → app (atArg (ta p) (cb p)) h = idB) ∧
              (¬ ap f p ≤ ap g p → app (atArg (ta p) (cb p)) h = ⊥) := by
          rw [atArg_apply]
          exact hcb p _ _ (hh p _ (hta p))
        constructor
        · intro hfg
          apply allTests_id
          intro c hc
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
          exact (item p).1 (le_arr.mp hfg p)
        · intro hfg
          obtain ⟨p, hp⟩ : ∃ p, ¬ ap f p ≤ ap g p := by
            by_contra hall
            exact hfg (le_arr.mpr fun q => not_not.mp fun hq => hall ⟨q, hq⟩)
          apply allTests_bot
          · intro c hc
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
            by_cases hq : ap f q ≤ ap g q
            · exact Or.inl ((item q).1 hq)
            · exact Or.inr ((item q).2 hq)
          · exact ⟨_, List.mem_map.mpr ⟨p, by simp, rfl⟩, (item p).2 hp⟩

/-- PL1: every element of Plotkin's model is realized by a closed SKJ term. -/
theorem finite_definability (σ : Ty) (d : σ.dom) :
    ∃ t : Term, Realizes σ d (Algebra.denote t) := by
  obtain ⟨x, _, hx, _⟩ := exists_realizer_test σ d
  obtain ⟨t, rfl⟩ := exists_term x
  exact ⟨t, hx⟩

/-! ## Full abstraction (PL2) -/

/-- The logical order on hereditarily TOP-free behaviors. -/
def Rel : Ty → Behavior → Behavior → Prop
  | .o, x, y => ∃ d e : Flat, x = d.toB ∧ y = e.toB ∧ d ≤ e
  | .arr a b, f, g => ∀ u v, Rel a u u → Rel a v v → Rel a u v → Rel b (app f u) (app g v)

theorem rel_realizes : ∀ σ : Ty,
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → d ≤ e → Rel σ x y) ∧
    (∀ {x}, Rel σ x x → ∃ d, Realizes σ d x) ∧
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → Rel σ x y → d ≤ e)
  | .o => by
      refine ⟨fun hx hy h => ⟨_, _, hx, hy, h⟩, ?_, ?_⟩
      · rintro x ⟨d, _, hd, _, _⟩
        exact ⟨d, hd⟩
      · rintro d e x y hx hy ⟨d', e', hd, he, h⟩
        change x = Flat.toB d at hx
        change y = Flat.toB e at hy
        apply Flat.le_of_toB_le
        rw [← hx, ← hy, hd, he]
        exact Flat.toB_mono h
  | .arr a b => by
      obtain ⟨ia, ea, oa⟩ := rel_realizes a
      obtain ⟨ib, eb, ob⟩ := rel_realizes b
      have real (p : a.dom) : ∃ t, Realizes a p t := by
        obtain ⟨t, ht⟩ := finite_definability a p
        exact ⟨_, ht⟩
      choose t ht using real
      have rt (p : a.dom) : Rel a (t p) (t p) := ia (ht p) (ht p) le_rfl
      refine ⟨?_, ?_, ?_⟩
      · intro f g x y hx hy hfg u v huu hvv huv
        obtain ⟨p, hp⟩ := ea huu
        obtain ⟨q, hq⟩ := ea hvv
        have hpq : p ≤ q := oa hp hq huv
        exact ib (hx p u hp) (hy q v hq) ((ap_mono f hpq).trans (le_arr.mp hfg q))
      · intro x hx
        have value (p : a.dom) : ∃ r, Realizes b r (app x (t p)) :=
          eb (hx _ _ (rt p) (rt p) (rt p))
        choose φ hφ using value
        have hmono : Monotone φ := fun p q hpq =>
          ob (hφ p) (hφ q) (hx _ _ (rt p) (rt q) (ia (ht p) (ht q) hpq))
        refine ⟨mk φ hmono, ?_⟩
        intro d u hu
        have huu : Rel a u u := ia hu hu le_rfl
        obtain ⟨r, hr⟩ := eb (hx _ _ huu huu huu)
        have h1 : r ≤ φ d := ob hr (hφ d) (hx _ _ huu (rt d) (ia hu (ht d) le_rfl))
        have h2 : φ d ≤ r := ob (hφ d) hr (hx _ _ (rt d) huu (ia (ht d) hu le_rfl))
        rw [ap_mk, ← le_antisymm h1 h2]
        exact hr
      · intro f g x y hx hy hxy
        apply le_arr.mpr
        intro p
        exact ob (hx p _ (ht p)) (hy p _ (ht p)) (hxy _ _ (rt p) (rt p) (rt p))

/-- PL2: elements of SKJ modulo the logical order are Plotkin's model. -/
theorem model_iso (σ : Ty) :
    (∀ d : σ.dom, ∃ t : Term, Realizes σ d (Algebra.denote t)) ∧
    (∀ x, Rel σ x x ↔ ∃ d, Realizes σ d x) ∧
    (∀ {d e : σ.dom} {x y}, Realizes σ d x → Realizes σ e y → (Rel σ x y ↔ d ≤ e)) := by
  obtain ⟨i, e, o⟩ := rel_realizes σ
  exact ⟨finite_definability σ, fun x => ⟨e, fun ⟨d, hd⟩ => i hd hd le_rfl⟩,
    fun hx hy => ⟨o hx hy, i hx hy⟩⟩

/-- PL2: the logical order is contextual order under typed SKJ observers. -/
theorem full_abstraction {σ : Ty} {x y : Behavior} (hx : Rel σ x x) (hy : Rel σ y y) :
    Rel σ x y ↔ ∀ c, Rel (.arr σ .o) c c → app c x ≤ app c y := by
  obtain ⟨i, e, o⟩ := rel_realizes σ
  constructor
  · intro hxy c hc
    obtain ⟨d, e', h1, h2, h⟩ := hc x y hx hy hxy
    rw [h1, h2]
    exact Flat.toB_mono h
  · intro hc
    obtain ⟨d, hd⟩ := e hx
    obtain ⟨d', hd'⟩ := e hy
    by_contra hne
    have hnle : ¬ d ≤ d' := fun h => hne (i hd hd' h)
    obtain ⟨_, c, _, hc'⟩ := exists_realizer_test σ d
    classical
    let φ : σ.dom → (Ty.o).dom := fun z => if d ≤ z then (Flat.tt : Flat) else (Flat.bot : Flat)
    have hφ : Monotone φ := by
      intro p q hpq
      by_cases hp : d ≤ p
      · have hq : d ≤ q := hp.trans hpq
        simp only [φ, hp, hq]
        exact le_rfl
      · simp only [φ, hp]
        exact Or.inl rfl
    have hreal : Realizes (.arr σ .o) (mk φ hφ) (stepB c (Algebra.denote .k)) := by
      intro z u hu
      change app (stepB c (Algebra.denote .k)) u = Flat.toB (φ z)
      rw [stepB_apply]
      by_cases hz : d ≤ z
      · rw [(hc' z u hu).1 hz, id_app]
        simp only [φ, hz]
        rfl
      · rw [(hc' z u hu).2 hz, bot_apply]
        simp only [φ, hz]
        rfl
    have hrel := (rel_realizes (.arr σ .o)).1 hreal hreal le_rfl
    have hle := hc _ hrel
    rw [stepB_apply, stepB_apply, (hc' d x hd).1 le_rfl, (hc' d' y hd').2 hnle, id_app,
      bot_apply] at hle
    have : Flat.toB .tt ≤ Flat.toB .bot := hle
    exact Flat.not_tt_le_bot (Flat.le_of_toB_le this)

/-! ## Plotkin's existential (PL3) -/

open scoped Algebra

/-- `\g r n. g n K BOT | r (n+1)`, with Scott numerals. -/
def scanStepTerm : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app (.const .j)
      (.app (.app (.app (.var (some (some none))) (.var none)) (.const .k)) (.const .bottom)))
    (.app (.var (some none)) (.app (.const .inr) (.var none)))))))

/-- `\g. Y (scan g) 0 | g BOT BOT F`. -/
def existsTerm : Term := Expr.close (Expr.abstract
  (.app (.app (.const .j)
      (.app (.app (.const .leastFixedPoint) (.app (.const scanStepTerm) (.var none)))
        (.const .k)))
    (.app (.app (.app (.var none) (.const .bottom)) (.const .bottom))
      (.const (.app .k .identity)))))

/-- Scott numerals. -/
def num : Nat → Behavior
  | 0 => Algebra.denote .k
  | n + 1 => inr (num n)

theorem scanStep_apply (g r n : Behavior) :
    app (app (app (Algebra.denote scanStepTerm) g) r) n =
      app (app (app g n) (Algebra.denote .k)) ⊥ ⊔ app r (inr n) := by
  change (Algebra.denote scanStepTerm : Behavior) ⬝ g ⬝ r ⬝ n = _
  simp only [scanStepTerm, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval,
    Algebra.extend]
  change app (app (Algebra.denote .j) _) _ = _
  rw [j_apply, denote_bottom]
  rfl

theorem exists_apply (g : Behavior) :
    app (Algebra.denote existsTerm) g =
      app (fixed (app (Algebra.denote scanStepTerm) g)) (Algebra.denote .k) ⊔
        app (app (app g ⊥) ⊥) falseSelector := by
  change (Algebra.denote existsTerm : Behavior) ⬝ g = _
  simp only [existsTerm, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval,
    Algebra.extend]
  change app (app (Algebra.denote .j) (app (app (Algebra.denote .leastFixedPoint) _) _)) _ = _
  rw [j_apply, leastFixedPoint_apply, denote_bottom]
  rfl

theorem scan_le (g z : Behavior) (h : ∀ m, app (app (app g (num m)) (Algebra.denote .k)) ⊥ ≤ z)
    (n : Nat) : app (fixed (app (Algebra.denote scanStepTerm) g)) (num n) ≤ z := by
  rw [fixed_app_le_iff_unfold]
  intro k
  induction k generalizing n with
  | zero =>
      change app ⊥ _ ≤ z
      rw [bot_apply]
      exact _root_.bot_le
  | succ k ih =>
      change app (app (app (Algebra.denote scanStepTerm) g) (unfold _ k)) (num n) ≤ z
      rw [scanStep_apply]
      exact sup_le (h n) (ih (n + 1))

theorem le_scan (g : Behavior) (m n : Nat) :
    app (app (app g (num (n + m))) (Algebra.denote .k)) ⊥ ≤
      app (fixed (app (Algebra.denote scanStepTerm) g)) (num n) := by
  induction m generalizing n with
  | zero =>
      rw [fixed_unfold, scanStep_apply]
      exact le_sup_left
  | succ m ih =>
      rw [fixed_unfold, scanStep_apply]
      refine le_trans ?_ le_sup_right
      have := ih (n + 1)
      rwa [show n + 1 + m = n + (m + 1) by omega] at this

/-- Plotkin's `EXISTS` on a function from flat naturals to flat booleans. -/
noncomputable def existsVal (f : Option Nat → Flat) : Flat :=
  open Classical in
  if f none = .ff then .ff else if ∃ n, f (some n) = .tt then .tt else .bot

/-- PL3: a one-line join term realizes Plotkin's continuous existential. -/
theorem exists_realizes (f : Option Nat → Flat) (hf : ∀ n, f none ≤ f (some n)) (g : Behavior)
    (hbot : app g ⊥ = (f none).toB) (hnum : ∀ n, app g (num n) = (f (some n)).toB) :
    app (Algebra.denote existsTerm) g = (existsVal f).toB := by
  have hk (x y : Behavior) : app (app (Flat.toB .tt) x) y = x := k_apply x y
  have hF (x y : Behavior) : app (app (Flat.toB .ff) x) y = y := falseSelector_apply x y
  have hB (x y : Behavior) : app (app (Flat.toB .bot) x) y = ⊥ := by
    change app (app ⊥ x) y = ⊥
    rw [bot_apply, bot_apply]
  have kb (a : Flat) : app (app a.toB (Algebra.denote .k)) ⊥ =
      if a = .tt then (Algebra.denote .k : Behavior) else ⊥ := by
    cases a <;> simp [hk, hF, hB]
  have fb (a : Flat) : app (app a.toB ⊥) falseSelector =
      if a = .ff then falseSelector else ⊥ := by
    cases a <;> simp [hk, hF, hB]
  rw [exists_apply, hbot, fb]
  have hzero : (Algebra.denote .k : Behavior) = num 0 := rfl
  by_cases h0 : f none = .ff
  · have hall (m : Nat) : f (some m) = .ff := by
      rcases hf m with h | h
      · rw [h0] at h; cases h
      · exact (h0 ▸ h).symm
    have hs : app (fixed (app (Algebra.denote scanStepTerm) g)) (Algebra.denote .k) ≤ ⊥ := by
      rw [hzero]
      apply scan_le
      intro m
      rw [hnum, kb, hall]
      simp
    simp [existsVal, h0, le_bot_iff.mp hs]
    rfl
  · by_cases hex : ∃ n, f (some n) = .tt
    · obtain ⟨n, hn⟩ := hex
      have hup : app (fixed (app (Algebra.denote scanStepTerm) g)) (Algebra.denote .k) ≤
          Algebra.denote .k := by
        rw [hzero]
        apply scan_le
        intro m
        rw [hnum, kb]
        split_ifs
        · exact le_rfl
        · exact _root_.bot_le
      have hlo : (Algebra.denote .k : Behavior) ≤
          app (fixed (app (Algebra.denote scanStepTerm) g)) (Algebra.denote .k) := by
        have := le_scan g n 0
        rw [Nat.zero_add, hnum, kb, ite_eq_left hn] at this
        exact this
      have hexv : existsVal f = .tt := by
        simp only [existsVal, h0, ite_false]
        exact ite_eq_left ⟨n, hn⟩
      rw [hexv, le_antisymm hup hlo, ite_eq_right h0, sup_bot_eq]
      rfl
    · have hs : app (fixed (app (Algebra.denote scanStepTerm) g)) (Algebra.denote .k) ≤ ⊥ := by
        rw [hzero]
        apply scan_le
        intro m
        rw [hnum, kb, ite_eq_right fun h => hex ⟨m, h⟩]
      have hexv : existsVal f = .bot := by
        simp only [existsVal, h0, ite_false]
        exact ite_eq_right hex
      rw [hexv, le_bot_iff.mp hs, ite_eq_right h0, sup_bot_eq]
      rfl

end Hstar.Plotkin
