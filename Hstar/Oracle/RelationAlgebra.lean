module

public import Hstar.Oracle.PredicateAlgebra
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # First-class relation algebra and program evaluation in `Completion`

Realizes binary relations as predicates on product domains `Rel(A, B) = Pred(A × B)`,
deriving converse, relational composition, relational modalities `relDiamond ⊣ relBox`,
equality and function graphs, uniform first-class inductive generation `igPred T d r`
directly from a predicate `r : Pred(A × A)` (with zero external relation table),
and the general program evaluation relation `evalClass T₁ T₂ f` with derived totality
`totalClass T₁ T₂ f = existsFst (evalClass T₁ T₂ f)`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Cartesian morphism combinators -/

/-- Pure SKJ pairing morphism combinator `pairMor f g x = PAIR (f x) (g x)`. -/
def pairMorProg : Behavior :=
  lam3 (cst (Algebra.denote .pair) ⋆ (v2 ⋆ v0) ⋆ (v1 ⋆ v0))

def pairMor (f g : Completion) : Completion :=
  app (app (embed pairMorProg) f) g

theorem pairMor_encode {α β γ : Type} {T₁ : Testable α} {T₂ : Testable β} {T₃ : Testable γ}
    {f g : Completion} {φ : α → β} {ψ : α → γ}
    (hf : ∀ a : α, app f (embed (T₁.encode a)) = embed (T₂.encode (φ a)))
    (hg : ∀ a : α, app g (embed (T₁.encode a)) = embed (T₃.encode (ψ a))) (a : α) :
    app (pairMor f g) (embed (T₁.encode a)) =
      embed ((Testable.prod T₂ T₃).encode (φ a, ψ a)) := by
  have happ (x : Behavior) :
      app (pairMor f g) (embed x) = pair (app f (embed x)) (app g (embed x)) := by
    unfold pairMor pair; approximate_completion
    have h (u v w : Behavior) : ap (ap (ap pairMorProg u) v) w = Algebra.pair (ap u w) (ap v w) := by
      unfold pairMorProg; beta
    rw [h]; rfl
  rw [happ, hf a, hg a, pair, app_embed, app_embed]; rfl

/-- Pure SKJ pair swap combinator `(a, b) ↦ (b, a)`. -/
def swapMor : Completion := pairMor (embed sndProj) (embed fstProj)

theorem swapMor_encode {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (p : α × β) :
    app swapMor (embed ((Testable.prod T₁ T₂).encode p)) =
      embed ((Testable.prod T₂ T₁).encode (p.2, p.1)) :=
  pairMor_encode (sndProj_encode T₁ T₂) (fstProj_encode T₁ T₂) p

/-- Pure SKJ diagonal combinator `a ↦ (a, a)`. -/
def diagMor : Completion := pairMor I I

theorem diagMor_encode {α : Type} (T : Testable α) (a : α) :
    app diagMor (embed (T.encode a)) = embed ((Testable.prod T T).encode (a, a)) :=
  pairMor_encode (fun x => identity_apply (embed (T.encode x)))
    (fun x => identity_apply (embed (T.encode x))) a

/-- Pure SKJ reassociation `((a, c), b) ↦ (a, b)` and `((a, c), b) ↦ (b, c)`. -/
def compLeftProj : Completion :=
  pairMor (comp (embed fstProj) (embed fstProj)) (embed sndProj)

def compRightProj : Completion :=
  pairMor (embed sndProj) (comp (embed sndProj) (embed fstProj))

theorem compLeftProj_encode {α β γ : Type} (T₁ : Testable α) (T₂ : Testable β) (T₃ : Testable γ)
    (q : (α × γ) × β) :
    app compLeftProj (embed ((Testable.prod (Testable.prod T₁ T₃) T₂).encode q)) =
      embed ((Testable.prod T₁ T₂).encode (q.1.1, q.2)) := by
  have h1 : ∀ x : (α × γ) × β,
      app (comp (embed fstProj) (embed fstProj))
        (embed ((Testable.prod (Testable.prod T₁ T₃) T₂).encode x)) =
      embed (T₁.encode x.1.1) := fun x => by
    rw [comp_apply, fstProj_encode (Testable.prod T₁ T₃) T₂ x, fstProj_encode T₁ T₃ x.1]
  exact pairMor_encode h1 (sndProj_encode (Testable.prod T₁ T₃) T₂) q

theorem compRightProj_encode {α β γ : Type} (T₁ : Testable α) (T₂ : Testable β) (T₃ : Testable γ)
    (q : (α × γ) × β) :
    app compRightProj (embed ((Testable.prod (Testable.prod T₁ T₃) T₂).encode q)) =
      embed ((Testable.prod T₂ T₃).encode (q.2, q.1.2)) := by
  have h2 : ∀ x : (α × γ) × β,
      app (comp (embed sndProj) (embed fstProj))
        (embed ((Testable.prod (Testable.prod T₁ T₃) T₂).encode x)) =
      embed (T₃.encode x.1.2) := fun x => by
    rw [comp_apply, fstProj_encode (Testable.prod T₁ T₃) T₂ x, sndProj_encode T₁ T₃ x.1]
  exact pairMor_encode (sndProj_encode (Testable.prod T₁ T₃) T₂) h2 q

/-! ## Equality and function graph relations -/

/-- Canonical equality relation on `T × T`, classifying `fun p => p.1 = p.2`. -/
def eqClass {α : Type} (T : DiscreteTestable α) : Completion :=
  app (embed (classifyEnum (DiscreteTestable.prod T T)))
    (domStates (DiscreteTestable.prod T T).toTestable (fun p : α × α => p.1 = p.2))

theorem classifies_eqClass {α : Type} (T : DiscreteTestable α) :
    Classifies (DiscreteTestable.prod T T).toTestable (fun p : α × α => p.1 = p.2) (eqClass T) :=
  classifies_domStates (DiscreteTestable.prod T T) (fun p => p.1 = p.2)

/-- Reflexivity of `eqClass`: `top ≤ Δ*(eq)`. -/
theorem eqClass_refl {α : Type} (T : DiscreteTestable α) :
    topClass T.toTestable ≤ pullbackClass T.toTestable diagMor (eqClass T) := by
  rw [← (classifies_topClass T.toTestable).le_iff
    (classifies_pullback (classifies_eqClass T) (diagMor_encode T.toTestable))]
  intro _ _; rfl

/-- Leibniz substitution for `eqClass`: `eq ∧ π₂* P ≤ π₁* P`. -/
theorem eqClass_leibniz {α : Type} {T : DiscreteTestable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T.toTestable P p) :
    app (app S (eqClass T)) (pullSnd T.toTestable T.toTestable p) ≤
      pullFst T.toTestable T.toTestable p := by
  have hl := (classifies_eqClass T).and
    (classifies_pullback hp (sndProj_encode T.toTestable T.toTestable))
  have hr := classifies_pullback hp (fstProj_encode T.toTestable T.toTestable)
  exact (hl.le_iff hr).mp fun ⟨a, b⟩ ⟨hab, hb⟩ => by dsimp only at hab hb ⊢; exact hab ▸ hb

/-- Graph relation `graphClass T₁ T₂ m` on `T₁ × T₂`, classifying `fun (a, b) => φ a = b`. -/
def graphClass {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β) (m : Completion) :
    Completion :=
  pullbackClass (Testable.prod T₁ T₂.toTestable) (prodMapL m) (eqClass T₂)

theorem classifies_graphClass {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {m : Completion} {φ : α → β}
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    Classifies (Testable.prod T₁ T₂.toTestable) (fun p : α × β => φ p.1 = p.2)
      (graphClass T₁ T₂ m) :=
  classifies_pullback (classifies_eqClass T₂) (prodMapL_encode hm)

/-! ## First-class relational algebra on `Rel(A, B) = Pred(A × B)` -/

/-- Converse relation `R^smile(b, a) ↔ R(a, b)` via pullback along `swapMor`. -/
def converseClass {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (r : Completion) : Completion :=
  pullbackClass (Testable.prod T₂ T₁) swapMor r

theorem classifies_converse {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {R : α × β → Prop} {r : Completion} (hr : Classifies (Testable.prod T₁ T₂) R r) :
    Classifies (Testable.prod T₂ T₁) (fun p : β × α => R (p.2, p.1)) (converseClass T₁ T₂ r) :=
  classifies_pullback hr (swapMor_encode T₂ T₁)

theorem converse_involutive {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {R : α × β → Prop} {r : Completion} (hr : Classifies (Testable.prod T₁ T₂) R r) :
    converseClass T₂ T₁ (converseClass T₁ T₂ r) = r :=
  (classifies_converse (classifies_converse hr)).unique hr

/-- Relational composition `(R ; S)(a, c) ↔ ∃ b, R(a, b) ∧ S(b, c)`. -/
def relComp {α β γ : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β) (T₃ : DiscreteTestable γ)
    (r s : Completion) : Completion :=
  existsFst (DiscreteTestable.prod T₁ T₃) T₂
    (app (app S
      (pullbackClass (Testable.prod (Testable.prod T₁.toTestable T₃.toTestable) T₂)
        compLeftProj r))
      (pullbackClass (Testable.prod (Testable.prod T₁.toTestable T₃.toTestable) T₂)
        compRightProj s))

theorem classifies_relComp {α β γ : Type} {T₁ : DiscreteTestable α} {T₂ : Testable β}
    {T₃ : DiscreteTestable γ} {R : α × β → Prop} {S_rel : β × γ → Prop} {r s : Completion}
    (hr : Classifies (Testable.prod T₁.toTestable T₂) R r)
    (hs : Classifies (Testable.prod T₂ T₃.toTestable) S_rel s) :
    Classifies (DiscreteTestable.prod T₁ T₃).toTestable
      (fun p : α × γ => ∃ b : β, R (p.1, b) ∧ S_rel (b, p.2))
      (relComp T₁ T₂ T₃ r s) := by
  have hl := classifies_pullback hr (compLeftProj_encode T₁.toTestable T₂ T₃.toTestable)
  have hrr := classifies_pullback hs (compRightProj_encode T₁.toTestable T₂ T₃.toTestable)
  exact classifies_existsFst (T₁ := DiscreteTestable.prod T₁ T₃) (T₂ := T₂) (hl.and hrr)

theorem relComp_assoc {α β γ δ : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {T₃ : DiscreteTestable γ} {T₄ : DiscreteTestable δ}
    {R : α × β → Prop} {S_rel : β × γ → Prop} {U : γ × δ → Prop} {r s u : Completion}
    (hr : Classifies (Testable.prod T₁.toTestable T₂.toTestable) R r)
    (hs : Classifies (Testable.prod T₂.toTestable T₃.toTestable) S_rel s)
    (hu : Classifies (Testable.prod T₃.toTestable T₄.toTestable) U u) :
    relComp T₁ T₃.toTestable T₄ (relComp T₁ T₂.toTestable T₃ r s) u =
      relComp T₁ T₂.toTestable T₄ r (relComp T₂ T₃.toTestable T₄ s u) := by
  have h1 := classifies_relComp (classifies_relComp hr hs) hu
  have h2 := classifies_relComp hr (classifies_relComp hs hu)
  have heq :
      (fun p : α × δ => ∃ c : γ, (∃ b : β, R (p.1, b) ∧ S_rel (b, c)) ∧ U (c, p.2)) =
      (fun p : α × δ => ∃ b : β, R (p.1, b) ∧ ∃ c : γ, S_rel (b, c) ∧ U (c, p.2)) := by
    funext ⟨a, d⟩
    exact propext
      ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, c, h2, h3⟩,
       fun ⟨b, h1, c, h2, h3⟩ => ⟨c, ⟨b, h1, h2⟩, h3⟩⟩
  rw [heq] at h1
  exact h1.unique h2

theorem relComp_eq_left {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {R : α × β → Prop} {r : Completion}
    (hr : Classifies (DiscreteTestable.prod T₁ T₂).toTestable R r) :
    relComp T₁ T₁.toTestable T₂ (eqClass T₁) r = r := by
  have h := classifies_relComp (classifies_eqClass T₁) hr
  have heq : (fun p : α × β => ∃ b : α, p.1 = b ∧ R (b, p.2)) = R := by
    funext ⟨a, b⟩
    exact propext ⟨fun ⟨a', ha, hab⟩ => by dsimp only at ha; subst ha; exact hab,
      fun hab => ⟨a, rfl, hab⟩⟩
  rw [heq] at h
  exact h.unique hr

theorem relComp_eq_right {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {R : α × β → Prop} {r : Completion}
    (hr : Classifies (DiscreteTestable.prod T₁ T₂).toTestable R r) :
    relComp T₁ T₂.toTestable T₂ r (eqClass T₂) = r := by
  have h := classifies_relComp hr (classifies_eqClass T₂)
  have heq : (fun p : α × β => ∃ b : β, R (p.1, b) ∧ b = p.2) = R := by
    funext ⟨a, b⟩
    exact propext ⟨fun ⟨b', hab, hb⟩ => by dsimp only at hb; subst hb; exact hab,
      fun hab => ⟨b, hab, rfl⟩⟩
  rw [heq] at h
  exact h.unique hr

theorem converse_relComp {α β γ : Type} {T₁ : DiscreteTestable α} {T₂ : Testable β}
    {T₃ : DiscreteTestable γ} {R : α × β → Prop} {S_rel : β × γ → Prop} {r s : Completion}
    (hr : Classifies (Testable.prod T₁.toTestable T₂) R r)
    (hs : Classifies (Testable.prod T₂ T₃.toTestable) S_rel s) :
    converseClass T₁.toTestable T₃.toTestable (relComp T₁ T₂ T₃ r s) =
      relComp T₃ T₂ T₁ (converseClass T₂ T₃.toTestable s) (converseClass T₁.toTestable T₂ r) := by
  have h1 := classifies_converse (classifies_relComp hr hs)
  have h2 := classifies_relComp (classifies_converse hs) (classifies_converse hr)
  have heq :
      (fun p : γ × α => ∃ b : β, R (p.2, b) ∧ S_rel (b, p.1)) =
      (fun p : γ × α => ∃ b : β, S_rel (b, p.1) ∧ R (p.2, b)) := by
    funext p
    exact propext ⟨fun ⟨b, h1, h2⟩ => ⟨b, h2, h1⟩, fun ⟨b, h2, h1⟩ => ⟨b, h1, h2⟩⟩
  rw [heq] at h1
  exact h1.unique h2

/-- Relational diamond modality `Diamond_R P (b) ↔ ∃ a, P a ∧ R(a, b)` derived inside
the predicate algebra via `existsFst`, `S`, `pullSnd`, and `converseClass`. -/
def relDiamond {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β) (r p : Completion) :
    Completion :=
  existsFst T₂ T₁ (app (app S (pullSnd T₂.toTestable T₁ p)) (converseClass T₁ T₂.toTestable r))

/-- Relational box modality `Box_R Q (a) ↔ ∀ b, R(a, b) → Q b` derived inside
the predicate algebra via `forallFst`, `implClass`, and `pullSnd`. -/
def relBox {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) (r q : Completion) :
    Completion :=
  forallFst T₁ T₂ (implClass (DiscreteTestable.prod T₁ T₂) r
    (pullSnd T₁.toTestable T₂.toTestable q))

theorem classifies_relDiamond {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {R : α × β → Prop} {P : α → Prop} {r p : Completion}
    (hr : Classifies (Testable.prod T₁ T₂.toTestable) R r)
    (hp : Classifies T₁ P p) :
    Classifies T₂.toTestable (fun b : β => ∃ a : α, P a ∧ R (a, b)) (relDiamond T₁ T₂ r p) := by
  exact classifies_existsFst (T₁ := T₂) (T₂ := T₁)
    ((classifies_pullback hp (sndProj_encode T₂.toTestable T₁)).and (classifies_converse hr))

theorem classifies_relBox {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {R : α × β → Prop} {Q : β → Prop} {r q : Completion}
    (hr : Classifies (DiscreteTestable.prod T₁ T₂).toTestable R r)
    (hq : Classifies T₂.toTestable Q q) :
    Classifies T₁.toTestable (fun a : α => ∀ b : β, R (a, b) → Q b) (relBox T₁ T₂ r q) := by
  exact classifies_forallFst (T₁ := T₁) (T₂ := T₂)
    (classifies_implClass hr (classifies_pullback hq (sndProj_encode T₁.toTestable T₂.toTestable)))

/-- **Derived Relational Modal Adjunction (`relDiamond ⊣ relBox`):**
`relDiamond r p ≤ q ↔ p ≤ relBox r q` for every first-class relation `r : Pred(A × B)`. -/
theorem relDiamond_relBox_adj {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {R : α × β → Prop} {P : α → Prop} {Q : β → Prop} {r p q : Completion}
    (hr : Classifies (DiscreteTestable.prod T₁ T₂).toTestable R r)
    (hp : Classifies T₁.toTestable P p)
    (hq : Classifies T₂.toTestable Q q) :
    relDiamond T₁.toTestable T₂ r p ≤ q ↔ p ≤ relBox T₁ T₂ r q := by
  rw [← (classifies_relDiamond hr hp).le_iff hq, ← hp.le_iff (classifies_relBox hr hq)]
  constructor
  · intro h a hpa b hab; exact h b ⟨a, hpa, hab⟩
  · intro h b ⟨a, hpa, hab⟩; exact h a hpa b hab

/-! ## Uniform first-class `IG(D, R)` from a predicate `r : Pred(A × A)` -/

/-- Pure SKJ helper mapping `(r, x, y)` to `r (PAIR (T.cast x) y) (box y)`. -/
def relTransStep {α : Type} (T : Testable α) : Behavior :=
  lam3 (v2 ⋆ (cst (Algebra.denote .pair) ⋆ (cst T.cast ⋆ v1) ⋆ v0) ⋆
    (cst (Algebra.denote .box) ⋆ v0))

/-- Pure SKJ helper guarding a function with `T.testOn`: `(f, x) ↦ T.testOn x (f x)`. -/
def relTransWrap {α : Type} (T : Testable α) : Behavior :=
  lam2 (cst T.testOn ⋆ v0 ⋆ (v1 ⋆ v0))

/-- Uniform completed combinator turning ANY first-class relation `r : Pred(A × A)`
into the completed predecessor transition `x ↦ ⨆ {box y | R(x, y)}` (no external table!). -/
def relTrans {α : Type} (T : DiscreteTestable α) (r : Completion) : Completion :=
  app (embed (relTransWrap T.toTestable))
    (comp (app (embed Behavior.rawBoox) (allBoxes T.toTestable))
      (app (embed (relTransStep T.toTestable)) r))

theorem representsTrans_relTrans {α : Type} {T : DiscreteTestable α}
    {R : α × α → Prop} {r : Completion}
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r) :
    RepresentsTrans T.toTestable (fun y x => R (x, y)) (relTrans T r) := by
  have hstep (x y : Behavior) :
      app (app (app (embed (relTransStep T.toTestable)) r) (embed x)) (embed y) =
        app (app r (embed (Algebra.pair (ap T.cast x) y))) (embed (Behavior.box y)) := by
    approximate_completion
    have h (u v w : Behavior) :
        ap (ap (ap (relTransStep T.toTestable) u) v) w =
          ap (ap u (Algebra.pair (ap T.cast v) w)) (Behavior.box w) := by
      unfold relTransStep; beta
    exact h _ _ _
  have hwrap_app (f : Completion) (x : Behavior) :
      app (app (embed (relTransWrap T.toTestable)) f) (embed x) =
        app (embed (ap T.testOn x)) (app f (embed x)) := by
    approximate_completion
    have h (u v : Behavior) : ap (ap (relTransWrap T.toTestable) u) v = ap (ap T.testOn v) (ap u v) := by
      unfold relTransWrap; beta
    exact h _ _
  have hwrap (x : Behavior) :
      app (relTrans T r) (embed x) =
        app (embed (ap T.testOn x))
          (app (bindC (app (app (embed (relTransStep T.toTestable)) r) (embed x)))
            (allBoxes T.toTestable)) := by
    unfold relTrans
    rw [hwrap_app, comp_apply, bindC_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [hwrap, hx, bot_apply]
  · intro x a hv hc
    rw [hwrap, hv, identity_apply, allBoxes, (bindC_additive _).app_iSup]
    apply le_antisymm
    · refine iSup_le fun b => ?_
      rw [bindC_box, hstep, hc]
      have hrb := hr.encode (a, b)
      change app r (embed (Algebra.pair (T.encode a) (T.encode b))) = _ at hrb
      rw [hrb]
      by_cases hab : R (a, b)
      · rw [ite_eq_left hab, identity_apply]
        exact le_iSup_of_le b (le_iSup_of_le hab le_rfl)
      · rw [ite_eq_right hab, bot_apply]; exact embed_bot_le _
    · refine iSup_le fun b => iSup_le fun hab => ?_
      refine le_iSup_of_le b ?_
      rw [bindC_box, hstep, hc]
      have hrb := hr.encode (a, b)
      change app r (embed (Algebra.pair (T.encode a) (T.encode b))) = _ at hrb
      rw [hrb, ite_eq_left hab, identity_apply]
  · intro x hx; rw [hwrap, hx, top_apply]

/-- **First-class relativized inductive generation `IG(D, R)`:**
takes two classifications `d : Pred(A)` and `r : Pred(A × A)` directly,
with `R(x, y)` meaning "`y` is a predecessor of `x`". -/
def igPred {α : Type} (T : DiscreteTestable α) (d r : Completion) : Completion :=
  igClass T d (relTrans T r)

theorem classifies_igPred {α : Type} {T : DiscreteTestable α}
    {D : α → Prop} {R : α × α → Prop} {d r : Completion}
    (hd : Classifies T.toTestable D d)
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r) :
    Classifies T.toTestable (AccIn D (fun y x => R (x, y))) (igPred T d r) :=
  classifies_igClass hd (representsTrans_relTrans hr)

/-- The residual modality `boxRel T d (relTrans T r) q` equals the pure
predicate-algebraic `relBox T T (S r (pullSnd d)) q`! -/
theorem boxRel_relTrans_eq_relBox {α : Type} {T : DiscreteTestable α}
    {D Q : α → Prop} {R : α × α → Prop} {d r q : Completion}
    (hd : Classifies T.toTestable D d)
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r)
    (hq : Classifies T.toTestable Q q) :
    boxRel T d (relTrans T r) q =
      relBox T T (app (app S r) (pullSnd T.toTestable T.toTestable d)) q := by
  have h1 := classifies_boxRel hd hq (representsTrans_relTrans hr)
  have h2 := classifies_relBox
    (hr.and (classifies_pullback hd (sndProj_encode T.toTestable T.toTestable))) hq
  have heq :
      (fun x : α => ∀ y : α, D y → R (x, y) → Q y) =
      (fun x : α => ∀ y : α, (R (x, y) ∧ D y) → Q y) := by
    funext x
    exact propext ⟨fun h y ⟨hxy, hdy⟩ => h y hdy hxy, fun h y hdy hxy => h y ⟨hxy, hdy⟩⟩
  rw [heq] at h1
  exact h1.unique h2

/-- **First-class algebraic `IG` fixed-point equation (pure predicate algebra):**
`D ∧ Box_{R ∧ π₂* D}(IG(D, R)) = IG(D, R)`. -/
theorem igPred_box_eq {α : Type} {T : DiscreteTestable α}
    {D : α → Prop} {R : α × α → Prop} {d r : Completion}
    (hd : Classifies T.toTestable D d)
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r) :
    app (app S d) (relBox T T (app (app S r) (pullSnd T.toTestable T.toTestable d)) (igPred T d r)) =
      igPred T d r := by
  rw [← boxRel_relTrans_eq_relBox hd hr (classifies_igPred hd hr)]
  exact igClass_box_eq hd (representsTrans_relTrans hr)

/-- **First-class algebraic `IG` closure (pure predicate algebra):**
`D ∧ Box_{R ∧ π₂* D}(IG(D, R)) ≤ IG(D, R)`. -/
theorem igPred_box_closed {α : Type} {T : DiscreteTestable α}
    {D : α → Prop} {R : α × α → Prop} {d r : Completion}
    (hd : Classifies T.toTestable D d)
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r) :
    app (app S d) (relBox T T (app (app S r) (pullSnd T.toTestable T.toTestable d)) (igPred T d r)) ≤
      igPred T d r :=
  (igPred_box_eq hd hr).le

/-- **First-class algebraic `IG` induction (pure predicate algebra):**
`D ∧ Box_{R ∧ π₂* D}(Q) ≤ Q → IG(D, R) ≤ Q`, where `R` is any first-class relation
(including relations built from earlier `igPred`s!). -/
theorem igPred_box_induct {α : Type} {T : DiscreteTestable α}
    {D Q : α → Prop} {R : α × α → Prop} {d r q : Completion}
    (hd : Classifies T.toTestable D d)
    (hr : Classifies (DiscreteTestable.prod T T).toTestable R r)
    (hq : Classifies T.toTestable Q q)
    (hprog : app (app S d)
      (relBox T T (app (app S r) (pullSnd T.toTestable T.toTestable d)) q) ≤ q) :
    igPred T d r ≤ q := by
  rw [← boxRel_relTrans_eq_relBox hd hr hq] at hprog
  exact igClass_box_induct hd (representsTrans_relTrans hr) hq hprog

/-- Internal nesting example: restricting a relation `r₂` to pairs whose components
belong to an inner inductive generation `igPred T d r₁` produces a valid first-class
relation for an outer `igPred`. -/
theorem classifies_igPred_with_ig_rel {α : Type} {T : DiscreteTestable α}
    {D : α → Prop} {R₁ R₂ : α × α → Prop} {d r₁ r₂ : Completion}
    (hd : Classifies T.toTestable D d)
    (hr₁ : Classifies (DiscreteTestable.prod T T).toTestable R₁ r₁)
    (hr₂ : Classifies (DiscreteTestable.prod T T).toTestable R₂ r₂) :
    let d₁ := igPred T d r₁
    let r' := app (app S r₂) (pullSnd T.toTestable T.toTestable d₁)
    Classifies T.toTestable
      (AccIn (AccIn D (fun y x => R₁ (x, y)))
        (fun y x => R₂ (x, y) ∧ AccIn D (fun z w => R₁ (w, z)) y))
      (igPred T d₁ r') :=
  classifies_igPred (classifies_igPred hd hr₁)
    (hr₂.and (classifies_pullback (classifies_igPred hd hr₁) (sndProj_encode T.toTestable T.toTestable)))

/-! ## General program evaluation relation `evalClass` and derived totality -/

/-- Exact evaluation relation of an arbitrary completed program `f : Completion`
on `T₁ × T₂`: `evalProp T₁ T₂ f (a, b) ↔ f (encode a) = encode b`. -/
def evalProp {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (f : Completion) (p : α × β) : Prop :=
  app f (embed (T₁.encode p.1)) = embed (T₂.encode p.2)

/-- Completed relation `evalClass T₁ T₂ f : Pred(T₁ × T₂)` realizing `evalProp`. -/
def evalClass {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) (f : Completion) :
    Completion :=
  app (embed (classifyEnum (DiscreteTestable.prod T₁ T₂)))
    (domStates (DiscreteTestable.prod T₁ T₂).toTestable (evalProp T₁.toTestable T₂.toTestable f))

/-- Derived totality predicate `totalClass T₁ T₂ f = ∃_y Eval(f, x, y)`. -/
def totalClass {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) (f : Completion) :
    Completion :=
  existsFst T₁ T₂.toTestable (evalClass T₁ T₂ f)

theorem classifies_evalClass {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    (f : Completion) :
    Classifies (DiscreteTestable.prod T₁ T₂).toTestable
      (evalProp T₁.toTestable T₂.toTestable f) (evalClass T₁ T₂ f) :=
  classifies_domStates (DiscreteTestable.prod T₁ T₂) (evalProp T₁.toTestable T₂.toTestable f)

theorem classifies_totalClass {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    (f : Completion) :
    Classifies T₁.toTestable
      (fun a : α => ∃ b : β, app f (embed (T₁.encode a)) = embed (T₂.encode b))
      (totalClass T₁ T₂ f) :=
  classifies_existsFst (classifies_evalClass T₁ T₂ f)

/-- **Compositional program evaluation:** for any two completed programs `f, g`,
`evalClass f ; evalClass g ≤ evalClass (g ∘ f)` with zero typing hypotheses. -/
theorem relComp_evalClass_le {α β γ : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    (T₃ : DiscreteTestable γ) (f g : Completion) :
    relComp T₁ T₂.toTestable T₃ (evalClass T₁ T₂ f) (evalClass T₂ T₃ g) ≤
      evalClass T₁ T₃ (comp g f) := by
  rw [← (classifies_relComp (classifies_evalClass T₁ T₂ f) (classifies_evalClass T₂ T₃ g)).le_iff
    (classifies_evalClass T₁ T₃ (comp g f))]
  rintro ⟨a, c⟩ ⟨b, hfb, hgc⟩
  change app (comp g f) (embed (T₁.encode a)) = embed (T₃.encode c)
  rw [comp_apply, hfb, hgc]

/-- Helper: encodings of a `DiscreteTestable` domain are injective in `Completion`. -/
theorem discrete_embed_encode_injective {α : Type} (T : DiscreteTestable α) {a b : α}
    (h : embed (T.encode a) = embed (T.encode b)) : a = b := by
  have hbeh : T.encode a = T.encode b :=
    le_antisymm ((embed_le_iff _ _).mp h.le) ((embed_le_iff _ _).mp h.ge)
  by_contra hne
  have h1 := domLookup_encode T a a
  have h2 := domLookup_encode T a b
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right hne] at h2
  rw [← hbeh] at h2
  exact Hstar.Plotkin.idB_ne_bot (h1.symm.trans h2)

/-- **Functionality of program evaluation:** for any completed program `f`,
`(evalClass f)^smile ; evalClass f ≤ eqClass`. -/
theorem evalClass_functional {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    (f : Completion) :
    relComp T₂ T₁.toTestable T₂
      (converseClass T₁.toTestable T₂.toTestable (evalClass T₁ T₂ f))
      (evalClass T₁ T₂ f) ≤ eqClass T₂ := by
  rw [← (classifies_relComp (classifies_converse (classifies_evalClass T₁ T₂ f))
    (classifies_evalClass T₁ T₂ f)).le_iff (classifies_eqClass T₂)]
  rintro ⟨b₁, b₂⟩ ⟨a, h1, h2⟩
  exact discrete_embed_encode_injective T₂ (h1.symm.trans h2)

/-- Total programs have `evalClass f = graphClass f` and `totalClass f = topClass`. -/
theorem evalClass_of_total {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {f : Completion} {φ : α → β}
    (hf : ∀ a : α, app f (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    evalClass T₁ T₂ f = graphClass T₁.toTestable T₂ f := by
  have h1 := classifies_evalClass T₁ T₂ f
  have h2 := classifies_graphClass (T₁ := T₁.toTestable) (T₂ := T₂) hf
  have heq : evalProp T₁.toTestable T₂.toTestable f = (fun p : α × β => φ p.1 = p.2) := by
    funext ⟨a, b⟩
    exact propext
      ⟨fun h => discrete_embed_encode_injective T₂ ((hf a).symm.trans h),
       fun h => by dsimp only at h; subst h; exact hf a⟩
  rw [heq] at h1
  exact h1.unique h2

end Hstar.Observation.Completion
