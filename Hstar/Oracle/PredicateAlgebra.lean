module

public import Hstar.Oracle.ResidualAlgebra
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Boolean hyperdoctrine on classifications from residual algebra

Realizes the complete Boolean hyperdoctrine operations (`bot`, `top`, `∧`, `∨`,
`⇒`, `¬`, substitution `f*`, `∃_f`, `∀_f`, Frobenius reciprocity, and
Beck-Chevalley) on `Classifies` predicates solely as instances of the
residual modalities `diamondOp` and `boxOp` from `ResidualAlgebra.lean`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Boolean algebra and Heyting implication via `boxRel` -/

/-- Empty classification on `T` (`False`). -/
def botClass {α : Type} (T : DiscreteTestable α) : Completion :=
  app (embed (classifyEnum T)) BOT

/-- Full classification on `T` (`True`). -/
def topClass {α : Type} (T : Testable α) : Completion :=
  embed T.testOn

theorem classifies_botClass {α : Type} (T : DiscreteTestable α) :
    Classifies T.toTestable (fun _ => False) (botClass T) where
  bot x hx := by unfold botClass; rw [classifyEnum_apply, hx, bot_apply]
  valid x a hv _ := by
    unfold botClass
    rw [classifyEnum_apply, hv, identity_apply, bot_apply, ite_eq_right id]
  top x hx := by unfold botClass; rw [classifyEnum_apply, hx, top_apply]

theorem classifies_topClass {α : Type} (T : Testable α) :
    Classifies T (fun _ => True) (topClass T) :=
  classifies_testOn T

/-- Pure SKJ identity transition `x ↦ T.testOn x (box (T.cast x))` representing
equality `y = x` on `T`. -/
def idTrans {α : Type} (T : Testable α) : Behavior :=
  lam1 (cst T.testOn ⋆ v0 ⋆ (cst (Algebra.denote .box) ⋆ (cst T.cast ⋆ v0)))

theorem representsTrans_idTrans {α : Type} (T : Testable α) :
    RepresentsTrans T (fun y x : α => y = x) (embed (idTrans T)) := by
  have happ (x : Behavior) :
      app (embed (idTrans T)) (embed x) =
        app (embed (ap T.testOn x)) (embed (Behavior.box (ap T.cast x))) := by
    approximate_completion; unfold idTrans; beta
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [happ, hx, bot_apply]
  · intro x a hv hc
    rw [happ, hv, hc, identity_apply]
    refine le_antisymm (le_iSup_of_le a (le_iSup_of_le rfl le_rfl))
      (iSup_le fun y => iSup_le fun hy => by subst hy; exact le_rfl)
  · intro x hx; rw [happ, hx, top_apply]

/-- Heyting implication `p ⇒ q` defined directly as the universal predecessor
modality `boxRel T p (embed (idTrans T)) q` with ZERO new primitives. -/
def implClass {α : Type} (T : DiscreteTestable α) (p q : Completion) : Completion :=
  boxRel T p (embed (idTrans T.toTestable)) q

/-- Classical negation `¬p := p ⇒ ⊥_T`. -/
def negClass {α : Type} (T : DiscreteTestable α) (p : Completion) : Completion :=
  implClass T p (botClass T)

theorem classifies_implClass {α : Type} {T : DiscreteTestable α} {P Q : α → Prop}
    {p q : Completion} (hp : Classifies T.toTestable P p) (hq : Classifies T.toTestable Q q) :
    Classifies T.toTestable (fun a => P a → Q a) (implClass T p q) := by
  have h := classifies_boxRel hp hq (representsTrans_idTrans T.toTestable)
  have heq : (fun a => ∀ y : α, P y → y = a → Q y) = (fun a => P a → Q a) := by
    funext a
    exact propext ⟨fun h hp => h a hp rfl, fun h y hpy hy => hy ▸ h (hy ▸ hpy)⟩
  rwa [heq] at h

theorem classifies_negClass {α : Type} {T : DiscreteTestable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T.toTestable P p) :
    Classifies T.toTestable (fun a => ¬ P a) (negClass T p) :=
  classifies_implClass hp (classifies_botClass T)

/-- **Heyting Implication Adjunction (3 variables):**
`S r p ≤ q ↔ r ≤ implClass T p q`. -/
theorem and_impl_adjunction {α : Type} {T : DiscreteTestable α} {R P Q : α → Prop}
    {r p q : Completion} (hr : Classifies T.toTestable R r) (hp : Classifies T.toTestable P p)
    (hq : Classifies T.toTestable Q q) :
    app (app S r) p ≤ q ↔ r ≤ implClass T p q := by
  rw [← (hr.and hp).le_iff hq, ← hr.le_iff (classifies_implClass hp hq)]
  constructor
  · intro h a hra hpa; exact h a ⟨hra, hpa⟩
  · intro h a ⟨hra, hpa⟩; exact h a hra hpa

/-- Classical double-negation elimination inside `Completion`: `¬¬p = p`. -/
theorem negClass_negClass {α : Type} {T : DiscreteTestable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T.toTestable P p) :
    negClass T (negClass T p) = p := by
  have h := classifies_negClass (classifies_negClass hp)
  have heq : (fun a => ¬ ¬ P a) = P := by
    funext a; exact propext Classical.not_not
  rw [heq] at h
  exact h.unique hp

/-- Classical excluded middle inside `Completion`: `p ⊔ ¬p = topClass T`. -/
theorem or_negClass_eq_top {α : Type} {T : DiscreteTestable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T.toTestable P p) :
    p ⊔ negClass T p = topClass T.toTestable := by
  have h := hp.sup (classifies_negClass hp)
  have heq : (fun a => P a ∨ ¬ P a) = (fun _ => True) := by
    funext a; exact propext ⟨fun _ => trivial, fun _ => Classical.em (P a)⟩
  rw [heq] at h
  exact h.unique (classifies_topClass T.toTestable)

theorem and_negClass_eq_bot {α : Type} {T : DiscreteTestable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T.toTestable P p) :
    app (app S p) (negClass T p) = botClass T := by
  have h := hp.and (classifies_negClass hp)
  have heq : (fun a => P a ∧ ¬ P a) = (fun _ => False) := by
    funext a; exact propext ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩
  rw [heq] at h
  exact h.unique (classifies_botClass T)

/-! ## Substitution (`pullbackClass`) functoriality and connective preservation -/

theorem pullbackClass_bot {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {m : Completion} {φ : α → β}
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁.toTestable m (botClass T₂) = botClass T₁ :=
  (classifies_pullback (classifies_botClass T₂) hm).unique (classifies_botClass T₁)

theorem pullbackClass_top {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {m : Completion} {φ : α → β}
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁ m (topClass T₂) = topClass T₁ :=
  (classifies_pullback (classifies_topClass T₂) hm).unique (classifies_topClass T₁)

theorem pullbackClass_and {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {P Q : β → Prop} {p q m : Completion} {φ : α → β}
    (hp : Classifies T₂ P p) (hq : Classifies T₂ Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁ m (app (app S p) q) =
      app (app S (pullbackClass T₁ m p)) (pullbackClass T₁ m q) :=
  (classifies_pullback (hp.and hq) hm).unique
    ((classifies_pullback hp hm).and (classifies_pullback hq hm))

theorem pullbackClass_or {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {P Q : β → Prop} {p q m : Completion} {φ : α → β}
    (hp : Classifies T₂ P p) (hq : Classifies T₂ Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁ m (p ⊔ q) = pullbackClass T₁ m p ⊔ pullbackClass T₁ m q :=
  (classifies_pullback (hp.sup hq) hm).unique
    ((classifies_pullback hp hm).sup (classifies_pullback hq hm))

theorem pullbackClass_impl {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P Q : β → Prop} {p q m : Completion} {φ : α → β}
    (hp : Classifies T₂.toTestable P p) (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁.toTestable m (implClass T₂ p q) =
      implClass T₁ (pullbackClass T₁.toTestable m p) (pullbackClass T₁.toTestable m q) :=
  (classifies_pullback (classifies_implClass hp hq) hm).unique
    (classifies_implClass (classifies_pullback hp hm) (classifies_pullback hq hm))

theorem pullbackClass_comp {α β γ : Type} {T₁ : Testable α} {T₂ : Testable β} {T₃ : Testable γ}
    {P : γ → Prop} {p m₁ m₂ : Completion} {φ₁ : α → β} {φ₂ : β → γ}
    (hp : Classifies T₃ P p)
    (hm₁ : ∀ a : α, app m₁ (embed (T₁.encode a)) = embed (T₂.encode (φ₁ a)))
    (hm₂ : ∀ b : β, app m₂ (embed (T₂.encode b)) = embed (T₃.encode (φ₂ b))) :
    pullbackClass T₁ m₁ (pullbackClass T₂ m₂ p) = pullbackClass T₁ (comp m₂ m₁) p :=
  (classifies_pullback (classifies_pullback hp hm₂) hm₁).unique
    (classifies_pullback hp fun a => by rw [comp_apply, hm₁ a, hm₂ (φ₁ a)])

theorem pullbackClass_id {α : Type} {T : Testable α} {P : α → Prop} {p : Completion}
    (hp : Classifies T P p) :
    pullbackClass T I p = p :=
  (classifies_pullback hp (fun _ => identity_apply _)).unique hp

/-! ## Existential (`∃_φ ⊣ φ*`) and universal (`φ* ⊣ ∀_φ`) quantifiers via residuals -/

/-- Pure SKJ pushforward transition along `m : Completion`:
`x ↦ T₁.testOn x (box (m (T₁.cast x)))`. -/
def pushTransProg {α : Type} (T₁ : Testable α) : Behavior :=
  lam2 (cst T₁.testOn ⋆ v0 ⋆ (cst (Algebra.denote .box) ⋆ (v1 ⋆ (cst T₁.cast ⋆ v0))))

def pushTrans {α : Type} (T₁ : Testable α) (m : Completion) : Completion :=
  app (embed (pushTransProg T₁)) m

theorem representsTrans₂_pushTrans {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {m : Completion} {φ : α → β}
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    RepresentsTrans₂ T₁ T₂ (fun b a => φ a = b) (pushTrans T₁ m) := by
  have happ (x : Behavior) :
      app (pushTrans T₁ m) (embed x) =
        app (embed (ap T₁.testOn x))
          (app (embed (Algebra.denote .box)) (app m (embed (ap T₁.cast x)))) := by
    unfold pushTrans; approximate_completion; unfold pushTransProg; beta
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [happ, hx, bot_apply]
  · intro x a hv hc
    rw [happ, hv, hc, identity_apply, hm a, app_embed]
    refine le_antisymm (le_iSup_of_le (φ a) (le_iSup_of_le rfl le_rfl))
      (iSup_le fun b => iSup_le fun hb => by subst hb; exact le_rfl)
  · intro x hx; rw [happ, hx, top_apply]

/-- Existential quantifier along `m` as the pure SKJ left adjoint `diamondOp`
applied to `pushTrans T₁ m`. -/
def existsClass {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β)
    (m p : Completion) : Completion :=
  diamondOp T₁ T₂ (comp (boxMask T₂.cast (embed T₂.testOn)) (bindC (pushTrans T₁ m))) p

theorem classifies_existsClass {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {m p : Completion} {φ : α → β}
    (hp : Classifies T₁ P p)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    Classifies T₂.toTestable (fun b => ∃ a : α, P a ∧ φ a = b) (existsClass T₁ T₂ m p) :=
  classifies_diamondOp_unmasked hp (representsTrans₂_pushTrans hm)

/-- The right adjoint `boxOp` of `pushTrans T₁ m` equals `pullbackClass T₁ m`. -/
theorem boxOp_pushTrans_eq_pullback {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {Q : β → Prop} {m q : Completion} {φ : α → β}
    (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    boxOp T₁ T₂.toTestable (comp (boxMask T₂.cast (embed T₂.testOn)) (bindC (pushTrans T₁.toTestable m))) q =
      pullbackClass T₁.toTestable m q := by
  have hbox := classifies_boxOp_unmasked (T₁ := T₁) (T₂ := T₂) hq (representsTrans₂_pushTrans hm)
  have heq : (fun a => ∀ b : β, φ a = b → Q b) = (fun a => Q (φ a)) := by
    funext a; exact propext ⟨fun h => h (φ a) rfl, fun h b hb => hb ▸ h⟩
  rw [heq] at hbox
  exact hbox.unique (classifies_pullback hq hm)

/-- **Hyperdoctrine Existential Adjunction (`∃_φ ⊣ φ*`):**
`existsClass T₁ T₂ m p ≤ q ↔ p ≤ pullbackClass T₁ m q`. -/
theorem exists_pullback_adjunction {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {Q : β → Prop} {m p q : Completion} {φ : α → β}
    (hp : Classifies T₁.toTestable P p) (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    existsClass T₁.toTestable T₂ m p ≤ q ↔ p ≤ pullbackClass T₁.toTestable m q := by
  rw [← boxOp_pushTrans_eq_pullback hq hm]
  exact diamondOp_boxOp_adjunction hp (classifies_testOn T₂.toTestable) hq
    (representsTrans₂_pushTrans hm)

/-- **Frobenius Reciprocity:** `∃_φ (p ∧ φ* q) = (∃_φ p) ∧ q`. -/
theorem exists_frobenius {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {Q : β → Prop} {m p q : Completion} {φ : α → β}
    (hp : Classifies T₁ P p) (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    existsClass T₁ T₂ m (app (app S p) (pullbackClass T₁ m q)) =
      app (app S (existsClass T₁ T₂ m p)) q := by
  have hl := classifies_existsClass (hp.and (classifies_pullback hq hm)) hm
  have hr := (classifies_existsClass hp hm).and hq
  have heq : (fun b => ∃ a : α, (P a ∧ Q (φ a)) ∧ φ a = b) =
      (fun b => (∃ a : α, P a ∧ φ a = b) ∧ Q b) := by
    funext b
    exact propext ⟨fun ⟨a, ⟨hpa, hqa⟩, hab⟩ => ⟨⟨a, hpa, hab⟩, hab ▸ hqa⟩,
      fun ⟨⟨a, hpa, hab⟩, hqb⟩ => ⟨a, ⟨hpa, hab.symm ▸ hqb⟩, hab⟩⟩
  rw [heq] at hl
  exact hl.unique hr

/-- Fiber preimage transition `b ↦ ⨆_{φ a = b} box (T₁.encode a)`. -/
def fiberTrans {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β) (φ : α → β) : Completion :=
  transOfRel₂ T₂ T₁ (fun a b => φ a = b)

/-- Universal quantifier along `φ` as the right adjoint `boxOp` of `fiberTrans`. -/
def forallClass {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    (φ : α → β) (p : Completion) : Completion :=
  boxOp T₂ T₁.toTestable
    (comp (boxMask T₁.cast (embed T₁.testOn)) (bindC (fiberTrans T₁.toTestable T₂ φ))) p

theorem classifies_forallClass {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {p : Completion} (φ : α → β) (hp : Classifies T₁.toTestable P p) :
    Classifies T₂.toTestable (fun b => ∀ a : α, φ a = b → P a) (forallClass T₁ T₂ φ p) :=
  classifies_boxOp_unmasked hp (representsTrans₂_transOfRel₂ T₂ T₁.toTestable (fun a b => φ a = b))

/-- The left adjoint `diamondOp` of `fiberTrans` equals `pullbackClass T₁ m`. -/
theorem diamondOp_fiberTrans_eq_pullback {α β : Type} {T₁ : DiscreteTestable α}
    {T₂ : DiscreteTestable β} {Q : β → Prop} {m q : Completion} {φ : α → β}
    (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    diamondOp T₂.toTestable T₁
      (comp (boxMask T₁.cast (embed T₁.testOn)) (bindC (fiberTrans T₁.toTestable T₂ φ))) q =
      pullbackClass T₁.toTestable m q := by
  have hd := classifies_diamondOp_unmasked (T₁ := T₂.toTestable) (T₂ := T₁) hq
    (representsTrans₂_transOfRel₂ T₂ T₁.toTestable (fun a b => φ a = b))
  have heq : (fun a => ∃ b : β, Q b ∧ φ a = b) = (fun a => Q (φ a)) := by
    funext a; exact propext ⟨fun ⟨b, hqb, hab⟩ => hab.symm ▸ hqb, fun h => ⟨φ a, h, rfl⟩⟩
  rw [heq] at hd
  exact hd.unique (classifies_pullback hq hm)

/-- **Hyperdoctrine Universal Adjunction (`φ* ⊣ ∀_φ`):**
`pullbackClass T₁ m q ≤ p ↔ q ≤ forallClass T₁ T₂ φ p`. -/
theorem pullback_forall_adjunction {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {Q : β → Prop} {m p q : Completion} {φ : α → β}
    (hp : Classifies T₁.toTestable P p) (hq : Classifies T₂.toTestable Q q)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    pullbackClass T₁.toTestable m q ≤ p ↔ q ≤ forallClass T₁ T₂ φ p := by
  rw [← diamondOp_fiberTrans_eq_pullback hq hm]
  exact diamondOp_boxOp_adjunction hq (classifies_testOn T₁.toTestable) hp
    (representsTrans₂_transOfRel₂ T₂ T₁.toTestable (fun a b => φ a = b))

/-! ## Product projections, quantifiers over fibers, and Beck-Chevalley -/

/-- Pure SKJ first and second pair projections. -/
def fstProj : Behavior := lam1 (v0 ⋆ cst (Algebra.denote .k))
def sndProj : Behavior := lam1 (v0 ⋆ cst Behavior.falseSelector)

theorem fstProj_encode {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (p : α × β) :
    app (embed fstProj) (embed ((Testable.prod T₁ T₂).encode p)) = embed (T₁.encode p.1) := by
  rw [app_embed]; congr 1
  change ap fstProj (Algebra.pair (T₁.encode p.1) (T₂.encode p.2)) = T₁.encode p.1
  have h (x : Behavior) : ap fstProj x = ap x (Algebra.denote .k) := by unfold fstProj; beta
  rw [h, Behavior.pair_k_apply]

theorem sndProj_encode {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (p : α × β) :
    app (embed sndProj) (embed ((Testable.prod T₁ T₂).encode p)) = embed (T₂.encode p.2) := by
  rw [app_embed]; congr 1
  change ap sndProj (Algebra.pair (T₁.encode p.1) (T₂.encode p.2)) = T₂.encode p.2
  have h (x : Behavior) : ap sndProj x = ap x Behavior.falseSelector := by unfold sndProj; beta
  rw [h, Behavior.pair_false_apply]

/-- Pullback along first projection `π₁ : α × β → α`. -/
def pullFst {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (q : Completion) : Completion :=
  pullbackClass (Testable.prod T₁ T₂) (embed fstProj) q

/-- Pullback along second projection `π₂ : α × β → β`. -/
def pullSnd {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (q : Completion) : Completion :=
  pullbackClass (Testable.prod T₁ T₂) (embed sndProj) q

/-- Existential quantification over the second coordinate: `(∃ b, P (a, b))`. -/
def existsFst {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β) (p : Completion) :
    Completion :=
  existsClass (Testable.prod T₁.toTestable T₂) T₁ (embed fstProj) p

/-- Universal quantification over the second coordinate: `(∀ b, P (a, b))`. -/
def forallFst {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) (p : Completion) :
    Completion :=
  forallClass (DiscreteTestable.prod T₁ T₂) T₁ Prod.fst p

theorem classifies_existsFst {α β : Type} {T₁ : DiscreteTestable α} {T₂ : Testable β}
    {P : α × β → Prop} {p : Completion} (hp : Classifies (Testable.prod T₁.toTestable T₂) P p) :
    Classifies T₁.toTestable (fun a => ∃ b : β, P (a, b)) (existsFst T₁ T₂ p) := by
  have h := classifies_existsClass hp (fstProj_encode T₁.toTestable T₂)
  have heq : (fun a => ∃ q : α × β, P q ∧ q.1 = a) = (fun a => ∃ b : β, P (a, b)) := by
    funext a
    exact propext ⟨fun ⟨⟨a', b⟩, hpq, ha⟩ => ⟨b, ha ▸ hpq⟩, fun ⟨b, hpb⟩ => ⟨(a, b), hpb, rfl⟩⟩
  rwa [heq] at h

theorem classifies_forallFst {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α × β → Prop} {p : Completion}
    (hp : Classifies (DiscreteTestable.prod T₁ T₂).toTestable P p) :
    Classifies T₁.toTestable (fun a => ∀ b : β, P (a, b)) (forallFst T₁ T₂ p) := by
  have h := classifies_forallClass (T₁ := DiscreteTestable.prod T₁ T₂) (T₂ := T₁) Prod.fst hp
  have heq : (fun a => ∀ q : α × β, q.1 = a → P q) = (fun a => ∀ b : β, P (a, b)) := by
    funext a
    exact propext ⟨fun h b => h (a, b) rfl, fun h ⟨a', b⟩ ha => by subst ha; exact h b⟩
  rwa [heq] at h

theorem existsFst_pullFst_adj {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α × β → Prop} {Q : α → Prop} {p q : Completion}
    (hp : Classifies (DiscreteTestable.prod T₁ T₂).toTestable P p)
    (hq : Classifies T₁.toTestable Q q) :
    existsFst T₁ T₂.toTestable p ≤ q ↔ p ≤ pullFst T₁.toTestable T₂.toTestable q :=
  exists_pullback_adjunction (T₁ := DiscreteTestable.prod T₁ T₂) (T₂ := T₁) hp hq
    (fstProj_encode T₁.toTestable T₂.toTestable)

theorem pullFst_forallFst_adj {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α × β → Prop} {Q : α → Prop} {p q : Completion}
    (hp : Classifies (DiscreteTestable.prod T₁ T₂).toTestable P p)
    (hq : Classifies T₁.toTestable Q q) :
    pullFst T₁.toTestable T₂.toTestable q ≤ p ↔ q ≤ forallFst T₁ T₂ p :=
  pullback_forall_adjunction (T₁ := DiscreteTestable.prod T₁ T₂) (T₂ := T₁) hp hq
    (fstProj_encode T₁.toTestable T₂.toTestable)

/-- Pure SKJ combinator applying `m` to the first coordinate of a pair: `(a, b) ↦ (m a, b)`. -/
def prodMapLProg : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆ (v1 ⋆ (v0 ⋆ cst (Algebra.denote .k))) ⋆
    (v0 ⋆ cst Behavior.falseSelector))

def prodMapL (m : Completion) : Completion := app (embed prodMapLProg) m

theorem prodMapL_encode {α α' β : Type} {T₁' : Testable α'} {T₁ : Testable α} {T₂ : Testable β}
    {m : Completion} {φ : α' → α}
    (hm : ∀ a' : α', app m (embed (T₁'.encode a')) = embed (T₁.encode (φ a'))) (p : α' × β) :
    app (prodMapL m) (embed ((Testable.prod T₁' T₂).encode p)) =
      embed ((Testable.prod T₁ T₂).encode (φ p.1, p.2)) := by
  have happ (u v : Behavior) :
      app (prodMapL m) (embed (Algebra.pair u v)) = pair (app m (embed u)) (embed v) := by
    unfold prodMapL pair; approximate_completion
    have h (f x : Behavior) :
        ap (ap prodMapLProg f) x =
          Algebra.pair (ap f (ap x (Algebra.denote .k))) (ap x Behavior.falseSelector) := by
      unfold prodMapLProg; beta
    rw [h, Behavior.pair_k_apply, Behavior.pair_false_apply]; rfl
  change app (prodMapL m) (embed (Algebra.pair (T₁'.encode p.1) (T₂.encode p.2))) = _
  rw [happ, hm p.1, pair, app_embed, app_embed]; rfl

/-- **Beck-Chevalley for `∀_{π₁}`:** substitution along `m` commutes with
universal quantification over the fiber `T₂`. -/
theorem beckChevalley_forallFst {α α' β : Type} {T₁' : DiscreteTestable α'}
    {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α × β → Prop} {p m : Completion} {φ : α' → α}
    (hp : Classifies (DiscreteTestable.prod T₁ T₂).toTestable P p)
    (hm : ∀ a' : α', app m (embed (T₁'.encode a')) = embed (T₁.encode (φ a'))) :
    pullbackClass T₁'.toTestable m (forallFst T₁ T₂ p) =
      forallFst T₁' T₂ (pullbackClass (DiscreteTestable.prod T₁' T₂).toTestable (prodMapL m) p) := by
  have hl := classifies_pullback (classifies_forallFst hp) hm
  have hr := classifies_forallFst (T₁ := T₁') (T₂ := T₂)
    (classifies_pullback (T₁ := (DiscreteTestable.prod T₁' T₂).toTestable)
      (T₂ := (DiscreteTestable.prod T₁ T₂).toTestable) hp
      (prodMapL_encode (T₁' := T₁'.toTestable) (T₁ := T₁.toTestable) (T₂ := T₂.toTestable) hm))
  exact hl.unique hr

/-- **Beck-Chevalley for `∃_{π₁}`:** substitution along `m` commutes with
existential quantification over the fiber `T₂`. -/
theorem beckChevalley_existsFst {α α' β : Type} {T₁' : DiscreteTestable α'}
    {T₁ : DiscreteTestable α} {T₂ : Testable β}
    {P : α × β → Prop} {p m : Completion} {φ : α' → α}
    (hp : Classifies (Testable.prod T₁.toTestable T₂) P p)
    (hm : ∀ a' : α', app m (embed (T₁'.encode a')) = embed (T₁.encode (φ a'))) :
    pullbackClass T₁'.toTestable m (existsFst T₁ T₂ p) =
      existsFst T₁' T₂ (pullbackClass (Testable.prod T₁'.toTestable T₂) (prodMapL m) p) := by
  have hl := classifies_pullback (classifies_existsFst hp) hm
  have hr := classifies_existsFst (T₁ := T₁') (T₂ := T₂)
    (classifies_pullback (T₁ := Testable.prod T₁'.toTestable T₂)
      (T₂ := Testable.prod T₁.toTestable T₂) hp
      (prodMapL_encode (T₁' := T₁'.toTestable) (T₁ := T₁.toTestable) (T₂ := T₂) hm))
  exact hl.unique hr

/-! ## Algebraic second-coordinate `Nat` induction on `Nat × Nat` -/

/-- Pure SKJ combinator incrementing the second coordinate of a pair: `(m, n) ↦ (m, n + 1)`. -/
def prodMapRProg : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
    (v1 ⋆ (v0 ⋆ cst Behavior.falseSelector)))

def prodMapR (m : Completion) : Completion := app (embed prodMapRProg) m

theorem prodMapR_encode {α β β' : Type} {T₁ : Testable α} {T₂' : Testable β'} {T₂ : Testable β}
    {m : Completion} {ψ : β' → β}
    (hm : ∀ b' : β', app m (embed (T₂'.encode b')) = embed (T₂.encode (ψ b'))) (p : α × β') :
    app (prodMapR m) (embed ((Testable.prod T₁ T₂').encode p)) =
      embed ((Testable.prod T₁ T₂).encode (p.1, ψ p.2)) := by
  have happ (u v : Behavior) :
      app (prodMapR m) (embed (Algebra.pair u v)) = pair (embed u) (app m (embed v)) := by
    unfold prodMapR pair; approximate_completion
    have h (f x : Behavior) :
        ap (ap prodMapRProg f) x =
          Algebra.pair (ap x (Algebra.denote .k)) (ap f (ap x Behavior.falseSelector)) := by
      unfold prodMapRProg; beta
    rw [h, Behavior.pair_k_apply, Behavior.pair_false_apply]; rfl
  change app (prodMapR m) (embed (Algebra.pair (T₁.encode p.1) (T₂'.encode p.2))) = _
  rw [happ, hm p.2, pair, app_embed, app_embed]; rfl

/-- **Algebraic second-coordinate Peano induction on `Nat × Nat` (quantifier-free!):**
derived directly from `igClass_box_induct` on the second-coordinate predecessor relation. -/
theorem natProd_snd_induct {Q : ℕ × ℕ → Prop} {q : Completion}
    (hq : Classifies (DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat).toTestable Q q)
    (hbase : pullSnd Testable.nat Testable.nat zeroClass ≤ q)
    (hstep : q ≤ pullbackClass (Testable.prod Testable.nat Testable.nat) (prodMapR INR) q) :
    topClass (Testable.prod Testable.nat Testable.nat) ≤ q := by
  let T := DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat
  let R2 : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2 = p₁.2 + 1
  have hwf : WellFounded R2 :=
    Subrelation.wf (r := InvImage (· < ·) Prod.snd) (fun h => by change _ < _; omega)
      (InvImage.wf Prod.snd wellFounded_lt)
  have hig_top : igClass T (embed T.testOn) (transOfRel T R2) = embed T.testOn := by
    have hig := classifies_igClass (classifies_testOn T.toTestable) (representsTrans_transOfRel T R2)
    have hall : AccIn (fun _ => True) R2 = fun _ => True := by
      funext p
      exact propext ⟨fun _ => trivial, fun _ =>
        accIn_iff_acc.mpr ⟨trivial,
          (Subrelation.wf (r := R2) (fun h => h.2.2) hwf).apply p⟩⟩
    rw [hall] at hig
    exact hig.unique (classifies_testOn T.toTestable)
  change embed T.testOn ≤ q
  rw [← hig_top]
  apply igClass_box_induct (classifies_testOn T.toTestable) (representsTrans_transOfRel T R2) hq
  have hQ0 : ∀ m : ℕ, Q (m, 0) := by
    have h0 := ((classifies_pullback classifies_zeroClass (sndProj_encode Testable.nat Testable.nat)).le_iff hq).mpr hbase
    intro m; exact h0 (m, 0) rfl
  have hR_succ (n : ℕ) : app INR (embed (Testable.nat.encode n)) = embed (Testable.nat.encode (n + 1)) := by
    change app INR (embed (numeral n)) = embed (numeral (n + 1))
    rw [Reach.numeral_eq, Reach.numeral_eq, app_embed]; rfl
  have hQs : ∀ m n : ℕ, Q (m, n) → Q (m, n + 1) := by
    have hs := (hq.le_iff (classifies_pullback hq
      (prodMapR_encode (T₁ := Testable.nat) (T₂' := Testable.nat) (T₂ := Testable.nat) hR_succ))).mpr hstep
    intro m n hmn; exact hs (m, n) hmn
  rw [← ((classifies_testOn T.toTestable).and
    (classifies_boxRel (classifies_testOn T.toTestable) hq (representsTrans_transOfRel T R2))).le_iff hq]
  intro ⟨m, n⟩ ⟨_, hpre⟩
  cases n with
  | zero => exact hQ0 m
  | succ n => exact hQs m n (hpre (m, n) trivial ⟨rfl, rfl⟩)

end Hstar.Observation.Completion
