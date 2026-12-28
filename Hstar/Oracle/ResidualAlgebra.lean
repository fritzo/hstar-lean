module

public import Hstar.Oracle.ExplicitMath
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Residual algebra on classifications

Transports the Galois connection `app f ⊣ ruleStep Set.univ f` (`Residual.lean`)
between boxed enumerations and `Classifies` predicates over any
`DiscreteTestable` base type. Constructs the paired modalities `diamondOp`
(pure SKJ left adjoint) and `boxOp` (external right adjoint via `ruleStep`),
establishes `diamondOp ⊣ boxOp`, and replaces the quantified progressiveness
premise of `igClass_induct` with the single 2-variable combinator inequality
`S d (boxRel T T d trans q) ≤ q → igClass T d trans ≤ q`.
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
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Converting between classifications and boxed enumerations -/

/-- Pure boxed enumeration of all canonical elements of `T` (without `domPartials`). -/
def allBoxes {α : Type} (T : Testable α) : Completion :=
  ⨆ a : α, embed (Behavior.box (T.encode a))

/-- Pure boxed enumeration of `P : α → Prop` on `T` (without `domPartials`). -/
def pureBoxes {α : Type} (T : Testable α) (P : α → Prop) : Completion :=
  ⨆ a : α, ⨆ (_ : P a), embed (Behavior.box (T.encode a))

theorem pureBoxes_proper {α : Type} (T : Testable α) (P : α → Prop) :
    ¬ TOP ≤ pureBoxes T P :=
  fun h => domStates_proper T P (h.trans le_sup_right)

theorem pureBoxes_lookup {α : Type} (T : DiscreteTestable α) (P : α → Prop) (a : α) :
    app (pureBoxes T.toTestable P) (embed (ap (domLookup T) (T.encode a))) =
      @ite _ (P a) (Classical.propDecidable _) I BOT := by
  rw [pureBoxes, iSup_app_embed]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun b => ?_
    rw [iSup_app_embed]
    refine iSup_le fun hb => ?_
    rw [app_embed, Behavior.box_apply, domLookup_encode]
    split
    next heq => subst heq; rw [ite_eq_left hb]
    next => exact embed_bot_le _
  · split
    next ha =>
      refine le_iSup_of_le a ?_
      rw [iSup_app_embed]
      refine le_iSup_of_le ha ?_
      rw [app_embed, Behavior.box_apply, domLookup_encode, ite_eq_left rfl]
    next => exact embed_bot_le _

theorem mem_pureBoxes {α : Type} (T : DiscreteTestable α) (P : α → Prop) (a : α) :
    embed (Behavior.box (T.encode a)) ≤ pureBoxes T.toTestable P ↔ P a := by
  refine ⟨fun h => ?_, fun ha => le_iSup_of_le a (le_iSup_of_le ha le_rfl)⟩
  by_contra hna
  have hh := app_mono h (le_refl (embed (ap (domLookup T) (T.encode a))))
  rw [pureBoxes_lookup, ite_eq_right hna, app_embed, Behavior.box_apply, domLookup_encode,
    ite_eq_left rfl, embed_le_iff] at hh
  exact Hstar.Plotkin.idB_ne_bot (le_antisymm hh _root_.bot_le)

theorem classifies_pureBoxes {α : Type} (T : DiscreteTestable α) (P : α → Prop) :
    Classifies T.toTestable P (app (embed (classifyEnum T)) (pureBoxes T.toTestable P)) where
  bot x hx := by rw [classifyEnum_apply, hx, bot_apply]
  valid x a hv hc := by rw [classifyEnum_apply, hv, hc, identity_apply, pureBoxes_lookup]
  top x hx := by rw [classifyEnum_apply, hx, top_apply]

/-- Turn any classification `d` into the boxed enumeration of its accepted
canonical elements using the pure combinator `boxMask T.cast`. -/
def toEnum {α : Type} (T : Testable α) (d : Completion) : Completion :=
  app (boxMask T.cast d) (allBoxes T)

theorem toEnum_eq_pureBoxes {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) :
    toEnum T d = pureBoxes T P := by
  rw [toEnum, allBoxes, (boxMask_additive T.cast d).app_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [boxMask_box_encode hd a]
    by_cases hp : P a
    · rw [ite_eq_left hp]; exact le_iSup_of_le a (le_iSup_of_le hp le_rfl)
    · rw [ite_eq_right hp]; exact embed_bot_le _
  · refine iSup_le fun a => iSup_le fun hp => ?_
    refine le_iSup_of_le a ?_
    rw [boxMask_box_encode hd a, ite_eq_left hp]

/-- Round-trip: `classifyEnum T (toEnum T d) = d` for every valid classification `d`. -/
theorem classifyEnum_toEnum {α : Type} {T : DiscreteTestable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T.toTestable P d) :
    app (embed (classifyEnum T)) (toEnum T.toTestable d) = d := by
  rw [toEnum_eq_pureBoxes hd]
  exact (classifies_pureBoxes T P).unique hd

/-- Exact residual of `bindC trans` at any proper bound `z` (generalizing
`Bind.bind_residual` to arbitrary completed transitions `trans : Completion`). -/
theorem bindC_residual (trans : Completion) {z : Completion} (hz : ¬ TOP ≤ z) :
    ruleStep Set.univ (bindC trans) z =
      enumeration (fun u => app trans (embed u) ≤ z) := by
  apply le_antisymm
  · apply ruleStep_le.mpr
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    have hb : app (embed (ap Behavior.rawBoox b.val)) trans ≤ z := by
      have h1 := (app_mono le_rfl b.property).trans hy
      simpa only [bindC_apply, app_embed] using h1
    refine ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans (boox_le ?_ ?_)
    · intro htop
      rw [htop, top_apply] at hb
      exact hz hb
    · intro u hu
      have hbu : app (embed (Behavior.box u)) trans ≤ z :=
        (app_mono ((embed_le_iff _ _).mpr hu) le_rfl).trans hb
      have hbox : app (embed (Behavior.box u)) trans = app trans (embed u) := by
        approximate_completion; exact Behavior.box_apply _ _
      rw [hbox] at hbu
      exact le_iSup_of_le u (le_iSup_of_le hbu le_rfl)
  · refine enumeration_le.mpr fun u hu => ruleStep_le.mp le_rfl _ (Set.mem_univ _) ?_
    rwa [bindC_box]

/-! ## Generic residual modalities `diamondOp` and `boxOp` on classifications -/

/-- Left adjoint modality on classifications induced by an additive enumeration map `F`:
`diamondOp T₁ T₂ F p = classifyEnum T₂ (F (toEnum T₁ p))`. -/
def diamondOp {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β)
    (F p : Completion) : Completion :=
  app (embed (classifyEnum T₂)) (app F (toEnum T₁ p))

/-- Right adjoint modality on classifications induced by an additive enumeration map `F`:
`boxOp T₁ T₂ F q = classifyEnum T₁ (ruleStep Set.univ F (toEnum T₂ q))`. -/
def boxOp {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β)
    (F q : Completion) : Completion :=
  app (embed (classifyEnum T₁)) (ruleStep Set.univ F (toEnum T₂ q))

/-- Monotonicity of `diamondOp` in `p`. -/
theorem diamondOp_mono {α β : Type} (T₁ : Testable α) (T₂ : DiscreteTestable β)
    (F : Completion) {p₁ p₂ : Completion} (h : p₁ ≤ p₂) :
    diamondOp T₁ T₂ F p₁ ≤ diamondOp T₁ T₂ F p₂ :=
  app_mono le_rfl (app_mono le_rfl (app_mono (app_mono le_rfl h) le_rfl))

/-- Monotonicity of `boxOp` in `q`. -/
theorem boxOp_mono {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β)
    (F : Completion) {q₁ q₂ : Completion} (h : q₁ ≤ q₂) :
    boxOp T₁ T₂ F q₁ ≤ boxOp T₁ T₂ F q₂ := by
  refine app_mono le_rfl (ruleStep_le.mpr fun y hy hFy => ?_)
  exact ruleStep_le.mp le_rfl y hy (hFy.trans (app_mono (app_mono le_rfl h) le_rfl))

/-! ## Heterogeneous transitions `RepresentsTrans₂` for cross-type relations -/

/-- A completed transition `trans` from `T₁` to `T₂` representing a relation
`R : β → α → Prop` (`y : β` is a predecessor/image of `x : α`). -/
structure RepresentsTrans₂ {α β : Type} (T₁ : Testable α) (T₂ : Testable β)
    (R : β → α → Prop) (trans : Completion) : Prop where
  bot : ∀ x : Behavior, ap T₁.testOn x = ⊥ → app trans (embed x) = BOT
  valid : ∀ (x : Behavior) (a : α),
    ap T₁.testOn x = Algebra.denote Term.identity → ap T₁.cast x = T₁.encode a →
    app trans (embed x) = ⨆ b : β, ⨆ (_ : R b a), embed (Behavior.box (T₂.encode b))
  top : ∀ x : Behavior, ap T₁.testOn x = Top.top → app trans (embed x) = TOP

/-- Same-type `RepresentsTrans` is a special case of `RepresentsTrans₂`. -/
theorem RepresentsTrans.to₂ {α : Type} {T : Testable α} {R : α → α → Prop} {trans : Completion}
    (h : RepresentsTrans T R trans) : RepresentsTrans₂ T T R trans :=
  ⟨h.bot, h.valid, h.top⟩

/-- Canonical completed heterogeneous transition realizing any `R : β → α → Prop`. -/
def transOfRel₂ {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β)
    (R : β → α → Prop) : Completion :=
  app (embed (lam2 (cst T₁.testOn ⋆ v0 ⋆ (v1 ⋆ (cst T₁.cast ⋆ v0)))))
    (⨆ a : α, app (app (embed (transRowProg T₁)) (embed (T₁.encode a)))
      (⨆ b : β, ⨆ (_ : R b a), embed (Behavior.box (T₂.encode b))))

theorem representsTrans₂_transOfRel₂ {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β)
    (R : β → α → Prop) :
    RepresentsTrans₂ T₁.toTestable T₂ R (transOfRel₂ T₁ T₂ R) := by
  have hwrap (f : Completion) (x : Behavior) :
      app (app (embed (lam2 (cst T₁.testOn ⋆ v0 ⋆ (v1 ⋆ (cst T₁.cast ⋆ v0))))) f) (embed x) =
        app (embed (ap T₁.testOn x)) (app f (embed (ap T₁.cast x))) := by
    approximate_completion; beta
  have hrow (a : α) (v : Completion) (x : Behavior) :
      app (app (app (embed (transRowProg T₁)) (embed (T₁.encode a))) v) (embed x) =
        app (embed (ap (ap (domLookup T₁) (T₁.encode a)) x)) v := by
    approximate_completion; unfold transRowProg; beta
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; unfold transOfRel₂; rw [hwrap, hx, bot_apply]
  · intro x a hv hc
    unfold transOfRel₂
    rw [hwrap, hv, hc, identity_apply, iSup_app_embed]
    refine le_antisymm (iSup_le fun b => ?_) ?_
    · rw [hrow, domLookup_encode]
      by_cases hba : b = a
      · subst hba; rw [ite_eq_left rfl, identity_apply]
      · rw [ite_eq_right hba, bot_apply]; exact embed_bot_le _
    · refine le_iSup_of_le a ?_
      rw [hrow, domLookup_encode, ite_eq_left rfl, identity_apply]
  · intro x hx; unfold transOfRel₂; rw [hwrap, hx, top_apply]

/-! ## Exact semantics and adjunction of `diamondOp` and `boxOp` for transitions -/

/-- Exact classification of `diamondOp` for a masked transition `comp (boxMask T₂.cast d) (bindC trans)`:
accepts `b : β` iff `D b ∧ ∃ a : α, P a ∧ R b a`. -/
theorem classifies_diamondOp_masked {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {D : β → Prop} {R : β → α → Prop} {p d trans : Completion}
    (hp : Classifies T₁ P p) (hd : Classifies T₂.toTestable D d)
    (ht : RepresentsTrans₂ T₁ T₂.toTestable R trans) :
    Classifies T₂.toTestable (fun b => D b ∧ ∃ a : α, P a ∧ R b a)
      (diamondOp T₁ T₂ (comp (boxMask T₂.cast d) (bindC trans)) p) := by
  have henum : app (comp (boxMask T₂.cast d) (bindC trans)) (toEnum T₁ p) =
      pureBoxes T₂.toTestable (fun b => D b ∧ ∃ a : α, P a ∧ R b a) := by
    rw [toEnum_eq_pureBoxes hp, comp_apply, pureBoxes, (bindC_additive trans).app_iSup]
    rw [(boxMask_additive T₂.cast d).app_iSup]
    apply le_antisymm
    · refine iSup_le fun a => ?_
      rw [(bindC_additive trans).app_iSup, (boxMask_additive T₂.cast d).app_iSup]
      refine iSup_le fun hpa => ?_
      rw [bindC_box, ht.valid (T₁.encode a) a (testable_testOn_encode T₁ a) (testable_cast_encode T₁ a)]
      rw [(boxMask_additive T₂.cast d).app_iSup]
      refine iSup_le fun b => ?_
      rw [(boxMask_additive T₂.cast d).app_iSup]
      refine iSup_le fun hba => ?_
      rw [boxMask_box_encode hd b]
      by_cases hdb : D b
      · rw [ite_eq_left hdb]
        exact le_iSup_of_le b (le_iSup_of_le ⟨hdb, a, hpa, hba⟩ le_rfl)
      · rw [ite_eq_right hdb]; exact embed_bot_le _
    · refine iSup_le fun b => iSup_le fun ⟨hdb, a, hpa, hba⟩ => ?_
      refine le_iSup_of_le a ?_
      rw [(bindC_additive trans).app_iSup, (boxMask_additive T₂.cast d).app_iSup]
      refine le_iSup_of_le hpa ?_
      rw [bindC_box, ht.valid (T₁.encode a) a (testable_testOn_encode T₁ a) (testable_cast_encode T₁ a)]
      rw [(boxMask_additive T₂.cast d).app_iSup]
      refine le_iSup_of_le b ?_
      rw [(boxMask_additive T₂.cast d).app_iSup]
      refine le_iSup_of_le hba ?_
      rw [boxMask_box_encode hd b, ite_eq_left hdb]
  unfold diamondOp
  rw [henum]
  exact classifies_pureBoxes T₂ _

/-- Exact classification of `boxOp` for a masked transition `comp (boxMask T₂.cast d) (bindC trans)`:
accepts `a : α` iff `∀ b : β, D b → R b a → Q b`. -/
theorem classifies_boxOp_masked {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {D Q : β → Prop} {R : β → α → Prop} {d q trans : Completion}
    (hd : Classifies T₂.toTestable D d) (hq : Classifies T₂.toTestable Q q)
    (ht : RepresentsTrans₂ T₁.toTestable T₂.toTestable R trans) :
    Classifies T₁.toTestable (fun a => ∀ b : β, D b → R b a → Q b)
      (boxOp T₁ T₂.toTestable (comp (boxMask T₂.cast d) (bindC trans)) q) := by
  let F := comp (boxMask T₂.cast d) (bindC trans)
  let W := ruleStep Set.univ F (toEnum T₂.toTestable q)
  let U := domStates T₁.toTestable (fun a => ∀ b : β, D b → R b a → Q b)
  have hmask_trans (x : Behavior) (a : α)
      (hv : ap T₁.testOn x = Algebra.denote Term.identity) (hc : ap T₁.cast x = T₁.encode a) :
      app (boxMask T₂.cast d) (app trans (embed x)) =
        ⨆ b : β, ⨆ (_ : R b a),
          @ite _ (D b) (Classical.propDecidable _) (embed (Behavior.box (T₂.encode b))) BOT := by
    rw [ht.valid x a hv hc, (boxMask_additive T₂.cast d).app_iSup]
    refine iSup_congr fun b => ?_
    rw [(boxMask_additive T₂.cast d).app_iSup]
    refine iSup_congr fun _ => boxMask_box_encode hd b
  have hWU : W = U := by
    apply le_antisymm
    · apply ruleStep_le.mpr
      intro y _ hy
      rw [toEnum_eq_pureBoxes hq] at hy
      refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
      have hb : app (boxMask T₂.cast d) (app (embed (ap Behavior.rawBoox b.val)) trans) ≤
          pureBoxes T₂.toTestable Q := by
        have h1 := (app_mono le_rfl b.property).trans hy
        simpa only [F, comp_apply, bindC_apply, app_embed] using h1
      refine ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans (boox_le ?_ ?_)
      · intro htop
        rw [htop, top_apply, boxMask_top] at hb
        exact pureBoxes_proper T₂.toTestable Q hb
      · intro u hu
        have hbu : app (embed (Behavior.box u)) trans ≤ app (embed (ap Behavior.rawBoox b.val)) trans :=
          app_mono ((embed_le_iff _ _).mpr hu) le_rfl
        have hbox_u : app (embed (Behavior.box u)) trans = app trans (embed u) := by
          approximate_completion; exact Behavior.box_apply _ _
        rw [hbox_u] at hbu
        have hmu : app (boxMask T₂.cast d) (app trans (embed u)) ≤ pureBoxes T₂.toTestable Q :=
          (app_mono le_rfl hbu).trans hb
        rcases testable_cases T₁.toTestable u with hbot | ⟨a, hv, hc⟩ | htop
        · exact le_sup_of_le_left (le_iSup_of_le u (le_iSup_of_le hbot le_rfl))
        · rw [hmask_trans u a hv hc] at hmu
          have hQa : ∀ b : β, D b → R b a → Q b := by
            intro c hdc hca
            have hmem : embed (Behavior.box (T₂.encode c)) ≤ pureBoxes T₂.toTestable Q :=
              le_trans (le_iSup_of_le c (le_iSup_of_le hca (by rw [ite_eq_left hdc]))) hmu
            exact (mem_pureBoxes T₂ Q c).mp hmem
          exact ((embed_le_iff _ _).mpr (Behavior.app_mono le_rfl
            ((T₁.isClosure.extensive u).trans_eq hc))).trans ((mem_domStates T₁ _ a).mpr hQa)
        · rw [ht.top u htop, boxMask_top] at hmu
          exact (pureBoxes_proper T₂.toTestable Q hmu).elim
    · refine sup_le ?_ ?_
      · refine enumeration_le.mpr fun x hx => ruleStep_le.mp le_rfl _ (Set.mem_univ _) ?_
        rw [comp_apply, bindC_box, ht.bot x hx, (boxMask_additive T₂.cast d).bot]
        exact embed_bot_le _
      · refine iSup_le fun a => iSup_le fun hQa => ruleStep_le.mp le_rfl _ (Set.mem_univ _) ?_
        rw [comp_apply, bindC_box, hmask_trans (T₁.encode a) a
          (testable_testOn_encode T₁.toTestable a) (testable_cast_encode T₁.toTestable a),
          toEnum_eq_pureBoxes hq]
        refine iSup_le fun b => iSup_le fun hba => ?_
        by_cases hdb : D b
        · rw [ite_eq_left hdb]
          exact (mem_pureBoxes T₂ Q b).mpr (hQa b hdb hba)
        · rw [ite_eq_right hdb]; exact embed_bot_le _
  unfold boxOp
  change Classifies T₁.toTestable _ (app (embed (classifyEnum T₁)) W)
  rw [hWU]
  exact classifies_domStates T₁ _

/-- **Classification Galois Adjunction (`diamondOp ⊣ boxOp`):**
for any masked transition `F = comp (boxMask T₂.cast d) (bindC trans)` and any
classifications `p` on `T₁` and `q` on `T₂`,
`diamondOp T₁ T₂ F p ≤ q ↔ p ≤ boxOp T₁ T₂ F q`. -/
theorem diamondOp_boxOp_adjunction {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {D Q : β → Prop} {R : β → α → Prop} {p d q trans : Completion}
    (hp : Classifies T₁.toTestable P p) (hd : Classifies T₂.toTestable D d)
    (hq : Classifies T₂.toTestable Q q)
    (ht : RepresentsTrans₂ T₁.toTestable T₂.toTestable R trans) :
    diamondOp T₁.toTestable T₂ (comp (boxMask T₂.cast d) (bindC trans)) p ≤ q ↔
      p ≤ boxOp T₁ T₂.toTestable (comp (boxMask T₂.cast d) (bindC trans)) q := by
  rw [← (classifies_diamondOp_masked hp hd ht).le_iff hq,
    ← hp.le_iff (classifies_boxOp_masked hd hq ht)]
  constructor
  · intro h a hpa b hdb hba
    exact h b ⟨hdb, a, hpa, hba⟩
  · intro h b ⟨hdb, a, hpa, hba⟩
    exact h a hpa b hdb hba

/-- Unmasked transition special case (`d = embed T₂.testOn`):
`diamondOp` classifies `∃ a, P a ∧ R b a`, `boxOp` classifies `∀ b, R b a → Q b`. -/
theorem classifies_diamondOp_unmasked {α β : Type} {T₁ : Testable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {R : β → α → Prop} {p trans : Completion}
    (hp : Classifies T₁ P p) (ht : RepresentsTrans₂ T₁ T₂.toTestable R trans) :
    Classifies T₂.toTestable (fun b => ∃ a : α, P a ∧ R b a)
      (diamondOp T₁ T₂ (comp (boxMask T₂.cast (embed T₂.testOn)) (bindC trans)) p) := by
  have h := classifies_diamondOp_masked hp (classifies_testOn T₂.toTestable) ht
  have heq : (fun b => True ∧ ∃ a : α, P a ∧ R b a) = (fun b => ∃ a : α, P a ∧ R b a) := by
    funext b; exact true_and _
  rwa [heq] at h

theorem classifies_boxOp_unmasked {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {Q : β → Prop} {R : β → α → Prop} {q trans : Completion}
    (hq : Classifies T₂.toTestable Q q) (ht : RepresentsTrans₂ T₁.toTestable T₂.toTestable R trans) :
    Classifies T₁.toTestable (fun a => ∀ b : β, R b a → Q b)
      (boxOp T₁ T₂.toTestable (comp (boxMask T₂.cast (embed T₂.testOn)) (bindC trans)) q) := by
  have h := classifies_boxOp_masked (classifies_testOn T₂.toTestable) hq ht
  have heq : (fun a => ∀ b : β, True → R b a → Q b) = (fun a => ∀ b : β, R b a → Q b) := by
    funext a; exact propext ⟨fun h b hba => h b trivial hba, fun h b _ hba => h b hba⟩
  rwa [heq] at h

/-! ## Purely algebraic `IG` characterization (quantifier-free!) -/

/-- Relativized universal predecessor modality `Box_{d, trans}(q)` on `T`. -/
def boxRel {α : Type} (T : DiscreteTestable α) (d trans q : Completion) : Completion :=
  boxOp T T.toTestable (comp (boxMask T.cast d) (bindC trans)) q

theorem classifies_boxRel {α : Type} {T : DiscreteTestable α} {P Q : α → Prop} {R : α → α → Prop}
    {d trans q : Completion} (hd : Classifies T.toTestable P d) (hq : Classifies T.toTestable Q q)
    (ht : RepresentsTrans T.toTestable R trans) :
    Classifies T.toTestable (fun x => ∀ y : α, P y → R y x → Q y) (boxRel T d trans q) :=
  classifies_boxOp_masked hd hq ht.to₂

/-- **Algebraic `IG` Fixed-Point Equation (2 variables, quantifier-free):**
`S d (boxRel T d trans (igClass T d trans)) = igClass T d trans`. -/
theorem igClass_box_eq {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) :
    app (app S d) (boxRel T d trans (igClass T d trans)) = igClass T d trans := by
  have hig := classifies_igClass hd ht
  have hbox := classifies_boxRel hd hig ht
  have hlhs := hd.and hbox
  have heq : (fun x => P x ∧ ∀ y : α, P y → R y x → AccIn P R y) = AccIn P R := by
    funext x
    exact propext ⟨fun ⟨hpx, hinv⟩ => AccIn.intro x hpx hinv, fun h => ⟨h.mem, h.inv⟩⟩
  rw [heq] at hlhs
  exact hlhs.unique hig

/-- **Algebraic `IG` Closure (2 variables, quantifier-free):**
`S d (boxRel T d trans (igClass T d trans)) ≤ igClass T d trans`. -/
theorem igClass_box_closed {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) :
    app (app S d) (boxRel T d trans (igClass T d trans)) ≤ igClass T d trans :=
  (igClass_box_eq hd ht).le

/-- **Algebraic `IG` Induction (3 variables, quantifier-free!):**
replaces the quantified progressiveness premise of `igClass_induct` with the
single combinator inequality `S d (boxRel T d trans q) ≤ q → igClass T d trans ≤ q`. -/
theorem igClass_box_induct {α : Type} {T : DiscreteTestable α} {P Q : α → Prop} {R : α → α → Prop}
    {d trans q : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) (hq : Classifies T.toTestable Q q)
    (hprog : app (app S d) (boxRel T d trans q) ≤ q) :
    igClass T d trans ≤ q := by
  have hstep := ((hd.and (classifies_boxRel hd hq ht)).le_iff hq).mpr hprog
  exact (igClass_induct hd ht hq fun x hpx hall => hstep x ⟨hpx, hall⟩).1

/-! ## Algebraic Peano induction derived directly from `igClass_box_induct` -/

/-- Singleton classification of `0` on `Nat`. -/
def zeroClass : Completion :=
  app (embed (classifyEnum DiscreteTestable.nat)) (embed (Behavior.box (num 0)))

theorem classifies_zeroClass :
    Classifies DiscreteTestable.nat.toTestable (fun n : ℕ => n = 0) zeroClass := by
  have hbox : embed (Behavior.box (num 0)) =
      pureBoxes DiscreteTestable.nat.toTestable (fun n : ℕ => n = 0) := by
    apply le_antisymm
    · refine le_iSup_of_le 0 (le_iSup_of_le rfl ?_)
      change embed (Behavior.box (num 0)) ≤ embed (Behavior.box (numeral 0))
      rw [Reach.numeral_eq]
    · refine iSup_le fun n => iSup_le fun hn => ?_
      subst hn
      change embed (Behavior.box (numeral 0)) ≤ embed (Behavior.box (num 0))
      rw [Reach.numeral_eq]
  unfold zeroClass
  rw [hbox]
  exact classifies_pureBoxes DiscreteTestable.nat (fun n : ℕ => n = 0)

/-- Transition for the predecessor relation `fun i n => n = i + 1` on `Nat`. -/
def natPredTrans : Completion :=
  transOfRel DiscreteTestable.nat (fun i n : ℕ => n = i + 1)

theorem igClass_natPred_eq_top :
    igClass DiscreteTestable.nat (embed Testable.nat.testOn) natPredTrans =
      embed Testable.nat.testOn := by
  have hig := classifies_igClass (classifies_testOn Testable.nat)
    (representsTrans_transOfRel DiscreteTestable.nat (fun i n : ℕ => n = i + 1))
  have hall : AccIn (fun _ => True) (fun i n : ℕ => n = i + 1) = fun _ => True := by
    funext n
    exact propext ⟨fun _ => trivial, fun _ =>
      accIn_iff_acc.mpr ⟨trivial,
        Subrelation.wf (r := fun i n : ℕ => n = i + 1) (fun h => h.2.2) wf_natPred |>.apply n⟩⟩
  rw [hall] at hig
  exact hig.unique (classifies_testOn Testable.nat)

/-- **Algebraic Peano Induction (quantifier-free!):**
from `zeroClass ≤ q` and `q ≤ pullbackClass nat R q`, derives `nat.testOn ≤ q`
purely from `igClass_box_induct`. -/
theorem nat_algebraic_induct {Q : ℕ → Prop} {q : Completion}
    (hq : Classifies Testable.nat Q q)
    (hbase : zeroClass ≤ q)
    (hstep : q ≤ pullbackClass Testable.nat INR q) :
    embed Testable.nat.testOn ≤ q := by
  rw [← igClass_natPred_eq_top]
  apply igClass_box_induct (classifies_testOn Testable.nat)
    (representsTrans_transOfRel DiscreteTestable.nat (fun i n : ℕ => n = i + 1)) hq
  have hQ0 : Q 0 := ((classifies_zeroClass.le_iff hq).mpr hbase) 0 rfl
  have hR_succ (n : ℕ) : app INR (embed (Testable.nat.encode n)) = embed (Testable.nat.encode (n + 1)) := by
    change app INR (embed (numeral n)) = embed (numeral (n + 1))
    rw [Reach.numeral_eq, Reach.numeral_eq, app_embed]; rfl
  have hQs : ∀ n : ℕ, Q n → Q (n + 1) :=
    ((hq.le_iff (classifies_pullback hq hR_succ)).mpr hstep)
  rw [← ((classifies_testOn Testable.nat).and
    (classifies_boxRel (classifies_testOn Testable.nat) hq
      (representsTrans_transOfRel DiscreteTestable.nat (fun i n : ℕ => n = i + 1)))).le_iff hq]
  intro n ⟨_, hpre⟩
  cases n with
  | zero => exact hQ0
  | succ n => exact hQs n (hpre n trivial rfl)

end Hstar.Observation.Completion
