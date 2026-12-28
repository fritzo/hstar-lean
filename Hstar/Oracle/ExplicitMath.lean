module

public import Hstar.Oracle.RestrictedDomain
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Relativized inductive generation `IG(D, r)` and dependent sums `DJOIN`

Interprets the core classification constructors of Feferman's explicit
mathematics (`EM_0 + J + IG`) inside `Hstar.Observation.Completion`:

- Relativized inductive generation `igClass T d trans` produces a classification
  of the same kind as `d` (`Classifies T (AccIn P R)`), enabling arbitrary
  iteration `IG(IG(D, r), s)` and localized `WFIX` elimination.
- Dependent sum `djoin` / `djoinOn` realizes `Σ_{x ∈ D} E_x` without requiring
  `E_x` to be well-behaved outside `D`, and `familyOf` internalizes arbitrary
  mathematical families `a ↦ IG(E_a, r_a)` into `Completion` to form nested
  sums `Σ_{x ∈ D} IG(E_x, r_x)` and outer inductive generations over them.
- Instantiates an infinitely branching Brouwer-ordinal relation with a genuine
  limit node `ω` having infinitely many distinct accessible predecessors.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)
open Restricted

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Complete join preservation of additive maps -/

/-- Every additive map in `Completion` preserves arbitrary suprema via its
Galois right adjoint `ruleStep`. -/
theorem Additive.app_iSup {ι : Sort*} {f : Completion} (hf : Additive f) (g : ι → Completion) :
    app f (⨆ i, g i) = ⨆ i, app f (g i) := by
  refine le_antisymm ?_ (iSup_le fun i => app_mono le_rfl (le_iSup g i))
  rw [hf.adjunction]
  exact iSup_le fun i => (hf.adjunction _ _).mp (le_iSup (fun j => app f (g j)) i)

/-! ## Relativized accessibility `AccIn P R` -/

/-- Relativized accessible part of `R` restricted to `P`: the least subset of
`P` closed under adding `x ∈ P` once all `R`-predecessors of `x` in `P` belong. -/
inductive AccIn {α : Type} (P : α → Prop) (R : α → α → Prop) : α → Prop
  | intro (x : α) : P x → (∀ y : α, P y → R y x → AccIn P R y) → AccIn P R x

theorem AccIn.mem {α : Type} {P : α → Prop} {R : α → α → Prop} {x : α} (h : AccIn P R x) :
    P x := by
  cases h with | intro _ hp _ => exact hp

theorem AccIn.inv {α : Type} {P : α → Prop} {R : α → α → Prop} {x : α} (h : AccIn P R x) :
    ∀ y : α, P y → R y x → AccIn P R y := by
  cases h with | intro _ _ hinv => exact hinv

/-- Relativized accessibility coincides with membership in `P` plus accessibility
in the restricted relation `fun y z => P y ∧ P z ∧ R y z`. -/
theorem accIn_iff_acc {α : Type} {P : α → Prop} {R : α → α → Prop} {x : α} :
    AccIn P R x ↔ P x ∧ Acc (fun y z => P y ∧ P z ∧ R y z) x := by
  constructor
  · intro h
    induction h with
    | intro x hp _ ih =>
      exact ⟨hp, Acc.intro x fun y ⟨hpy, _, hyx⟩ => (ih y hpy hyx).2⟩
  · rintro ⟨hp, ha⟩
    induction ha with
    | intro x _ ih =>
      exact AccIn.intro x hp fun y hpy hyx => ih y ⟨hpy, hp, hyx⟩ hpy

/-! ## Box masking and completed prerequisite transitions -/

/-- Entry handler for `boxMask`: `d y ↦ d y (box (cast y))`. -/
def boxMaskEntry (cast : Behavior) : Behavior :=
  lam2 (v1 ⋆ v0 ⋆ (cst (Algebra.denote .box) ⋆ (cst cast ⋆ v0)))

/-- Pure SKJ combinator masking a boxed enumeration by a classification `d`. -/
def boxMaskProg (cast : Behavior) : Behavior :=
  lam2 (cst Behavior.rawBoox ⋆ v0 ⋆ (cst (boxMaskEntry cast) ⋆ v1))

def boxMask (cast : Behavior) (d : Completion) : Completion :=
  app (embed (boxMaskProg cast)) d

theorem boxMask_apply (cast : Behavior) (d z : Completion) :
    app (boxMask cast d) z =
      app (app (embed Behavior.rawBoox) z) (app (embed (boxMaskEntry cast)) d) := by
  unfold boxMask
  approximate_completion
  unfold boxMaskProg; beta

theorem boxMask_additive (cast : Behavior) (d : Completion) : Additive (boxMask cast d) := by
  constructor
  · rw [boxMask_apply, app_embed, Behavior.rawBoox_bot, bot_apply]
  · intro x y
    rw [boxMask_apply, boxMask_apply, boxMask_apply]
    have hjoin : app (embed Behavior.rawBoox) (x ⊔ y) =
        app (embed Behavior.rawBoox) x ⊔ app (embed Behavior.rawBoox) y := by
      approximate_completion; exact Behavior.rawBoox_preservesJoin _ _
    rw [hjoin, sup_app]

theorem boxMask_top (cast : Behavior) (d : Completion) :
    app (boxMask cast d) TOP = TOP := by
  rw [boxMask_apply, app_embed]
  have htop : ap Behavior.rawBoox Top.top = Top.top :=
    _root_.le_top.antisymm (Behavior.rawBoox_extensive Top.top)
  rw [htop, top_apply]

theorem boxMask_box_encode {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) (a : α) :
    app (boxMask T.cast d) (embed (Behavior.box (T.encode a))) =
      @ite _ (P a) (Classical.propDecidable _) (embed (Behavior.box (T.encode a))) BOT := by
  rw [boxMask_apply, app_embed, Behavior.rawBoox_box]
  have hbox (f : Completion) (x : Behavior) : app (embed (Behavior.box x)) f = app f (embed x) := by
    approximate_completion; exact Behavior.box_apply _ _
  have hent (x : Behavior) :
      app (app (embed (boxMaskEntry T.cast)) d) (embed x) =
        app (app d (embed x)) (embed (Behavior.box (ap T.cast x))) := by
    approximate_completion; unfold boxMaskEntry; beta
  rw [hbox, hent, hd.encode a, testable_cast_encode T a]
  by_cases hp : P a
  · rw [ite_eq_left hp, ite_eq_left hp, identity_apply]
  · rw [ite_eq_right hp, ite_eq_right hp, bot_apply]

/-- Completed version of `Bind.bind`, allowing an arbitrary completed transition
`trans : Completion` (not necessarily pure). -/
def bindCProg : Behavior := lam2 (cst Behavior.rawBoox ⋆ v0 ⋆ v1)

def bindC (trans : Completion) : Completion :=
  app (embed bindCProg) trans

theorem bindC_apply (trans z : Completion) :
    app (bindC trans) z = app (app (embed Behavior.rawBoox) z) trans := by
  unfold bindC; approximate_completion; unfold bindCProg; beta

theorem bindC_additive (trans : Completion) : Additive (bindC trans) := by
  constructor
  · rw [bindC_apply, app_embed, Behavior.rawBoox_bot, bot_apply]
  · intro x y
    rw [bindC_apply, bindC_apply, bindC_apply]
    have hjoin : app (embed Behavior.rawBoox) (x ⊔ y) =
        app (embed Behavior.rawBoox) x ⊔ app (embed Behavior.rawBoox) y := by
      approximate_completion; exact Behavior.rawBoox_preservesJoin _ _
    rw [hjoin, sup_app]

theorem bindC_box (trans : Completion) (x : Behavior) :
    app (bindC trans) (embed (Behavior.box x)) = app trans (embed x) := by
  rw [bindC_apply, app_embed, Behavior.rawBoox_box]
  approximate_completion; exact Behavior.box_apply _ _

/-- A completed transition `trans` represents the predecessor relation `R` on `T`
if it maps partial inputs to `BOT`, invalid inputs to `TOP`, and each canonical
input `a` to the boxed join of its `R`-predecessors. -/
structure RepresentsTrans {α : Type} (T : Testable α) (R : α → α → Prop)
    (trans : Completion) : Prop where
  bot : ∀ x : Behavior, ap T.testOn x = ⊥ → app trans (embed x) = BOT
  valid : ∀ (x : Behavior) (a : α),
    ap T.testOn x = Algebra.denote Term.identity → ap T.cast x = T.encode a →
    app trans (embed x) = ⨆ y : α, ⨆ (_ : R y a), embed (Behavior.box (T.encode y))
  top : ∀ x : Behavior, ap T.testOn x = Top.top → app trans (embed x) = TOP

/-- Canonical completed transition realizing any mathematical relation `R` on a
`DiscreteTestable` base `T`. -/
def transRowProg {α : Type} (T : DiscreteTestable α) : Behavior :=
  lam3 (cst (domLookup T) ⋆ v2 ⋆ v0 ⋆ v1)

def transOfRel {α : Type} (T : DiscreteTestable α) (R : α → α → Prop) : Completion :=
  app (embed (lam2 (cst T.testOn ⋆ v0 ⋆ (v1 ⋆ (cst T.cast ⋆ v0)))))
    (⨆ a : α, app (app (embed (transRowProg T)) (embed (T.encode a)))
      (⨆ y : α, ⨆ (_ : R y a), embed (Behavior.box (T.encode y))))

theorem representsTrans_transOfRel {α : Type} (T : DiscreteTestable α) (R : α → α → Prop) :
    RepresentsTrans T.toTestable R (transOfRel T R) := by
  have hwrap (f : Completion) (x : Behavior) :
      app (app (embed (lam2 (cst T.testOn ⋆ v0 ⋆ (v1 ⋆ (cst T.cast ⋆ v0))))) f) (embed x) =
        app (embed (ap T.testOn x)) (app f (embed (ap T.cast x))) := by
    approximate_completion; beta
  have hrow (a : α) (v : Completion) (x : Behavior) :
      app (app (app (embed (transRowProg T)) (embed (T.encode a))) v) (embed x) =
        app (embed (ap (ap (domLookup T) (T.encode a)) x)) v := by
    approximate_completion; unfold transRowProg; beta
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold transOfRel
    rw [hwrap, hx, bot_apply]
  · intro x a hv hc
    unfold transOfRel
    rw [hwrap, hv, hc, identity_apply, iSup_app_embed]
    refine le_antisymm (iSup_le fun b => ?_) ?_
    · rw [hrow, domLookup_encode]
      by_cases hba : b = a
      · subst hba; rw [ite_eq_left rfl, identity_apply]
      · rw [ite_eq_right hba, bot_apply]; exact embed_bot_le _
    · refine le_iSup_of_le a ?_
      rw [hrow, domLookup_encode, ite_eq_left rfl, identity_apply]
  · intro x hx
    unfold transOfRel
    rw [hwrap, hx, top_apply]

/-! ## Relativized inductive generation `IG(D, r)` -/

/-- Relativized accessible boxed enumeration for classification `d` and transition `trans`. -/
def igEnum {α : Type} (T : Testable α) (d trans : Completion) : Completion :=
  inductiveSup Set.univ (comp (boxMask T.cast d) (bindC trans))

/-- Relativized inductive generation `IG(d, trans)` producing a classification of
the exact same kind as `d`: `S d (classifyEnum T (igEnum T d trans))`. -/
def igClass {α : Type} (T : DiscreteTestable α) (d trans : Completion) : Completion :=
  app (app S d) (app (embed (classifyEnum T)) (igEnum T.toTestable d trans))

/-- Exact characterization of `igEnum`: it contains all partial boxes plus every
canonical `x` whose `R`-predecessors inside `P` are all in `AccIn P R`. -/
theorem igEnum_eq_domStates {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) :
    igEnum T.toTestable d trans =
      domStates T.toTestable (fun x => ∀ y : α, P y → R y x → AccIn P R y) := by
  let f := comp (boxMask T.cast d) (bindC trans)
  let Q : α → Prop := fun x => ∀ y : α, P y → R y x → AccIn P R y
  let U := domStates T.toTestable Q
  have hmask_trans (x : Behavior) (a : α)
      (hv : ap T.testOn x = Algebra.denote Term.identity) (hc : ap T.cast x = T.encode a) :
      app (boxMask T.cast d) (app trans (embed x)) =
        ⨆ y : α, ⨆ (_ : R y a),
          @ite _ (P y) (Classical.propDecidable _) (embed (Behavior.box (T.encode y))) BOT := by
    rw [ht.valid x a hv hc, (boxMask_additive T.cast d).app_iSup]
    refine iSup_congr fun y => ?_
    rw [(boxMask_additive T.cast d).app_iSup]
    refine iSup_congr fun _ => ?_
    exact boxMask_box_encode hd y
  apply le_antisymm
  · -- `igEnum ≤ U`: show `U` is `f`-closed.
    apply sInf_le
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    have hb : app f (embed b.val) ≤ U := (app_mono le_rfl b.property).trans hy
    have hbb : app (boxMask T.cast d) (app (embed (ap Behavior.rawBoox b.val)) trans) ≤ U := by
      simpa only [f, comp_apply, bindC_apply, app_embed] using hb
    refine ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans (boox_le ?_ ?_)
    · intro htop
      rw [htop, top_apply, boxMask_top] at hbb
      exact domStates_proper T.toTestable Q hbb
    · intro u hu
      have hbu : app (embed (Behavior.box u)) trans ≤ app (embed (ap Behavior.rawBoox b.val)) trans :=
        app_mono ((embed_le_iff _ _).mpr hu) le_rfl
      have hbox_u : app (embed (Behavior.box u)) trans = app trans (embed u) := by
        approximate_completion; exact Behavior.box_apply _ _
      rw [hbox_u] at hbu
      have hmu : app (boxMask T.cast d) (app trans (embed u)) ≤ U :=
        (app_mono le_rfl hbu).trans hbb
      rcases testable_cases T.toTestable u with hbot | ⟨a, hv, hc⟩ | htop
      · exact le_sup_of_le_left (le_iSup_of_le u (le_iSup_of_le hbot le_rfl))
      · rw [hmask_trans u a hv hc] at hmu
        have hQa : Q a := by
          intro z hpz hza
          have hmem : embed (Behavior.box (T.encode z)) ≤ U := by
            refine le_trans ?_ hmu
            refine le_iSup_of_le z (le_iSup_of_le hza ?_)
            rw [ite_eq_left hpz]
          exact AccIn.intro z hpz ((mem_domStates T Q z).mp hmem)
        exact ((embed_le_iff _ _).mpr (Behavior.app_mono le_rfl
          ((T.isClosure.extensive u).trans_eq hc))).trans ((mem_domStates T Q a).mpr hQa)
      · rw [ht.top u htop, boxMask_top] at hmu
        exact (domStates_proper T.toTestable Q hmu).elim
  · -- `U ≤ igEnum`: partials enter directly; accessible elements enter by `AccIn` induction.
    have hAcc : ∀ a : α, AccIn P R a → embed (Behavior.box (T.encode a)) ≤ igEnum T.toTestable d trans := by
      intro a ha
      induction ha with
      | intro a _ _ ih =>
        apply inductiveSup_closed _ _ _ (Set.mem_univ _)
        rw [comp_apply, bindC_box, hmask_trans (T.encode a) a
          (testable_testOn_encode T.toTestable a) (testable_cast_encode T.toTestable a)]
        refine iSup_le fun y => iSup_le fun hya => ?_
        by_cases hpy : P y
        · rw [ite_eq_left hpy]; exact ih y hpy hya
        · rw [ite_eq_right hpy]; exact embed_bot_le _
    refine sup_le ?_ ?_
    · refine enumeration_le.mpr fun x hx => inductiveSup_closed _ _ _ (Set.mem_univ _) ?_
      rw [comp_apply, bindC_box, ht.bot x hx, (boxMask_additive T.cast d).bot]
      exact embed_bot_le _
    · refine iSup_le fun a => iSup_le fun hQa => inductiveSup_closed _ _ _ (Set.mem_univ _) ?_
      rw [comp_apply, bindC_box, hmask_trans (T.encode a) a
        (testable_testOn_encode T.toTestable a) (testable_cast_encode T.toTestable a)]
      refine iSup_le fun y => iSup_le fun hya => ?_
      by_cases hpy : P y
      · rw [ite_eq_left hpy]; exact hAcc y (hQa y hpy hya)
      · rw [ite_eq_right hpy]; exact embed_bot_le _

/-- **IG Formation:** `igClass T d trans` classifies `AccIn P R` on `T`, returning
a classification of the exact same kind as `d`. -/
theorem classifies_igClass {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) :
    Classifies T.toTestable (AccIn P R) (igClass T d trans) := by
  have h1 : Classifies T.toTestable (fun x => P x ∧ ∀ y, P y → R y x → AccIn P R y)
      (igClass T d trans) := by
    unfold igClass
    rw [igEnum_eq_domStates hd ht]
    exact hd.and (classifies_domStates T _)
  have heq : (fun x => P x ∧ ∀ y, P y → R y x → AccIn P R y) = AccIn P R := by
    funext x
    exact propext ⟨fun ⟨hp, hinv⟩ => AccIn.intro x hp hinv, fun h => ⟨h.mem, h.inv⟩⟩
  rwa [heq] at h1

/-- **IG Inclusion:** `IG(d, trans) ≤ d`. -/
theorem igClass_le {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) :
    igClass T d trans ≤ d :=
  ((classifies_igClass hd ht).le_iff hd).mp fun _ h => h.mem

/-- **IG Closure (Introduction):** if `x ∈ d` and all `R`-predecessors of `x` in `d`
are accepted by `IG(d, trans)`, then `x` is accepted by `IG(d, trans)`. -/
theorem igClass_closed {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) {x : α} (hx : P x)
    (hpre : ∀ y : α, P y → R y x → app (igClass T d trans) (embed (T.encode y)) = I) :
    app (igClass T d trans) (embed (T.encode x)) = I := by
  have hig := classifies_igClass hd ht
  rw [hig.encode x, ite_eq_left]
  refine AccIn.intro x hx fun y hpy hyx => ?_
  by_contra hna
  have h := hpre y hpy hyx
  rw [hig.encode y, ite_eq_right hna] at h
  exact Hstar.Plotkin.idB_ne_bot (embedding.injective h.symm)

/-- **IG Classification Induction (Elimination):** any `R`-inductive classification
`c` on `d` bounds `IG(d, trans)` (and its domain guard). -/
theorem igClass_induct {α : Type} {T : DiscreteTestable α} {P Q : α → Prop} {R : α → α → Prop}
    {d trans c : Completion} (hd : Classifies T.toTestable P d)
    (ht : RepresentsTrans T.toTestable R trans) (hc : Classifies T.toTestable Q c)
    (hind : ∀ x : α, P x → (∀ y : α, P y → R y x → Q y) → Q x) :
    igClass T d trans ≤ c ∧ guardOp T.cast (igClass T d trans) ≤ guardOp T.cast c := by
  have hsub : ∀ x : α, AccIn P R x → Q x := by
    intro x ha
    induction ha with
    | intro x hpx _ ih => exact hind x hpx ih
  exact ⟨((classifies_igClass hd ht).le_iff hc).mp hsub,
    ((classifies_igClass hd ht).guard_mono_iff hc).mpr hsub⟩

/-- Pure SKJ combinator restricting a semiboolean relation `rel` to pairs inside `d`. -/
def relInProg : Behavior := lam4 (v3 ⋆ v1 ⋆ (v3 ⋆ v0 ⋆ (v2 ⋆ v1 ⋆ v0)))

def relIn (d rel : Completion) : Completion :=
  app (app (embed relInProg) d) rel

theorem representsRel_relIn {α : Type} {T : Testable α} {P : α → Prop} {R : α → α → Prop}
    {d rel : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T R rel) :
    RepresentsRel T (fun y x => P y ∧ P x ∧ R y x) (relIn d rel) := by
  have happ (y x : Behavior) :
      app (app (relIn d rel) (embed y)) (embed x) =
        app (app d (embed y)) (app (app d (embed x)) (app (app rel (embed y)) (embed x))) := by
    unfold relIn; approximate_completion; unfold relInProg; beta
  intro y x
  rw [happ, hd.encode y, hd.encode x, hrel y x]
  by_cases hpy : P y
  · rw [ite_eq_left hpy, identity_apply]
    by_cases hpx : P x
    · rw [ite_eq_left hpx, identity_apply]
      by_cases hyx : R y x
      · rw [ite_eq_left hyx, ite_eq_left ⟨hpy, hpx, hyx⟩]
      · rw [ite_eq_right hyx, ite_eq_right (fun h => hyx h.2.2)]
    · rw [ite_eq_right hpx, bot_apply, ite_eq_right (fun h => hpx h.2.1)]
  · rw [ite_eq_right hpy, bot_apply, ite_eq_right (fun h => hpy h.1)]

/-- **IG Program Elimination (Localized `WFIX` on `IG(d, trans)`):**
restricted recursion along `relIn d rel` is unique on `IG(d, trans)` without
assuming global well-foundedness of `R`. -/
theorem igClass_fix_unique {α : Type} {T : DiscreteTestable α} {P : α → Prop} {R : α → α → Prop}
    {d trans rel s a : Completion}
    (hd : Classifies T.toTestable P d) (ht : RepresentsTrans T.toTestable R trans)
    (hrel : RepresentsRel T.toTestable R rel)
    (ha : app (guardOp T.cast (igClass T d trans)) a =
      app (guardOp T.cast (igClass T d trans))
        (app (op (filterRel T.toTestable (relIn d rel)) s)
          (app (guardOp T.cast (igClass T d trans)) a))) :
    app (guardOp T.cast (igClass T d trans)) a =
      fix (filterRel T.toTestable (relIn d rel))
        (app (guardOp T.cast (igClass T d trans)) s) :=
  guard_fix_unique (classifies_igClass hd ht) (representsRel_relIn hd hrel)
    (fun _ hacc => (accIn_iff_acc.mp hacc).2) ha

/-- **Iterated `IG`:** feeding `igClass T d trans₁` directly into a second `igClass`
classifies `AccIn (AccIn P R₁) R₂`. -/
theorem classifies_igClass_iter {α : Type} {T : DiscreteTestable α} {P : α → Prop}
    {R₁ R₂ : α → α → Prop} {d trans₁ trans₂ : Completion}
    (hd : Classifies T.toTestable P d)
    (ht₁ : RepresentsTrans T.toTestable R₁ trans₁)
    (ht₂ : RepresentsTrans T.toTestable R₂ trans₂) :
    Classifies T.toTestable (AccIn (AccIn P R₁) R₂)
      (igClass T (igClass T d trans₁) trans₂) :=
  classifies_igClass (classifies_igClass hd ht₁) ht₂

/-! ## Dependent sum `DJOIN` and nested `Σ_{x ∈ D} IG(E_x, r_x)` -/

/-- One-line untyped dependent join combinator on `SEMI`-classifications:
`djoin d e p = d (p K) (e (p K) (p F))`. -/
def djoinProg : Behavior :=
  lam3 (v2 ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
    (v1 ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆ (v0 ⋆ cst Behavior.falseSelector)))

def djoin (d e : Completion) : Completion :=
  app (app (embed djoinProg) d) e

theorem djoin_pair (d e x y : Completion) :
    app (djoin d e) (pair x y) = app (app d x) (app (app e x) y) := by
  unfold djoin pair
  approximate_completion
  have h (u v p : Behavior) :
      ap (ap (ap djoinProg u) v) p =
        ap (ap u (ap p (Algebra.denote .k)))
          (ap (ap v (ap p (Algebra.denote .k))) (ap p Behavior.falseSelector)) := by
    unfold djoinProg; beta
  have hk (a b : Behavior) :
      ap (ap (ap (Algebra.denote Term.pair) a) b) (Algebra.denote Term.k) = a :=
    Behavior.pair_k_apply a b
  have hf (a b : Behavior) :
      ap (ap (ap (Algebra.denote Term.pair) a) b) Behavior.falseSelector = b :=
    Behavior.pair_false_apply a b
  rw [h, hk, hf]

/-- Exact pair membership law for untyped `SEMI`-valued `djoin` (holds for any `e`). -/
theorem djoin_pair_eq_id_iff {d e x y : Completion}
    (hd : app (embed Behavior.rawSemi) (app d x) = app d x) :
    app (djoin d e) (pair x y) = I ↔ app d x = I ∧ app (app e x) y = I := by
  rw [djoin_pair]
  rcases completed_semi_fixed_iff.mp hd with hb | hi | ht
  · rw [hb, bot_apply]
    constructor
    · intro h; exact (Hstar.Plotkin.idB_ne_bot (embedding.injective h.symm)).elim
    · rintro ⟨h, _⟩; exact (Hstar.Plotkin.idB_ne_bot (embedding.injective h.symm)).elim
  · rw [hi, identity_apply]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  · rw [ht, top_apply]
    constructor
    · intro h; exact (Hstar.TestingLogic.Verdict.identity_ne_top (embedding.injective h.symm)).elim
    · rintro ⟨h, _⟩
      exact (Hstar.TestingLogic.Verdict.identity_ne_top (embedding.injective h.symm)).elim

/-- Guarded dependent sum `Σ_{x ∈ D} E_x` on `Testable.prod T₁ T₂`. -/
def djoinOnProg {α β : Type} (T₁ : Testable α) (T₂ : Testable β) : Behavior :=
  lam3 (cst (Testable.prod T₁ T₂).testOn ⋆ v0 ⋆
    (cst djoinProg ⋆ v2 ⋆ v1 ⋆ (cst (Testable.prod T₁ T₂).cast ⋆ v0)))

def djoinOn {α β : Type} (T₁ : Testable α) (T₂ : Testable β) (d e : Completion) : Completion :=
  app (app (embed (djoinOnProg T₁ T₂)) d) e

theorem djoinOn_apply {α β : Type} (T₁ : Testable α) (T₂ : Testable β)
    (d e : Completion) (x : Behavior) :
    app (djoinOn T₁ T₂ d e) (embed x) =
      app (embed (ap (Testable.prod T₁ T₂).testOn x))
        (app (djoin d e) (embed (ap (Testable.prod T₁ T₂).cast x))) := by
  unfold djoinOn djoin
  approximate_completion
  unfold djoinOnProg; beta

/-- **DJOIN Formation:** `djoinOn T₁ T₂ d e` classifies `Σ_{a ∈ P} Q a` while
requiring `e (encode a)` to classify `Q a` *only* for `a` with `P a`. -/
theorem classifies_djoinOn {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {P : α → Prop} {Q : α → β → Prop} {d e : Completion}
    (hd : Classifies T₁ P d)
    (he : ∀ a : α, P a → Classifies T₂ (Q a) (app e (embed (T₁.encode a)))) :
    Classifies (Testable.prod T₁ T₂) (fun p => P p.1 ∧ Q p.1 p.2) (djoinOn T₁ T₂ d e) where
  bot x hx := by rw [djoinOn_apply, hx, bot_apply]
  valid x p hv hc := by
    rw [djoinOn_apply, hv, hc, identity_apply]
    have hp : embed ((Testable.prod T₁ T₂).encode p) =
        pair (embed (T₁.encode p.1)) (embed (T₂.encode p.2)) := by
      rw [pair, app_embed, app_embed]; rfl
    rw [hp, djoin_pair, hd.encode p.1]
    by_cases hpa : P p.1
    · rw [ite_eq_left hpa, identity_apply, (he p.1 hpa).encode p.2]
      by_cases hqb : Q p.1 p.2
      · rw [ite_eq_left hqb, ite_eq_left ⟨hpa, hqb⟩]
      · rw [ite_eq_right hqb, ite_eq_right (fun h => hqb h.2)]
    · rw [ite_eq_right hpa, bot_apply, ite_eq_right (fun h => hpa h.1)]
  top x hx := by rw [djoinOn_apply, hx, top_apply]

/-- Internalize any mathematical family `g : α → Completion` (such as an antitone
or iterated `IG` family `a ↦ igClass T₂ (E a) (trans a)`) as a completed map
in `Completion` over a `DiscreteTestable` index type `T`. -/
def familyOf {α : Type} (T : DiscreteTestable α) (g : α → Completion) : Completion :=
  ⨆ a : α, app (app (embed (transRowProg T)) (embed (T.encode a))) (g a)

theorem familyOf_encode {α : Type} (T : DiscreteTestable α) (g : α → Completion) (a : α) :
    app (familyOf T g) (embed (T.encode a)) = g a := by
  have hrow (b : α) (v : Completion) (x : Behavior) :
      app (app (app (embed (transRowProg T)) (embed (T.encode b))) v) (embed x) =
        app (embed (ap (ap (domLookup T) (T.encode b)) x)) v := by
    approximate_completion; unfold transRowProg; beta
  unfold familyOf
  rw [iSup_app_embed]
  refine le_antisymm (iSup_le fun b => ?_) ?_
  · rw [hrow, domLookup_encode]
    by_cases hba : b = a
    · subst hba; rw [ite_eq_left rfl, identity_apply]
    · rw [ite_eq_right hba, bot_apply]; exact embed_bot_le _
  · refine le_iSup_of_le a ?_
    rw [hrow, domLookup_encode, ite_eq_left rfl, identity_apply]

/-- **Nested `Σ_{x ∈ D} IG(E_x, r_x)`:** combining `djoinOn`, `familyOf`, and
`igClass` produces a single completed classification of `{(a, b) | P a ∧ AccIn (Q a) (R a) b}`. -/
theorem classifies_djoin_ig {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {Q : α → β → Prop} {R : α → β → β → Prop}
    {d : Completion} {E trans : α → Completion}
    (hd : Classifies T₁.toTestable P d)
    (hE : ∀ a : α, P a → Classifies T₂.toTestable (Q a) (E a))
    (hR : ∀ a : α, P a → RepresentsTrans T₂.toTestable (R a) (trans a)) :
    Classifies (DiscreteTestable.prod T₁ T₂).toTestable
      (fun p => P p.1 ∧ AccIn (Q p.1) (R p.1) p.2)
      (djoinOn T₁.toTestable T₂.toTestable d
        (familyOf T₁ fun a => igClass T₂ (E a) (trans a))) := by
  refine classifies_djoinOn (T₁ := T₁.toTestable) (T₂ := T₂.toTestable)
    (Q := fun a => AccIn (Q a) (R a)) hd fun a ha => ?_
  rw [familyOf_encode]
  exact classifies_igClass (hE a ha) (hR a ha)

/-- **Outer `IG` over a nested dependent sum `Σ_{x ∈ D} IG(E_x, r_x)`:**
demonstrates full closure of `Classifies` under arbitrary alternating `DJOIN` and `IG`. -/
theorem classifies_ig_of_djoin_ig {α β : Type} {T₁ : DiscreteTestable α} {T₂ : DiscreteTestable β}
    {P : α → Prop} {Q : α → β → Prop} {R : α → β → β → Prop}
    {Srel : (α × β) → (α × β) → Prop}
    {d transOuter : Completion} {E trans : α → Completion}
    (hd : Classifies T₁.toTestable P d)
    (hE : ∀ a : α, P a → Classifies T₂.toTestable (Q a) (E a))
    (hR : ∀ a : α, P a → RepresentsTrans T₂.toTestable (R a) (trans a))
    (hS : RepresentsTrans (DiscreteTestable.prod T₁ T₂).toTestable Srel transOuter) :
    Classifies (DiscreteTestable.prod T₁ T₂).toTestable
      (AccIn (fun p => P p.1 ∧ AccIn (Q p.1) (R p.1) p.2) Srel)
      (igClass (DiscreteTestable.prod T₁ T₂)
        (djoinOn T₁.toTestable T₂.toTestable d
          (familyOf T₁ fun a => igClass T₂ (E a) (trans a)))
        transOuter) :=
  classifies_igClass (T := DiscreteTestable.prod T₁ T₂) (classifies_djoin_ig hd hE hR) hS

/-! ## Benchmark: Infinitely branching trees (Brouwer ordinals with limit `ω`) -/

/-- Encoding of finite ordinals inside Brouwer notations: `0 ↦ 0`, `k + 1 ↦ 2 * finOrd k + 1`. -/
def finOrd : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * finOrd k + 1

theorem finOrd_strictMono : StrictMono finOrd := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [finOrd]; omega

theorem finOrd_injective : Function.Injective finOrd :=
  finOrd_strictMono.injective

/-- Infinitely branching Brouwer-ordinal predecessor relation on `ℕ`:
- `0`: zero ordinal (no predecessors),
- `2 * n + 1`: successor of `n`,
- `2`: limit ordinal `ω`, whose predecessors are all infinitely many `{finOrd k | k : ℕ}`,
- `2 * (e + 2)`: divergent limit notation with self-loop (ill-founded). -/
def brouwerRel (y x : ℕ) : Prop :=
  (∃ n, x = 2 * n + 1 ∧ y = n) ∨
  (x = 2 ∧ ∃ k, y = finOrd k) ∨
  (∃ e, x = 2 * (e + 2) ∧ y = x)

theorem accIn_brouwer_finOrd (k : ℕ) : AccIn (fun _ => True) brouwerRel (finOrd k) := by
  induction k with
  | zero =>
    refine AccIn.intro 0 trivial fun y _ hy => ?_
    rcases hy with ⟨n, h, _⟩ | ⟨h, _⟩ | ⟨e, h, _⟩ <;> omega
  | succ k ih =>
    refine AccIn.intro (2 * finOrd k + 1) trivial fun y _ hy => ?_
    rcases hy with ⟨n, h1, h2⟩ | ⟨h, _⟩ | ⟨e, h, _⟩
    · have : n = finOrd k := by omega
      subst this; subst h2; exact ih
    · omega
    · omega

/-- The limit node `2` (`ω`) has infinitely many distinct predecessors and is
accessible in `brouwerRel`. -/
theorem accIn_brouwer_omega :
    (∀ k : ℕ, brouwerRel (finOrd k) 2) ∧ AccIn (fun _ => True) brouwerRel 2 := by
  refine ⟨fun k => .inr (.inl ⟨rfl, k, rfl⟩), AccIn.intro 2 trivial fun y _ hy => ?_⟩
  rcases hy with ⟨n, h, _⟩ | ⟨_, k, rfl⟩ | ⟨e, h, _⟩
  · omega
  · exact accIn_brouwer_finOrd k
  · omega

/-- Node `4` is ill-founded (self-loop), hence outside the inductive generation. -/
theorem not_accIn_brouwer_four : ¬ AccIn (fun _ => True) brouwerRel 4 := by
  have h : ∀ n, AccIn (fun _ => True) brouwerRel n → n ≠ 4 := by
    intro n ha
    induction ha with
    | intro x _ _ ih =>
      rintro rfl
      exact ih 4 trivial (.inr (.inr ⟨0, rfl, rfl⟩)) rfl
  exact fun ha => h 4 ha rfl

/-- Completed `IG` classification of the infinitely branching Brouwer notations. -/
def brouwerIG : Completion :=
  igClass DiscreteTestable.nat (embed Testable.nat.testOn)
    (transOfRel DiscreteTestable.nat brouwerRel)

theorem classifies_brouwerIG :
    Classifies DiscreteTestable.nat.toTestable (AccIn (fun _ => True) brouwerRel) brouwerIG :=
  classifies_igClass (classifies_testOn Testable.nat)
    (representsTrans_transOfRel DiscreteTestable.nat brouwerRel)

/-- `brouwerIG` accepts the limit ordinal `ω` (`num 2`) and rejects the
divergent notation `num 4`. -/
theorem brouwerIG_verdicts :
    app brouwerIG (embed (num 2)) = I ∧ app brouwerIG (embed (num 4)) = BOT := by
  have h2 := classifies_brouwerIG.encode 2
  have h4 := classifies_brouwerIG.encode 4
  change app brouwerIG (embed (numeral 2)) = _ at h2
  change app brouwerIG (embed (numeral 4)) = _ at h4
  rw [Reach.numeral_eq, ite_eq_left accIn_brouwer_omega.2] at h2
  rw [Reach.numeral_eq, ite_eq_right not_accIn_brouwer_four] at h4
  exact ⟨h2, h4⟩

end Hstar.Observation.Completion
