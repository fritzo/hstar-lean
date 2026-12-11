module

public import Hstar.Oracle.CompletedCast
public import Hstar.Hereditary.FunctorialClosure

/-! # Structural generators of completed casts

Covariance and contravariance describe how instances compose. Literal
payloads may be any completed closure. A cast generator requires strict
join preservation only along the result side, so payloads in negative
positions can still be arbitrary closures.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.OTerm

open Behavior ClosedLambda

variable {ι : Sort*} {X : ι → Behavior}

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

def IsClosure (X : ι → Behavior) (c : OTerm) : Prop :=
  osem X (.app (.const V) c) = osem X c

def IsStrict (X : ι → Behavior) (c : OTerm) : Prop :=
  osem X (.app c (.const BOT)) = osem X (.const BOT)

theorem isClosure_const {c : Behavior} (h : TypeConstruction.IsClosure c) : IsClosure X (.const c) :=
  osem_eq_of_forall_interp fun _ => h

theorem isStrict_const {c : Behavior} (h : Behavior.app c BOT = BOT) : IsStrict X (.const c) :=
  osem_eq_of_forall_interp fun _ => h

/-- Structural generators whose instances compose covariantly (`true`)
or contravariantly (`false`) in the admissible pair. -/
inductive Functor (X : ι → Behavior) : Bool → OTerm → Prop
  | ret {g : OTerm} (h : ∀ r s, osem X (instanceTerm g r s) = osem X r) : Functor X true g
  | sec {g : OTerm} (h : ∀ r s, osem X (instanceTerm g r s) = osem X s) : Functor X false g
  | const (pol : Bool) {g c : OTerm} (hc : IsClosure X c)
      (h : ∀ r s, osem X (instanceTerm g r s) = osem X c) : Functor X pol g
  | arrow (pol : Bool) {a b g : OTerm} : Functor X (!pol) a → Functor X pol b →
      (∀ r s, osem X (instanceTerm g r s) = osem X (arrowTerm (instanceTerm a r s) (instanceTerm b r s))) →
      Functor X pol g

/-- Generators giving strict closures that preserve binary joins. -/
inductive CastGenerator (X : ι → Behavior) : OTerm → Prop
  | ret {g : OTerm} (h : ∀ r s, osem X (instanceTerm g r s) = osem X r) : CastGenerator X g
  | const {g c : OTerm} (hc : IsClosure X c) (hj : JoinPreserving X c) (hb : IsStrict X c)
      (h : ∀ r s, osem X (instanceTerm g r s) = osem X c) : CastGenerator X g
  | arrow {a b g : OTerm} : Functor X false a → CastGenerator X b →
      (∀ r s, osem X (instanceTerm g r s) = osem X (arrowTerm (instanceTerm a r s) (instanceTerm b r s))) →
      CastGenerator X g

/-- Lift arrow formation to two generators, applying each to the same pair. -/
def generatorArrowBody : Behavior := lam4 (cst (Algebra.denote .typeArrow) ⋆
  (v3 ⋆ v1 ⋆ v0) ⋆ (v2 ⋆ v1 ⋆ v0))

def generatorArrow (a b : OTerm) : OTerm := .app (.app (.const generatorArrowBody) a) b

theorem osem_generatorArrow_instance (a b r s : OTerm) :
    osem X (instanceTerm (generatorArrow a b) r s) =
      osem X (arrowTerm (instanceTerm a r s) (instanceTerm b r s)) := by
  apply osem_eq_of_forall_interp
  intro o
  simp only [generatorArrow, generatorArrowBody, arrowTerm, interp, lam4_apply, Algebra.eval, eval_cst]
  rfl

def literalGenerator (c : OTerm) : OTerm := .app (.const K) (.app (.const K) c)

theorem osem_literalGenerator_instance (c r s : OTerm) :
    osem X (instanceTerm (literalGenerator c) r s) = osem X c := by
  apply osem_eq_of_forall_interp
  intro o
  simp only [literalGenerator, interp, k_apply]

theorem Functor.retraction : Functor X true (.const K) :=
  .ret fun _ _ => osem_eq_of_forall_interp fun _ => k_apply _ _

theorem Functor.section : Functor X false (.const falseSelector) :=
  .sec fun _ _ => osem_eq_of_forall_interp fun _ => falseSelector_apply _ _

theorem Functor.literal (pol : Bool) {c : OTerm} (hc : IsClosure X c) :
    Functor X pol (literalGenerator c) := .const pol hc (osem_literalGenerator_instance c)

theorem Functor.arrowGenerator (pol : Bool) {a b : OTerm}
    (ha : Functor X (!pol) a) (hb : Functor X pol b) :
    Functor X pol (generatorArrow a b) := .arrow pol ha hb (osem_generatorArrow_instance a b)

theorem CastGenerator.retraction : CastGenerator X (.const K) :=
  .ret fun _ _ => osem_eq_of_forall_interp fun _ => k_apply _ _

theorem CastGenerator.literal {c : OTerm} (hc : IsClosure X c) (hj : JoinPreserving X c) (hb : IsStrict X c) :
    CastGenerator X (literalGenerator c) := .const hc hj hb (osem_literalGenerator_instance c)

theorem CastGenerator.arrowGenerator {a b : OTerm} (ha : Functor X false a) (hb : CastGenerator X b) :
    CastGenerator X (generatorArrow a b) := .arrow ha hb (osem_generatorArrow_instance a b)

theorem Functor.of_behavior {pol : Bool} {g : Behavior} (hg : Hereditary.Fun pol g) :
    Functor X pol (.const g) := by
  induction hg with
  | ret h => exact .ret fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s)
  | sec h => exact .sec fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s)
  | const pol hc h =>
    exact .const pol (isClosure_const hc)
      (fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s))
  | arrow pol _ _ h iha ihb =>
    exact .arrow pol iha ihb (fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s))

theorem CastGenerator.of_behavior {g : Behavior} (hg : Hereditary.CastGen g) :
    CastGenerator X (.const g) := by
  induction hg with
  | ret h => exact .ret fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s)
  | const hc hj hb h =>
    exact .const (isClosure_const hc) (joinPreserving_of_interp fun _ => hj) (isStrict_const hb)
      (fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s))
  | arrow ha _ h ih =>
    exact .arrow (.of_behavior ha) ih (fun r s => osem_eq_of_forall_interp fun o => h (interp o r) (interp o s))

variable [Nonempty ι]

theorem osem_arrow_congr (hX : Directed (· ≤ ·) X) {a b c d : OTerm}
    (ha : osem X a = osem X c) (hb : osem X b = osem X d) :
    osem X (arrowTerm a b) = osem X (arrowTerm c d) :=
  osem_app_congr hX (osem_app_congr hX rfl ha) hb

theorem osem_comp_congr (hX : Directed (· ≤ ·) X) {a b c d : OTerm}
    (ha : osem X a = osem X c) (hb : osem X b = osem X d) :
    osem X (compTerm a b) = osem X (compTerm c d) :=
  osem_app_congr hX (osem_app_congr hX rfl ha) hb

omit [Nonempty ι] in
theorem osem_comp_arrow (a b c d : OTerm) :
    osem X (compTerm (arrowTerm a b) (arrowTerm c d)) =
      osem X (arrowTerm (compTerm c a) (compTerm b d)) :=
  osem_eq_of_forall_interp fun o => Hereditary.arrow_comp
    (interp o a) (interp o b) (interp o c) (interp o d)

theorem osem_identity_le_arrow (hX : Directed (· ≤ ·) X) {a b : OTerm}
    (ha : osem X (.const I) ≤ osem X a) (hb : osem X (.const I) ≤ osem X b) :
    osem X (.const I) ≤ osem X (arrowTerm a b) := by
  have h := osem_le_of_forall_interp (X := X) (t := .const I) (u := arrowTerm (.const I) (.const I))
    (fun _ => Hereditary.identity_le_arrow le_rfl le_rfl)
  exact h.trans (osem_app_le hX (osem_app_le hX le_rfl ha) hb)

theorem osem_identity_le_of_isClosure (hX : Directed (· ≤ ·) X) {c : OTerm}
    (hc : IsClosure X c) : osem X (.const I) ≤ osem X c := by
  apply (osem_le_iff_app hX _ _).mpr
  intro x
  have he : osem X (.app (.const I) (.const (ofCode x))) = osem X (.const (ofCode x)) :=
    osem_eq_of_forall_interp fun _ => Behavior.identity_apply (ofCode x)
  rw [he]
  exact osem_extensive_of_closure hX hc _

private theorem osem_comp_self_of_isClosure (hX : Directed (· ≤ ·) X) {c : OTerm}
    (hc : IsClosure X c) : osem X (compTerm c c) = osem X c := by
  apply osem_eq_of_forall_app_eq hX
  intro x
  rw [osem_comp_apply]
  exact osem_idempotent_of_closure hX hc _

/-- A structural generator respects composition of pair instances with
the order determined by its variance. -/
theorem Functor.comp (hX : Directed (· ≤ ·) X) {pol : Bool} {g : OTerm}
    (hg : Functor X pol g) (r s t u : OTerm) :
    osem X (instanceTerm g (compTerm r t) (compTerm u s)) =
      if pol then osem X (compTerm (instanceTerm g r s) (instanceTerm g t u))
      else osem X (compTerm (instanceTerm g t u) (instanceTerm g r s)) := by
  induction hg with
  | ret h =>
      simp only [h, ite_true]
      exact osem_comp_congr hX (h _ _).symm (h _ _).symm
  | sec h =>
      simp only [h, Bool.false_eq_true, ite_false]
      exact osem_comp_congr hX (h _ _).symm (h _ _).symm
  | const pol hc h =>
      rw [h]
      have hcomp {r s t u : OTerm} :
          osem X (compTerm (instanceTerm _ r s) (instanceTerm _ t u)) = _ :=
        (osem_comp_congr hX (h r s) (h t u)).trans (osem_comp_self_of_isClosure hX hc)
      cases pol <;> simp only [Bool.false_eq_true, ite_false, ite_true, hcomp]
  | arrow pol ha hb he iha ihb =>
      cases pol
      all_goals
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at iha ihb ⊢
        refine (he _ _).trans ((osem_arrow_congr hX iha ihb).trans ?_)
        rw [← osem_comp_arrow]
        exact osem_comp_congr hX (he _ _).symm (he _ _).symm

theorem Functor.extensive (hX : Directed (· ≤ ·) X) {pol : Bool} {g : OTerm}
    (hg : Functor X pol g) :
    osem X (.const I) ≤ osem X (instanceTerm g (.const I) (.const I)) := by
  induction hg with
  | ret h => rw [h]
  | sec h => rw [h]
  | const pol hc h => rw [h]; exact osem_identity_le_of_isClosure hX hc
  | arrow pol ha hb h iha ihb => rw [h]; exact osem_identity_le_arrow hX iha ihb

theorem Functor.cast_isClosure_of_joinPreserving (hX : Directed (· ≤ ·) X) {pol : Bool} {g : OTerm}
    (hg : Functor X pol g) (hj : JoinPreserving X (castTerm g)) : IsClosure X (castTerm g) := by
  have hinst {r s t u : Behavior} (hrs : Algebra.Admissible r s) (htu : Algebra.Admissible t u) :
      osem X (instanceTerm g (compTerm (.const r) (.const t)) (compTerm (.const u) (.const s))) ≤
        osem X (castTerm g) := by
    have he : osem X (instanceTerm g (compTerm (.const r) (.const t)) (compTerm (.const u) (.const s))) =
        osem X (instanceTerm g (.const (Algebra.comp r t)) (.const (Algebra.comp u s))) :=
      osem_eq_of_forall_interp fun _ => rfl
    rw [he]
    exact osem_instance_le g (Algebra.admissible_comp hrs htu)
  apply osem_cast_closure_of_absorbs hX
    ((hg.extensive hX).trans (osem_instance_le _ Algebra.admissible_identity)) hj
  intro r s t u hrs htu
  cases pol
  · have h := hg.comp hX (.const t) (.const u) (.const r) (.const s)
    simp only [Bool.false_eq_true, ite_false] at h
    rw [← h]
    exact hinst htu hrs
  · have h := hg.comp hX (.const r) (.const s) (.const t) (.const u)
    simp only [ite_true] at h
    rw [← h]
    exact hinst hrs htu

private theorem joinPreserving_congr (hX : Directed (· ≤ ·) X) {f g : OTerm}
    (he : osem X f = osem X g) (hg : JoinPreserving X g) : JoinPreserving X f := by
  intro x y
  rw [osem_app_congr hX he rfl, hg, osem_joinTerm, osem_joinTerm,
    osem_app_congr hX he rfl, osem_app_congr hX he rfl]

private theorem strict_congr (hX : Directed (· ≤ ·) X) {f g : OTerm}
    (he : osem X f = osem X g) (hg : IsStrict X g) : IsStrict X f :=
  (osem_app_congr hX he rfl).trans hg

theorem joinPreserving_arrow (hX : Directed (· ≤ ·) X) (a : OTerm) {b : OTerm}
    (hb : JoinPreserving X b) : JoinPreserving X (arrowTerm a b) := by
  intro f g
  apply osem_eq_of_forall_app_eq hX
  intro c
  let x := OTerm.const (ofCode c)
  change osem X (.app (.app (arrowTerm a b) (joinTerm f g)) x) =
    osem X (.app (joinTerm (.app (arrowTerm a b) f) (.app (arrowTerm a b) g)) x)
  have happ (f g x : OTerm) :
      osem X (.app (joinTerm f g) x) = osem X (joinTerm (.app f x) (.app g x)) :=
    osem_eq_of_forall_interp fun o => by
      simp only [interp, interp_joinTerm, sup_app]
  rw [osem_arrow_apply, osem_app_congr hX rfl (happ f g (.app a x)), hb,
    happ, osem_joinTerm, osem_joinTerm, osem_arrow_apply, osem_arrow_apply]

theorem isStrict_arrow (hX : Directed (· ≤ ·) X) (a : OTerm) {b : OTerm}
    (hb : IsStrict X b) : IsStrict X (arrowTerm a b) := by
  apply osem_eq_of_forall_app_eq hX
  intro c
  rw [osem_arrow_apply]
  have happ (x : OTerm) : osem X (.app (.const BOT) x) = osem X (.const BOT) :=
    osem_eq_of_forall_interp fun _ => bot_apply _
  rw [osem_app_congr hX rfl (happ _), hb, happ]

omit [Nonempty ι] in
theorem CastGenerator.functor {g : OTerm} (hg : CastGenerator X g) : Functor X true g := by
  induction hg with
  | ret h => exact .ret h
  | const hc _ _ h => exact .const true hc h
  | arrow ha _ h ih => exact .arrow true ha ih h

theorem CastGenerator.instance_joinPreserving (hX : Directed (· ≤ ·) X)
    {g : OTerm} (hg : CastGenerator X g) (r s : OTerm) (hr : JoinPreserving X r) :
    JoinPreserving X (instanceTerm g r s) := by
  induction hg with
  | ret h => exact joinPreserving_congr hX (h r s) hr
  | const _ hj _ h => exact joinPreserving_congr hX (h r s) hj
  | arrow _ _ h ih => exact joinPreserving_congr hX (h r s) (joinPreserving_arrow hX _ ih)

theorem CastGenerator.instance_isStrict (hX : Directed (· ≤ ·) X)
    {g : OTerm} (hg : CastGenerator X g) {r s : Behavior} (hrs : Algebra.Admissible r s) :
    IsStrict X (instanceTerm g (.const r) (.const s)) := by
  induction hg with
  | ret h =>
      have hr : IsStrict X (.const r) := osem_eq_of_forall_interp fun _ => admissible_strict hrs
      exact strict_congr hX (h _ _) hr
  | const _ _ hb h => exact strict_congr hX (h _ _) hb
  | arrow _ _ h ih => exact strict_congr hX (h _ _) (isStrict_arrow hX _ ih)

theorem CastGenerator.cast_joinPreserving (hX : Directed (· ≤ ·) X) {g : OTerm}
    (hg : CastGenerator X g) : JoinPreserving X (castTerm g) :=
  joinPreserving_cast_of_instances fun r s _ hr =>
    hg.instance_joinPreserving hX (.const r) (.const s) ((joinPreserving_const_iff r).mpr hr)

theorem CastGenerator.cast_isClosure (hX : Directed (· ≤ ·) X) {g : OTerm}
    (hg : CastGenerator X g) : IsClosure X (castTerm g) :=
  hg.functor.cast_isClosure_of_joinPreserving hX (hg.cast_joinPreserving hX)

theorem CastGenerator.cast_isStrict (hX : Directed (· ≤ ·) X) {g : OTerm}
    (hg : CastGenerator X g) : IsStrict X (castTerm g) := by
  apply le_antisymm
  · exact osem_cast_app_le_of_joinPairs fun _ _ hrs _ => (hg.instance_isStrict hX hrs).le
  · rw [osem_const]
    exact Completion.embed_bot_le _

end Hstar.Observation.OTerm
