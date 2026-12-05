module

public import Hstar.Hereditary.GeneratorClosure
public import Hstar.Hereditary.CodeGenerators
import Hstar.A.GeneratorCharacterization
import Hstar.A.Reduction

/-!
# Functorial generators

A generator `g` acts on a pair `(r, s)` by its instance `g r s`. Pairs
compose by `(r, s) (t, u) = (r o t, u o s)`. The closure criterion
`isClosure_aBind_of_joinPairs` asks only for facts about `g` itself:

1. some instance lies above I,
2. the instance at a pair whose retraction preserves joins preserves joins,
3. composites of instances lie below A at `g`.

Item 3 follows when `g` is a covariant functor on pairs:
`g r s o g t u = g (r o t) (u o s)`. Section actions are contravariant
functors. `Fun pol g` is the class of functors generated from the two
actions of a bound atom, constant closures, and arrows
`a -> b = fun f => b o f o a`, which exchange the variance of their
domain:

* `Fun true (fun r s => r)` and `Fun false (fun r s => s)`,
* `Fun pol (fun r s => c)` for every closure `c`,
* from `Fun (!pol) a` and `Fun pol b`, `Fun pol (fun r s => a r s -> b r s)`.

Every such generator is extensive at the identity pair and functorial of
its variance (`Fun.extensive`, `Fun.functorial`).

`CastGen g` adds item 2. It follows the result of the retraction only:
`fun r s => r`, a constant closure that is strict and preserves joins, or
an arrow whose domain is any contravariant `Fun false a` and whose
codomain is again `CastGen`. A at every `CastGen` generator is a closure
that preserves finite joins (`CastGen.isClosure`, `CastGen.preservesJoin`,
`CastGen.bot`).

All three relations are unary, and each rule mentions only its
generator and the generators of its parts, so they can be stated as Horn
rules. Every code generator is a `CastGen` (`IsCodeGen.castGen`), and so
are boxes whose payload is cast by a closure (`boxOf_castGen`). Constant
closures in payload positions need not preserve joins.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- The instance of a generator at a pair. -/
abbrev inst (g r s : Behavior) : Behavior := app (app g r) s

/-- Functors on pairs: covariant for `true`, contravariant for `false`. -/
inductive Fun : Bool → Behavior → Prop
  | ret {g : Behavior} (hg : ∀ r s, inst g r s = r) : Fun true g
  | sec {g : Behavior} (hg : ∀ r s, inst g r s = s) : Fun false g
  | const (pol : Bool) {g c : Behavior} (hc : TypeConstruction.IsClosure c)
      (hg : ∀ r s, inst g r s = c) : Fun pol g
  | arrow (pol : Bool) {a b g : Behavior} : Fun (!pol) a → Fun pol b →
      (∀ r s, inst g r s = TypeConstruction.arrow (inst a r s) (inst b r s)) → Fun pol g

/-- Generators of casts: functors whose result passes only through join
preserving, strict retractions. -/
inductive CastGen : Behavior → Prop
  | ret {g : Behavior} (hg : ∀ r s, inst g r s = r) : CastGen g
  | const {g c : Behavior} (hc : TypeConstruction.IsClosure c) (hj : PreservesJoin c)
      (hb : app c ⊥ = ⊥) (hg : ∀ r s, inst g r s = c) : CastGen g
  | arrow {a b g : Behavior} : Fun false a → CastGen b →
      (∀ r s, inst g r s = TypeConstruction.arrow (inst a r s) (inst b r s)) → CastGen g

/-! ## Arrows -/

theorem arrow_comp (a b a' b' : Behavior) :
    Algebra.comp (TypeConstruction.arrow a b) (TypeConstruction.arrow a' b') =
      TypeConstruction.arrow (Algebra.comp a' a) (Algebra.comp b b') := by
  apply ext
  intro f
  apply ext
  intro x
  rw [Behavior.comp_apply, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
    TypeConstruction.arrow_apply, Behavior.comp_apply, Behavior.comp_apply]

theorem identity_le_arrow {a b : Behavior} (ha : Algebra.denote .identity ≤ a)
    (hb : Algebra.denote .identity ≤ b) :
    Algebra.denote .identity ≤ TypeConstruction.arrow a b := by
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  rw [Behavior.identity_apply, TypeConstruction.arrow_apply]
  have hx := app_mono ha (le_refl x)
  rw [Behavior.identity_apply] at hx
  have h := app_mono hb (le_refl (app f (app a x)))
  rw [Behavior.identity_apply] at h
  exact (app_mono le_rfl hx).trans h

theorem arrow_preservesJoin (a : Behavior) {b : Behavior} (hb : PreservesJoin b) :
    PreservesJoin (TypeConstruction.arrow a b) := by
  intro f g
  apply ext
  intro x
  rw [sup_app, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
    TypeConstruction.arrow_apply, sup_app, hb]

theorem arrow_bot (a : Behavior) {b : Behavior} (hb : app b ⊥ = ⊥) :
    app (TypeConstruction.arrow a b) ⊥ = ⊥ := by
  apply ext
  intro x
  rw [TypeConstruction.arrow_apply, bot_apply, hb, bot_apply]

/-! ## Functors -/

/-- The law of a functor of the given variance at the pairs `(r, s)` and
`(t, u)`, whose composite is `(r o t, u o s)`. -/
def FunctorLaw (pol : Bool) (g : Behavior) : Prop :=
  ∀ r s t u, inst g (Algebra.comp r t) (Algebra.comp u s) =
    if pol then Algebra.comp (inst g r s) (inst g t u)
    else Algebra.comp (inst g t u) (inst g r s)

private theorem comp_closure {c : Behavior} (hc : TypeConstruction.IsClosure c) :
    Algebra.comp c c = c := by
  apply ext
  intro x
  rw [Behavior.comp_apply, hc.idempotent]

theorem Fun.functorial {pol : Bool} {g : Behavior} (h : Fun pol g) : FunctorLaw pol g := by
  induction h with
  | ret hg => intro r s t u; simp only [hg, ite_true]
  | sec hg => intro r s t u; simp only [hg, Bool.false_eq_true, ite_false]
  | const pol hc hg =>
    intro r s t u
    cases pol <;> simp only [hg, comp_closure hc, Bool.false_eq_true, ite_true, ite_false]
  | arrow pol _ _ hg iha ihb =>
    intro r s t u
    cases pol
    · have ha := iha r s t u
      have hb := ihb r s t u
      simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ha hb ⊢
      rw [hg, hg, hg, arrow_comp, ha, hb]
    · have ha := iha r s t u
      have hb := ihb r s t u
      simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ha hb ⊢
      rw [hg, hg, hg, arrow_comp, ha, hb]

theorem Fun.extensive {pol : Bool} {g : Behavior} (h : Fun pol g) :
    Algebra.denote .identity ≤ inst g (Algebra.denote .identity) (Algebra.denote .identity) := by
  induction h with
  | ret hg => rw [hg]
  | sec hg => rw [hg]
  | const _ hc hg =>
    rw [hg]
    apply le_of_app_le
    intro x
    rw [Behavior.identity_apply]
    exact hc.extensive x
  | arrow _ _ _ hg iha ihb => rw [hg]; exact identity_le_arrow iha ihb

/-- Functoriality of either variance gives mixed absorption. Binary join
preservation of the cast then suffices for closure, including nonstrict casts. -/
theorem Fun.cast_isClosure_of_preservesJoin {pol : Bool} {g : Behavior} (h : Fun pol g)
    (hj : PreservesJoin (app aConstructor g)) : TypeConstruction.IsClosure (app aConstructor g) := by
  apply (TypeConstruction.isClosure_aBind_iff_mixed_absorption g hj).mpr
  refine ⟨h.extensive.trans (aBind_instance_le g [] Algebra.admissible_identity), ?_⟩
  intro r s t u hrs htu
  cases pol
  · have he := h.functorial t u r s
    simp only [Bool.false_eq_true, ite_false] at he
    rw [← he]
    exact aBind_instance_le g [] (Algebra.admissible_comp htu hrs)
  · have he := h.functorial r s t u
    simp only [ite_true] at he
    rw [← he]
    exact aBind_instance_le g [] (Algebra.admissible_comp hrs htu)

/-! ## Casts -/

theorem CastGen.fun {g : Behavior} (h : CastGen g) : Fun true g := by
  induction h with
  | ret hg => exact .ret hg
  | const hc _ _ hg => exact .const true hc hg
  | arrow ha _ hg ihb => exact .arrow true ha ihb hg

theorem CastGen.inst_preservesJoin {g : Behavior} (h : CastGen g) {r : Behavior}
    (hr : PreservesJoin r) (s : Behavior) : PreservesJoin (inst g r s) := by
  induction h with
  | ret hg => rw [hg]; exact hr
  | const _ hj _ hg => rw [hg]; exact hj
  | arrow _ _ hg ihb => rw [hg]; exact arrow_preservesJoin _ ihb

theorem CastGen.inst_bot {g : Behavior} (h : CastGen g) {r s : Behavior}
    (hrs : Algebra.Admissible r s) : app (inst g r s) ⊥ = ⊥ := by
  induction h with
  | ret hg =>
    rw [hg]
    exact le_antisymm ((app_mono le_rfl _root_.bot_le).trans
      ((Algebra.admissible_iff _ _).mp hrs ⊥)) _root_.bot_le
  | const _ _ hb hg => rw [hg]; exact hb
  | arrow _ _ hg ihb => rw [hg]; exact arrow_bot _ ihb

/-- A at every cast generator is a closure. -/
theorem CastGen.isClosure {g : Behavior} (h : CastGen g) :
    TypeConstruction.IsClosure (app aConstructor g) := by
  apply isClosure_aBind_of_joinPairs
  · exact ⟨_, _, Algebra.admissible_identity, h.fun.extensive⟩
  · intro r s _ hr
    exact h.inst_preservesJoin hr s
  · intro r s t u hp _ hq
    have hl := h.fun.functorial r s t u
    simp only [ite_true] at hl
    rw [← hl]
    exact aBind_instance_le g [] (Algebra.admissible_comp hp hq)

/-- A at every cast generator preserves binary joins. -/
theorem CastGen.preservesJoin {g : Behavior} (h : CastGen g) :
    PreservesJoin (app aConstructor g) :=
  aBind_preservesJoin_of_joinPairs g fun _ s _ hr => h.inst_preservesJoin hr s

/-- A at every cast generator is strict. -/
theorem CastGen.bot {g : Behavior} (h : CastGen g) : app (app aConstructor g) ⊥ = ⊥ :=
  aBind_bot_of_joinPairs g fun _ _ hrs _ => h.inst_bot hrs

/-! ## Examples -/

private theorem IsCodeGen.funs {g h : Behavior} (hc : IsCodeGen g h) :
    Fun true g ∧ Fun false h ∧ CastGen g := by
  induction hc with
  | var hg hh => exact ⟨.ret hg, .sec hh, .ret hg⟩
  | any hg hh =>
    exact ⟨.const true TypeConstruction.isClosure_identity hg,
      .const false TypeConstruction.isClosure_identity hh,
      .const TypeConstruction.isClosure_identity identity_preservesJoin
        (Behavior.identity_apply ⊥) hg⟩
  | arrow _ _ hg hh ih1 ih2 =>
    exact ⟨.arrow true ih1.2.1 ih2.1 hg, .arrow false ih1.1 ih2.2.1 hh,
      .arrow ih1.2.1 ih2.2.2 hg⟩

/-- Every code generator is a cast generator. -/
theorem IsCodeGen.castGen {g h : Behavior} (hc : IsCodeGen g h) : CastGen g :=
  hc.funs.2.2

/-- Boxes whose payload is cast by a closure have a cast generator. -/
theorem boxOf_castGen (c : Behavior) (hc : TypeConstruction.IsClosure c) :
    CastGen (boxOfGen c) := by
  have hcs : ∃ a : Behavior, ∀ r s, inst a r s = TypeConstruction.arrow c s := by
    refine ⟨app (Algebra.denote .k) (app (Algebra.denote .typeArrow) c), fun r s => ?_⟩
    change app (app (app (Algebra.denote .k) (app (Algebra.denote .typeArrow) c)) r) s = _
    rw [k_apply]
    rfl
  obtain ⟨a, ha⟩ := hcs
  have hk : ∃ k : Behavior, ∀ r s, inst k r s = c :=
    ⟨app (Algebra.denote .k) (app (Algebra.denote .k) c), fun r s => by
      change app (app (app (Algebra.denote .k) (app (Algebra.denote .k) c)) r) s = c
      rw [k_apply, k_apply]⟩
  obtain ⟨k, hk⟩ := hk
  have hsec : ∃ v : Behavior, ∀ r s, inst v r s = s :=
    ⟨app (Algebra.denote .k) (Algebra.denote .identity), fun r s => by
      change app (app (app (Algebra.denote .k) (Algebra.denote .identity)) r) s = s
      rw [k_apply, Behavior.identity_apply]⟩
  obtain ⟨v, hv⟩ := hsec
  have hret : ∃ w : Behavior, ∀ r s, inst w r s = r :=
    ⟨Algebra.denote .k, fun r s => k_apply r s⟩
  obtain ⟨w, hw⟩ := hret
  have hfa : Fun false a :=
    .arrow false (.const true hc hk) (.sec hv) (fun r s => by rw [ha, hk, hv])
  exact .arrow hfa (.ret hw) (fun r s => by rw [inst, boxOfGen_apply, ha, hw])

end Hstar.Hereditary
