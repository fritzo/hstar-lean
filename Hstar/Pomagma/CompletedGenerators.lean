module

public import Hstar.Oracle.CompletedLimits
public import Hstar.Pomagma.Completed
import Hstar.AdjointPairs
import Hstar.CombinatorEquations
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.Binder
import Hstar.Pomagma.CompletedCast
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.CompletedTypes

/-! # Variance and casts on completed observations -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion
open GenericTypes (generatorArrow)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "D" => embed Behavior.div
local notation "A" => embed Behavior.aConstructor
local notation "F" => embed Behavior.falseSelector
local notation "G" => embed generatorArrow

theorem gen_apply (a b r s : Completion) :
    inst (app (app G a) b) r s = arrow (inst a r s) (inst b r s) := by
  unfold arrow inst
  approximate_completion
  exact GenericTypes.generatorArrow_apply _ _ _ _

private theorem closed_const {c : Behavior} (hc : TypeConstruction.IsClosure c) :
    isClosure (embed c) := (app_embed _ _).trans (congrArg embed hc)

theorem Variance.ofPure {pol : Bool} {g : Behavior} (hg : Hereditary.Fun pol g) :
    Variance pol (embed g) := by
  induction hg with
  | ret h => exact .ret fun _ _ => by unfold inst; approximate_completion; exact h _ _
  | sec h => exact .sec fun _ _ => by unfold inst; approximate_completion; exact h _ _
  | const pol hc h =>
    exact .const pol (closed_const hc) fun _ _ => by unfold inst; approximate_completion; exact h _ _
  | arrow pol _ _ h iha ihb =>
    exact .arrowOf pol iha ihb fun _ _ => by unfold arrow inst; approximate_completion; exact h _ _

theorem CastGen.ofPure {g : Behavior} (hg : Hereditary.CastGen g) :
    CastGen (embed g) := by
  induction hg with
  | ret h => exact .ret fun _ _ => by unfold inst; approximate_completion; exact h _ _
  | const hc hj hb h =>
    exact .const (closed_const hc) (additive_limit (Approx.constant _) fun _ => hj)
      (by rw [← QLess.embed_bot, app_embed, hb]) fun _ _ => by
        unfold inst; approximate_completion; exact h _ _
  | arrow ha _ h ih =>
    exact .arrowOf (.ofPure ha) ih fun _ _ => by unfold arrow inst; approximate_completion; exact h _ _

theorem var_const (pol : Bool) {c : Completion} (hc : app V c = c) :
    Variance pol (app K (app K c)) :=
  .const pol hc fun _ _ => by rw [inst, k_apply, k_apply]

theorem cast_const {c : Completion} (hc : app V c = c) (hj : additive c) (hb : app c BOT = BOT) :
    CastGen (app K (app K c)) :=
  .const hc hj (by rw [← QLess.embed_bot]; exact hb) fun _ _ => by rw [inst, k_apply, k_apply]

theorem var_arrow (pol : Bool) {a b : Completion} (ha : Variance (!pol) a) (hb : Variance pol b) :
    Variance pol (app (app G a) b) := .arrowOf pol ha hb (gen_apply a b)

theorem cast_arrow {a b : Completion} (ha : Variance false a) (hb : CastGen b) :
    CastGen (app (app G a) b) := .arrowOf ha hb (gen_apply a b)

private theorem arrow_comp (a b c d : Completion) :
    comp (arrow a b) (arrow c d) = arrow (comp c a) (comp b d) := by
  unfold arrow inst
  approximate_completion
  exact Hereditary.arrow_comp _ _ _ _

private theorem comp_closure {c : Completion} (hc : isClosure c) : comp c c = c := by
  apply ext_app
  intro x
  rw [Completion.comp_apply, idempotent hc]

private theorem identity_le_arrow {a b : Completion} (ha : I ≤ a) (hb : I ≤ b) :
    I ≤ arrow a b := by
  have he : I ≤ arrow I I := by
    unfold arrow inst
    approximate_completion
    exact Hereditary.identity_le_arrow le_rfl le_rfl
  exact he.trans (app_mono (app_mono le_rfl ha) hb)

theorem Variance.composition {pol : Bool} {g : Completion} (h : Variance pol g) :
    ∀ r s t u, inst g (comp r t) (comp u s) =
      if pol then comp (inst g r s) (inst g t u) else comp (inst g t u) (inst g r s) := by
  induction h with
  | ret hg => intro r s t u; simp only [hg, ite_true]
  | sec hg => intro r s t u; simp only [hg, Bool.false_eq_true, ite_false]
  | const pol hc hg =>
    intro r s t u
    cases pol <;> simp only [hg, comp_closure hc, Bool.false_eq_true, ite_true, ite_false]
  | arrowOf pol _ _ hg iha ihb =>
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

theorem Variance.extensive {pol : Bool} {g : Completion} (h : Variance pol g) :
    I ≤ inst g I I := by
  induction h with
  | ret hg => rw [hg]
  | sec hg => rw [hg]
  | const _ hc hg =>
    rw [hg]
    apply le_of_app_le
    intro x
    rw [Completion.identity_apply]
    exact Completion.extensive hc x
  | arrowOf _ _ _ hg iha ihb => rw [hg]; exact identity_le_arrow iha ihb

theorem Variance.closure {pol : Bool} {g : Completion} (h : Variance pol g)
    (hj : additive (app A g)) : app V (app A g) = app A g := by
  refine cast_closure (h.extensive.trans (instance_le g Algebra.admissible_identity)) hj ?_
  intro r s t u hrs htu
  cases pol
  · have he := h.composition (embed t) (embed u) (embed r) (embed s)
    simp only [Bool.false_eq_true, ite_false, comp_embed] at he
    rw [← he]
    exact instance_le g (Algebra.admissible_comp htu hrs)
  · have he := h.composition (embed r) (embed s) (embed t) (embed u)
    simp only [ite_true, comp_embed] at he
    rw [← he]
    exact instance_le g (Algebra.admissible_comp hrs htu)

theorem CastGen.variance {g : Completion} (h : CastGen g) : Variance true g := by
  induction h with
  | ret hg => exact .ret hg
  | const hc _ _ hg => exact .const true hc hg
  | arrowOf ha _ hg ihb => exact .arrowOf true ha ihb hg

private theorem CastGen.inst_additive {g : Completion} (h : CastGen g) {r : Completion}
    (hr : additive r) (s : Completion) : additive (inst g r s) := by
  induction h with
  | ret hg => rw [hg]; exact hr
  | const _ hj _ hg => rw [hg]; exact hj
  | arrowOf _ _ hg ihb => rw [hg]; exact additive_arrow _ ihb

private theorem CastGen.inst_bot {g : Completion} (h : CastGen g) {r s : Behavior}
    (hrs : Algebra.Admissible r s) : app (inst g (embed r) (embed s)) BOT = BOT := by
  induction h with
  | ret hg =>
    rw [hg, app_embed]
    exact congrArg embed (le_antisymm ((Behavior.app_mono le_rfl _root_.bot_le).trans
      ((Algebra.admissible_iff _ _).mp hrs ⊥)) _root_.bot_le)
  | const _ _ hb hg => rw [hg, QLess.embed_bot]; exact hb
  | arrowOf _ _ hg ihb => rw [hg]; exact strict_arrow _ ihb

theorem CastGen.join {g : Completion} (h : CastGen g) : additive (app A g) := by
  intro x y
  refine le_antisymm (cast_app_le ?_) (sup_le (app_mono le_rfl le_sup_left)
    (app_mono le_rfl le_sup_right))
  intro r s hrs hr
  rw [h.inst_additive (additive_limit (Approx.constant r) fun _ => hr)]
  exact sup_le_sup (app_mono (instance_le _ hrs) le_rfl) (app_mono (instance_le _ hrs) le_rfl)

theorem CastGen.strict {g : Completion} (h : CastGen g) : app (app A g) BOT = BOT :=
  le_antisymm (cast_app_le fun _ _ hrs _ => (h.inst_bot hrs).le) (embed_bot_le _)

theorem CastGen.closure {g : Completion} (h : CastGen g) : app V (app A g) = app A g :=
  h.variance.closure h.join

theorem contra_arity {h : Completion} (hh : Variance false h) :
    Variance false (app (app B (app B B)) h) := by
  have hi := var_const true (closed_const TypeConstruction.isClosure_identity)
  refine .arrowOf false hi hh ?_
  intro r s
  rw [show inst (app K (app K I)) r s = I by rw [inst, k_apply, k_apply]]
  unfold arrow inst
  approximate_completion
  rw [GenericTypes.typeArrow_identity_left, Behavior.b_eval, Behavior.b_eval]

private theorem gen_eval (a b r s f x : Completion) :
    app (app (app (app (app (app G a) b) r) s) f) x =
      app (app (app b r) s) (app f (app (app (app a r) s) x)) := by
  change app (app (inst (app (app G a) b) r s) f) x = _
  rw [gen_apply]
  exact arrow_apply _ _ _ _

theorem gen_bot {a b : Completion} (h : app (app G a) b ≤ BOT) : b ≤ BOT := by
  have h4 := app_mono (app_mono (app_mono (app_mono h (le_refl TOP)) (le_refl TOP))
    (le_refl TOP)) (le_refl TOP)
  simp only [gen_eval, top_apply, bot_apply] at h4
  exact bot_of_top (bot_of_top (bot_of_top h4))

theorem gen_top {a b : Completion} (h : TOP ≤ app (app G a) b) : TOP ≤ b := by
  have h4 := app_mono (app_mono (app_mono (app_mono h (le_refl BOT)) (le_refl BOT))
    (le_refl BOT)) (le_refl BOT)
  simp only [gen_eval, top_apply, bot_apply] at h4
  exact top_of_bot (top_of_bot (top_of_bot h4))

theorem gen_tran (g : Completion) {h : Completion} (hh : app (app C h) I = F) :
    app (app C (app (app G h) g)) I = comp B (app (app C g) I) := by
  apply ext_app; intro r; apply ext_app; intro f; apply ext_app; intro x
  have he : app F r = I := by approximate_completion; exact Behavior.k_apply _ _
  have hr := congrArg (app · r) hh
  rw [Completion.tran_apply, he] at hr
  rw [Completion.tran_apply, gen_eval, Completion.comp_apply, b_eval, Completion.tran_apply,
    hr, Completion.identity_apply]

theorem gen_subs {f : Completion} (hf : comp B f = comp K f) :
    app (app S (app G B)) f = app (app S (app G K)) f := by
  apply ext_app; intro x; apply ext_app; intro s; apply ext_app; intro g; apply ext_app; intro y
  rw [Completion.subs_apply, Completion.subs_apply, gen_eval, gen_eval]
  have h1 := congrArg (fun h => app (app (app h x) s) y) hf
  rw [Completion.comp_apply, Completion.comp_apply] at h1
  rw [h1]

theorem gen_div {b : Completion}
    (hbot : app (app (app G BOT) b) BOT = app (app (app G TOP) b) BOT) :
    app (app G D) b = app (app G TOP) b := by
  apply ext_app; intro r; apply ext_app; intro s; apply ext_app; intro f; apply ext_app; intro x
  rcases div_cases r with rfl | hr
  · have h1 := congrArg (fun h => app (app (app h s) f) x) hbot
    have hd : app D BOT = BOT := by rw [app_embed, Behavior.div_bot]
    simp only [gen_eval, hd, bot_apply, top_apply] at h1 ⊢
    exact h1
  · simp only [gen_eval, hr, top_apply]

/-- Every structural generator is a directed limit of pure generators of the same variance.
For constant generators, close each approximation before inserting it. -/
theorem Variance.limit {pol : Bool} {g : Completion} (h : Variance pol g) :
    ∃ f, Approx.Limit g f ∧ ∀ i, Hereditary.Fun pol (f i) := by
  induction h with
  | @ret g he =>
    have e : g = K := ext_app fun r => ext_app fun s => (he r s).trans (k_apply r s).symm
    rw [e]
    exact ⟨_, Approx.constant _, fun _ => GenericTypes.cov_ret⟩
  | @sec g he =>
    have e : g = F := by
      apply ext_app; intro r; apply ext_app; intro s
      refine (he r s).trans ?_
      approximate_completion
      exact (Behavior.falseSelector_apply _ _).symm
    rw [e]
    exact ⟨_, Approx.constant _, fun _ => GenericTypes.contra_sec⟩
  | @const pol g c hc he =>
    have e : g = app K (app K (app V c)) := by
      apply ext_app; intro r; apply ext_app; intro s
      rw [k_apply, k_apply, show app V c = c from hc]
      exact he r s
    rw [e]
    refine ⟨_, Approx.apply (Approx.constant _) (Approx.apply (Approx.constant _)
      (Approx.apply (Approx.constant _) (Approx.value c))), fun i => ?_⟩
    cases pol
    · exact GenericTypes.contra_const (TypeConstruction.isClosure_closure _)
    · exact GenericTypes.cov_const (TypeConstruction.isClosure_closure _)
  | @arrowOf pol a b g _ _ he iha ihb =>
    have e : g = app (app G a) b :=
      ext_app fun r => ext_app fun s => (he r s).trans (gen_apply a b r s).symm
    rw [e]
    obtain ⟨_, ha, hfa⟩ := iha
    obtain ⟨_, hb, hfb⟩ := ihb
    exact ⟨_, Approx.apply (Approx.apply (Approx.constant _) ha) hb, fun i =>
      .arrow pol (hfa i) (hfb i) (GenericTypes.generatorArrow_apply _ _)⟩

theorem tran_arity (h : Completion) :
    app (app C (app (app B (app B B)) h)) I = comp B (app (app C h) I) := by
  apply ext_app
  intro r
  rw [Completion.tran_apply, Completion.comp_apply, Completion.tran_apply, b_eval, b_eval]

theorem aConstructor_comp_pair_of_app_div_top {g : Completion} (hg : app g D = TOP) :
    app A (comp (embed (Algebra.denote .pair)) g) = comp A S := by
  apply le_antisymm
  · approximate_completion
    rename_i i
    apply Behavior.le_of_app_le; intro f
    rw [Behavior.comp_apply, Behavior.aConstructor_s]
    apply (Behavior.aConstructor_head_le_iff _ [f] _).mpr
    intro r s _
    rw [Behavior.applyList, Behavior.comp_apply, Behavior.pair_app]
    exact Behavior.app_mono (Behavior.app_mono le_rfl _root_.le_top) _root_.le_top
  · apply le_of_app_le; intro f
    have htop : app (comp A S) f = app (app f TOP) BOT ⊔ app (app f BOT) TOP := by
      approximate_completion
      rw [Behavior.comp_apply, Behavior.aConstructor_s]
      exact Behavior.app_top_top_eq_sup _
    rw [htop]
    refine sup_le ?_ ?_
    · have h1 := instance_le (comp (embed (Algebra.denote .pair)) g)
        Behavior.strictness_generated.admissible
      have h2 := app_mono h1 (le_refl f)
      dsimp only [inst] at h2
      have hp : app (app (app (comp (embed (Algebra.denote .pair)) g) D) BOT) f =
          app (app f TOP) BOT := by
        rw [Completion.comp_apply, hg]
        approximate_completion
        exact Behavior.pair_app _ _ _
      rwa [hp] at h2
    · have h1 := instance_le (comp (embed (Algebra.denote .pair)) g)
        Behavior.safety_generated.admissible
      have h2 := app_mono h1 (le_refl f)
      dsimp only [inst] at h2
      have hp : app (app (app (comp (embed (Algebra.denote .pair)) g) BOT) TOP) f =
          app (app f (app g BOT)) TOP := by
        rw [Completion.comp_apply]
        approximate_completion
        exact Behavior.pair_app _ _ _
      rw [hp] at h2
      exact (app_mono (app_mono le_rfl (by rw [QLess.embed_bot]; exact _root_.bot_le))
        le_rfl).trans h2

end Hstar.Pomagma.Completed
