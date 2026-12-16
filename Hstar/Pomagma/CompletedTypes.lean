module

public import Hstar.Oracle.CompletedLimits
public import Hstar.Pomagma.Completed
import Hstar.CombinatorEquations
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteRange
import Hstar.Pomagma.CompletedOrder
import Mathlib.Data.Set.Finite.Basic

/-! # Completed type rules -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "W" => embed (Algebra.denote Term.w)
local notation "D" => embed Behavior.div
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "M" => embed (Algebra.denote Term.closureFixedPoint)
local notation "R" => embed (Algebra.denote Term.typeArrow)
local notation "T" => embed Behavior.rawSemi

theorem b_eval (f g x : Completion) : app (app (app B f) g) x = app f (app g x) :=
  Completion.comp_apply _ _ _

theorem cb_apply (f g : Completion) : app (app CB f) g = comp g f := by
  approximate_completion
  exact Behavior.cb_app _ _

theorem arrow_apply (a b f x : Completion) :
    app (app (app (app R a) b) f) x = app b (app f (app a x)) := by
  approximate_completion
  exact TypeConstruction.arrow_apply _ _ _ _

theorem arrow_closure {a b : Completion} (ha : app V a = a) (hb : app V b = b) :
    app V (app (app R a) b) = app (app R a) b := by
  apply closure_of_extensive
  · intro f
    apply le_of_app_le
    intro x
    rw [arrow_apply]
    exact (app_mono le_rfl (extensive ha x)).trans (extensive hb _)
  · intro f
    apply le_of_app_le
    intro x
    rw [arrow_apply, arrow_apply, idempotent ha, idempotent hb, arrow_apply]

theorem fixes_top {t : Completion} (ht : app V t = t) : app t TOP = TOP :=
  le_antisymm (le_embed_top _) (extensive ht _)

theorem fixes_of_le {t x : Completion} (ht : app V t = t) (h : app t x ≤ x) : app t x = x :=
  le_antisymm h (extensive ht _)

theorem div_closure {t : Completion} (ht : app V t = t) (h : app t BOT = BOT) : comp D t = D := by
  apply ext_app
  intro x
  rw [Completion.comp_apply]
  rcases div_cases x with rfl | hx
  · rw [h]
  · exact le_antisymm ((le_embed_top _).trans_eq hx.symm) (app_mono le_rfl (extensive ht _))

theorem mu_bot {f : Completion} (h : app f D ≤ D) : app (app M f) BOT = BOT := by
  have hd : app V D = D := by rw [app_embed]; exact congrArg embed Behavior.closure_div
  exact le_antisymm ((app_mono (mu_le hd h) le_rfl).trans_eq div_bot) (embed_bot_le _)

theorem additive_limit {x : Completion} {f : Approx.Index → Behavior}
    (hx : Approx.Limit x f) (h : ∀ i, Behavior.PreservesJoin (f i)) : additive x := by
  intro a b
  open Approx in
    exact eq (apply hx (join (value a) (value b)))
      (join (apply hx (value a)) (apply hx (value b))) (fun i => h i _ _)

theorem additive_B {f : Completion} (hf : additive f) : additive (app B f) := by
  intro x y
  apply ext_app
  intro z
  rw [b_eval, sup_app, hf, sup_app, b_eval, b_eval]

theorem additive_comp {s t : Completion} (hs : additive s) (ht : additive t) : additive (comp s t) := by
  intro x y
  simp only [Completion.comp_apply, ht _ _, hs _ _]

theorem additive_join {s t : Completion} (hs : additive s) (ht : additive t) : additive (s ⊔ t) := by
  intro x y
  rw [sup_app, sup_app, sup_app, hs, ht]
  exact sup_sup_sup_comm _ _ _ _

theorem additive_closure {t : Completion} (ht : additive t) : additive (app V t) := by
  intro x y
  refine le_antisymm (closure_le (sup_le_sup (le_closure _ _) (le_closure _ _)) ?_)
    (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  rw [ht]
  exact sup_le_sup (map_closure_le _ _) (map_closure_le _ _)

theorem additive_arrow (a : Completion) {b : Completion} (hb : additive b) :
    additive (app (app R a) b) := by
  intro x y
  apply ext_app
  intro z
  rw [arrow_apply, sup_app, hb, sup_app, arrow_apply, arrow_apply]

theorem strict_arrow (a : Completion) {b : Completion} (hb : app b BOT = BOT) :
    app (app (app R a) b) BOT = BOT := by
  apply ext_app
  intro x
  rw [arrow_apply, bot_apply, hb, bot_apply]

theorem reflect_iff (f : Completion) : reflectsTop f ↔ ∀ x, app f x = TOP → x = TOP := by
  have he : TOP = Top.top := le_antisymm _root_.le_top (le_embed_top _)
  rw [he]
  rfl

theorem reflect_I : reflectsTop I := by
  intro x h
  rwa [Completion.identity_apply] at h

theorem reflect_K : reflectsTop K := by
  rw [reflect_iff]
  intro x h
  have he := congrArg (app · BOT) h
  rwa [k_apply, top_apply] at he

theorem reflect_W : reflectsTop W := by
  rw [reflect_iff]
  intro x h
  exact le_antisymm (le_embed_top _) (top_le_of_top_le_w _ h.ge)

theorem reflect_CB {u : Completion} (h : app u BOT = BOT) : reflectsTop (app CB u) := by
  rw [reflect_iff]
  intro x he
  have hh := congrArg (app · BOT) he
  rw [cb_apply, Completion.comp_apply, h, top_apply] at hh
  exact le_antisymm (le_embed_top _) (top_of_bot hh.ge)

theorem reflect_S {u : Completion} (h : app u BOT = BOT) : reflectsTop (app (app C S) u) := by
  rw [reflect_iff]
  intro x he
  have hh := congrArg (app · BOT) he
  rw [tran_apply, subs_apply, h, top_apply] at hh
  exact le_antisymm (le_embed_top _) (top_of_bot (top_of_bot hh.ge))

theorem reflect_comp {f g : Completion} (hf : reflectsTop f) (hg : reflectsTop g) :
    reflectsTop (comp f g) := by
  intro x h
  rw [Completion.comp_apply] at h
  exact hg x (hf _ h)

theorem reflect_B {f : Completion} (hf : reflectsTop f) : reflectsTop (app B f) := by
  rw [reflect_iff] at *
  intro x hx
  apply ext_app
  intro y
  rw [top_apply]
  apply hf
  have h := congrArg (app · y) hx
  rwa [b_eval, top_apply] at h

theorem reflect_top {e x : Completion} (he : reflectsTop e) (hx : app e x = TOP) : x = TOP :=
  (reflect_iff _).mp he x hx

theorem reflect_div {e f : Completion} (he : reflectsTop e) (hf : f ≤ D) (h : comp e f = D) :
    f = D := by
  apply ext_app
  intro x
  rcases div_cases x with rfl | hx
  · rw [div_bot]
    exact le_antisymm ((app_mono hf le_rfl).trans_eq div_bot) (embed_bot_le _)
  rw [hx]
  apply reflect_top he
  rw [← Completion.comp_apply, h, hx]

theorem semi_closed : app V T = T := by
  rw [app_embed]
  exact congrArg embed TestingLogic.isClosure_rawSemi

theorem semi_cases (x : Completion) : app T x = I ∨ app T x = TOP ∨ x = BOT := by
  obtain ⟨b, he, hb⟩ := (semi_fixed_iff _).mp (idempotent semi_closed x)
  rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr (le_antisymm ((extensive semi_closed x).trans_eq he) (embed_bot_le _)))
  · exact Or.inl he
  · exact Or.inr (Or.inl he)

theorem semi_values (x : Completion) : app T x = I ∨ app T x = TOP ∨ app T x = BOT := by
  rcases semi_cases x with h | h | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (app_embed _ _ |>.trans (congrArg embed
      ((TestingLogic.rawSemi_fixed_iff _).mpr (Or.inl rfl)))))

theorem semi_cb (x : Completion) : app (comp T CB) x = I ∨ app (comp T CB) x = TOP := by
  rw [comp_embed]
  obtain ⟨b, he⟩ := app_of_finite_range (Algebra.comp Behavior.rawSemi (Behavior.app (Algebra.denote .c) (Algebra.denote .b))) (by
    apply (show Set.Finite ({Algebra.denote .identity, Top.top} : Set Behavior) by simp).subset
    rintro _ ⟨b, rfl⟩
    exact (GenericTypes.comp_semi_cb_cases b).symm) x
  rw [he, embed_eq, embed_eq]
  exact (GenericTypes.comp_semi_cb_cases _).symm

theorem semi_cover {f g : Completion} (hb : app f BOT ≤ app g BOT)
    (hi : app f I ≤ app g I) (ht : app f TOP ≤ app g TOP) : comp f T ≤ comp g T := by
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply, Completion.comp_apply]
  rcases semi_values x with h | h | h <;> rwa [h]

theorem cb_cover {f g : Completion} (hi : app f I ≤ app g I) (ht : app f TOP ≤ app g TOP) :
    comp f (comp T CB) ≤ comp g (comp T CB) := by
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply f, Completion.comp_apply g]
  rcases semi_cb x with h | h <;> rwa [h]

theorem semi_intersection {a : Completion} (ha : app V a = a)
    (hb : app T (app a BOT) = app a BOT) (hi : app T (app a I) = app a I) :
    comp a T = app (app P a) T := by
  apply comp_intersection ha semi_closed
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply, Completion.comp_apply]
  have h : app T (app a (app T x)) = app a (app T x) := by
    rcases semi_values x with hx | hx | hx
    · rwa [hx]
    · rw [hx, fixes_top ha, fixes_top semi_closed]
    · rwa [hx]
  exact (app_mono le_rfl (app_mono le_rfl (extensive semi_closed x))).trans_eq h

theorem step_I : preservesClosures I := by
  intro t h
  rwa [Completion.identity_apply]

theorem step_V : preservesClosures V := by
  intro t _
  unfold isClosure
  approximate_completion
  exact TypeConstruction.isClosure_closure _

theorem step_P (a : Completion) : preservesClosures (app P a) := by
  intro t _
  unfold isClosure
  approximate_completion
  rw [Behavior.intersection_apply]
  exact Behavior.closure_intersection _ _

theorem step_P_comp (a f : Completion) : preservesClosures (comp (app P a) f) := by
  intro t _
  rw [Completion.comp_apply, intersection_apply]
  unfold isClosure
  approximate_completion
  exact TypeConstruction.isClosure_closure _

theorem step_K {a : Completion} (ha : app V a = a) : preservesClosures (app K a) := by
  intro t _
  rw [k_apply]
  exact ha

theorem step_comp {f g : Completion} (hf : preservesClosures f) (hg : preservesClosures g) :
    preservesClosures (comp f g) := by
  intro t ht
  rw [Completion.comp_apply]
  exact hf _ (hg _ ht)

theorem step_arrow {a : Completion} (ha : app V a = a) : preservesClosures (app R a) :=
  fun _ ht => arrow_closure ha ht

theorem step_codomain {b : Completion} (hb : app V b = b) : preservesClosures (app (app C R) b) := by
  intro t ht
  rw [tran_apply]
  exact arrow_closure ht hb

theorem step_diagonal : preservesClosures (app W R) := by
  intro t ht
  rw [copy_apply]
  exact arrow_closure ht ht

theorem step_arrow_subs {f g : Completion} (hf : preservesClosures f) (hg : preservesClosures g) :
    preservesClosures (app (app S (comp R f)) g) := by
  intro t ht
  rw [subs_apply, Completion.comp_apply]
  exact arrow_closure (hf _ ht) (hg _ ht)

theorem step_semi : preservesClosures T := by
  intro t ht
  rcases semi_cases t with h | h | rfl
  · rw [h]
    exact (app_embed _ _).trans (congrArg embed TypeConstruction.isClosure_identity)
  · rw [h]
    exact (app_embed _ _).trans (congrArg embed Behavior.closure_top)
  · exact (TypeConstruction.not_isClosure_bot (embedding.injective ((app_embed _ _).symm.trans ht))).elim

theorem semi_action {t x : Completion} (ht : isClosure t) (hx : isClosure x) :
    isClosure (app (app T t) x) := by
  rcases semi_cases t with h | h | rfl
  · rwa [h, Completion.identity_apply]
  · rw [h, top_apply]
    exact (app_embed _ _).trans (congrArg embed Behavior.closure_top)
  · exact (TypeConstruction.not_isClosure_bot (embedding.injective ((app_embed _ _).symm.trans ht))).elim

theorem step_semi_arg {a : Completion} (ha : app V a = a) : preservesClosures (app (app C T) a) := by
  intro t ht
  rw [tran_apply]
  exact semi_action ht ha

theorem step_semi_subs {f g : Completion} (hf : preservesClosures f) (hg : preservesClosures g) :
    preservesClosures (app (app S (comp T f)) g) := by
  intro t ht
  rw [subs_apply, Completion.comp_apply]
  exact semi_action (hf _ ht) (hg _ ht)

theorem step_mu {f : Completion} (hf : preservesClosures f) : app M f = app f (app M f) :=
  (mu_unfold f).trans (hf _ (mu_closed f))

theorem below_V (x : Completion) : x ≤ app V x := by
  apply le_of_app_le
  intro y
  exact (app_mono le_rfl (le_closure x y)).trans (map_closure_le x y)

theorem step_apply {t f : Completion} (hf : preservesClosures f) (ht : app V t = t) :
    app V (app f t) = app f t := hf _ ht

theorem envelope {f z : Behavior} (h : ∀ b, Behavior.app f b = Top.top ∨ b ≤ z)
    (x : Completion) : app (embed f) x = TOP ∨ x ≤ embed z := by
  by_cases he : ∀ b : Below x, b.val ≤ z
  · exact .inr ((iSup_embed_below _).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr (he b)))
  push Not at he
  obtain ⟨b, hb⟩ := he
  exact .inl (le_antisymm (le_embed_top _) ((congrArg embed ((h b.val).resolve_right hb)).ge.trans
    (embed_app_le le_rfl b.property)))

theorem handler_embed (x : Behavior) : isHandler (embed x) ↔ GenericTypes.IsGenHandler x := by
  simp [isHandler, ofPure, embed_eq]

theorem polynomial_embed (x : Behavior) : isPolynomial (embed x) ↔ GenericTypes.IsPolyGen x := by
  simp [isPolynomial, ofPure, embed_eq]

theorem isNormalOp_comp_op {p q : Completion} (hp : isNormalOp p) (hq : isNormalOp q) :
    isNormalOp (Completion.comp p q) := by
  rcases hp with ⟨pb, hnp, rfl⟩
  rcases hq with ⟨qb, hnq, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_comp_op hnp hnq, (comp_embed pb qb).symm⟩

end Hstar.Pomagma.Completed
