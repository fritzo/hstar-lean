module

public import Hstar.TypeIntersection
public import Hstar.DataConstructors
import Hstar.BasicTypes
import Hstar.AdjointPairs
import Hstar.StrictPairCompleteness
import Hstar.TypeClosure

/-!
# Algebraic laws of V and P on concrete behaviors

These laws express the pointwise leastness of the corrected closure operator
as equations and inequalities between functions.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open scoped Algebra

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "V" => (Algebra.denote Term.closure : Behavior)
local notation "P" => (Algebra.denote Term.intersection : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

theorem identity_le_closure (a : Behavior) : I ≤ closure a :=
  (TypeConstruction.isClosure_closure a).identity_le

theorem identity_le_universe : I ≤ V := by
  apply le_of_app_le
  intro a
  rw [identity_apply]
  exact behavior_le_closure a

theorem universe_eq_comp : V = Algebra.comp V V := by
  apply ext
  intro a
  rw [comp_apply]
  exact (closure_closure a).symm

theorem comp_self_le_closure (a : Behavior) : Algebra.comp a a ≤ closure a := by
  apply le_of_app_le
  intro x
  rw [comp_apply]
  exact (app_mono le_rfl (app_mono (behavior_le_closure a) le_rfl)).trans
    (map_closure_le a x)

theorem closure_eq_comp_self (a : Behavior) :
    closure a = Algebra.comp (closure a) (closure a) := by
  apply ext
  intro x
  rw [comp_apply]
  exact (closure_idempotent a x).symm

theorem closure_eq_of_identity_le_of_comp_self {a : Behavior}
    (hcomp : Algebra.comp a a = a) (hI : I ≤ a) : a = closure a := by
  symm
  apply closure_eq_of_extensive_idempotent
  · intro x
    simpa only [identity_apply] using app_mono hI (le_refl x)
  · intro x
    simpa only [comp_apply] using congrArg (app · x) hcomp

theorem closure_eq_identity_sup_comp (a : Behavior) :
    closure a = I ⊔ Algebra.comp a (closure a) := by
  apply ext
  intro x
  rw [sup_app, identity_apply, comp_apply]
  exact closure_unfold a x

theorem closure_sup_identity (a : Behavior) : closure a = closure (I ⊔ a) := by
  apply ext
  intro x
  apply le_antisymm
  · exact closure_le a (le_closure (I ⊔ a) x)
      ((app_mono le_sup_right le_rfl).trans (map_closure_le (I ⊔ a) x))
  · apply closure_le _ (le_closure a x)
    rw [sup_app, identity_apply]
    exact sup_le le_rfl (map_closure_le a x)

/-- Scott's formula takes a least fixed point at the function level. -/
theorem universe_eq_fixed_join :
    V = Algebra.comp (Algebra.denote .leastFixedPoint)
      (app (Algebra.denote .k) falseSelector ⊔ B) := by
  apply ext
  intro a
  rw [comp_apply, sup_app, k_apply, leastFixedPoint_apply]
  change closure a = fixed (falseSelector ⊔ app B a)
  have step (f : Behavior) : app (falseSelector ⊔ app B a) f = I ⊔ Algebra.comp a f := by
    rw [sup_app, falseSelector, k_apply]
    rfl
  apply le_antisymm
  · let f := fixed (falseSelector ⊔ app B a)
    have hf : f = I ⊔ Algebra.comp a f := (fixed_unfold _).trans (step f)
    apply le_of_app_le
    intro x
    have hx := congrArg (app · x) hf
    rw [sup_app, identity_apply, comp_apply] at hx
    exact closure_le a (le_sup_left.trans hx.ge) (le_sup_right.trans hx.ge)
  · apply fixed_le
    rw [step]
    exact (closure_eq_identity_sup_comp a).ge

theorem intersection_eq_comp_join :
    P = Algebra.comp (app B V) (Algebra.denote .j) := by
  apply ext
  intro a
  apply ext
  intro d
  rw [intersection_apply, comp_apply]
  change intersection a d = Algebra.app (B ⬝ V ⬝ (Algebra.denote .j ⬝ a)) d
  rw [Algebra.b_apply, Algebra.j_apply]
  rfl

theorem intersection_eq_closure_sup (a d : Behavior) :
    app (app P a) d = closure (a ⊔ d) := intersection_apply a d

theorem intersection_app_self (a : Behavior) : app (app P a) a = closure a := by
  rw [intersection_eq_closure_sup, sup_idem]

theorem intersection_app_comm (a d : Behavior) : app (app P a) d = app (app P d) a := by
  simp only [intersection_eq_closure_sup, sup_comm]

theorem intersection_app_closed (a d : Behavior) :
    app (app P a) d = closure (app (app P a) d) := by
  rw [intersection_eq_closure_sup, closure_closure]

theorem intersection_app_closure_left (a d : Behavior) :
    app (app P a) d = app (app P (closure a)) d := by
  simp only [intersection_apply]
  apply ext
  intro x
  apply le_antisymm
  · apply intersection_le (intersection_extensive (closure a) d x)
    · exact (app_mono (behavior_le_closure a) le_rfl).trans (intersection_left (closure a) d x)
    · exact intersection_right (closure a) d x
  · exact intersection_le (intersection_extensive a d x)
      (closure_le a le_rfl (intersection_left a d x)) (intersection_right a d x)

theorem intersection_app_closure_right (a d : Behavior) :
    app (app P a) d = app (app P a) (closure d) :=
  (intersection_app_comm a d).trans
    ((intersection_app_closure_left d a).trans (intersection_app_comm (closure d) a))

theorem intersection_app_assoc (a d e : Behavior) :
    app (app P a) (app (app P d) e) = app (app P (app (app P a) d)) e := by
  rw [intersection_eq_closure_sup d e, ← intersection_app_closure_right,
    intersection_eq_closure_sup a d, ← intersection_app_closure_left]
  simp only [intersection_eq_closure_sup, sup_assoc]

/-- A behavior that bounds its own application to TOP absorbs every finite
TOP probe. Any successful probe therefore witnesses that it is TOP. -/
theorem eq_bot_or_eq_top_of_app_top_le {x : Behavior} (hx : app x TOP ≤ x) :
    x = BOT ∨ x = TOP := by
  induction x using Quotient.inductionOn with | h t
  by_cases ht : Converges t
  · right
    obtain ⟨n, hn⟩ := ht
    have hstep : Less (.app t .top) t := hx
    have hle (m : Nat) : Less (t.applyArgs (List.replicate m .top)) t := by
      induction m with
      | zero => exact Less.refl _
      | succ m ih =>
        rw [List.replicate_succ, Code.applyArgs]
        exact (hstep.applyArgs _).trans ih
    have he := equiv_top_of_all_stacks (t := t.applyArgs (List.replicate n .top))
      (fun args => (succeeds_applyArgs t _ args).mpr (hn.append args))
    exact _root_.le_top.antisymm (he.2.trans (hle n))
  · exact Or.inl (sound ((equiv_bot_iff t).mpr ht))

theorem div_eq_closure_box_top : div = closure (box TOP) := by
  apply ext
  intro x
  have hbox : box TOP ≤ div := (le_div_iff_strict _).mpr (by rw [box_apply, bot_apply])
  apply le_antisymm _ (app_mono (TypeConstruction.closure_le_of_isClosure closure_div hbox) le_rfl)
  have h := map_closure_le (box TOP) x
  rw [box_apply] at h
  rcases eq_bot_or_eq_top_of_app_top_le h with hb | ht
  · have hx : x = BOT := ((le_closure (box TOP) x).trans_eq hb).antisymm _root_.bot_le
    rw [hb, hx, div_bot]
  · rw [ht]
    exact _root_.le_top

theorem div_eq_closure_tran_identity_top :
    div = closure (app (app (Algebra.denote .c) I) TOP) :=
  div_eq_closure_box_top

theorem div_section_le_bot (s : Behavior) (hs : Algebra.comp div s ≤ I) : s ≤ BOT :=
  ((admissible_div_iff_bot s).mp hs).le

/-- In the affine composition equation, `a (V a x)` is itself prefixed
by `a`, so the extra application of `V a` disappears. -/
theorem subs_b_closure_eq_wb_comp :
    app (app (Algebra.denote .s) B) (app (app (Algebra.denote .s) B) V) =
      Algebra.comp (app (Algebra.denote .w) B) (app (app (Algebra.denote .s) B) V) := by
  apply ext
  intro a
  apply ext
  intro x
  rw [comp_apply]
  change (Algebra.denote .s ⬝ B ⬝ (Algebra.denote .s ⬝ B ⬝ V) ⬝ a) ⬝ x =
    ((Algebra.denote .w ⬝ B) ⬝ ((Algebra.denote .s ⬝ B ⬝ V) ⬝ a)) ⬝ x
  simp only [Algebra.s_apply, Algebra.w_apply, Algebra.b_apply]
  change app a (app a (app (closure a) x)) =
    app a (app (closure a) (app a (app (closure a) x)))
  have hp := app_mono (le_refl a) (map_closure_le a x)
  rw [(closure_eq_iff a _).mpr hp]

end Hstar.Observation.Behavior
