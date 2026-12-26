module

public import Hstar.TypeIntersection
public import Hstar.DataConstructors
public import Hstar.Semi.Join
import Hstar.BasicTypes
import Hstar.AdjointPairs
import Hstar.CombinatorEquations
import Hstar.ConjunctionBounds
import Hstar.Div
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

/-- Closing a function under postcomposition closes each output pointwise. -/
theorem b_comp_universe_eq_universe_comp_b :
    Algebra.comp B V = Algebra.comp V B := by
  apply ext
  intro f
  rw [comp_apply, comp_apply]
  change app B (closure f) = closure (app B f)
  apply le_antisymm
  · apply le_of_app_le
    intro g
    apply le_of_app_le
    intro x
    change app (Algebra.comp (closure f) g) x ≤ app (app (closure (app B f)) g) x
    rw [comp_apply]
    apply closure_le f
    · exact app_mono (le_closure (app B f) g) le_rfl
    · have h := app_mono (map_closure_le (app B f) g) (le_refl x)
      change app (Algebra.comp f (app (closure (app B f)) g)) x ≤ _ at h
      rwa [comp_apply] at h
  · apply le_of_app_le
    intro g
    change app (closure (app B f)) g ≤ Algebra.comp (closure f) g
    apply closure_le (app B f)
    · apply le_of_app_le
      intro x
      rw [comp_apply]
      exact le_closure f (app g x)
    · apply le_of_app_le
      intro x
      change app (Algebra.comp f (Algebra.comp (closure f) g)) x ≤ _
      simp only [comp_apply]
      exact map_closure_le f (app g x)

/-- Closing `S f` pointwise closes each `f x` independently. -/
theorem universe_comp_s_eq_s_comp_b_universe :
    Algebra.comp V (Algebra.denote .s) = Algebra.comp (Algebra.denote .s) (app B V) := by
  apply ext
  intro f
  rw [comp_apply, comp_apply]
  change closure (app (Algebra.denote .s) f) = app (Algebra.denote .s) (Algebra.comp V f)
  apply le_antisymm
  · apply le_of_app_le
    intro g
    apply closure_le (app (Algebra.denote .s) f)
    · apply le_of_app_le
      intro x
      rw [subs_apply, comp_apply]
      exact le_closure (app f x) (app g x)
    · apply le_of_app_le
      intro x
      rw [subs_apply, subs_apply, comp_apply]
      exact map_closure_le (app f x) (app g x)
  · apply le_of_app_le
    intro g
    apply le_of_app_le
    intro x
    rw [subs_apply, comp_apply]
    change app (closure (app f x)) (app g x) ≤ app (app (closure (app (Algebra.denote .s) f)) g) x
    apply closure_le (app f x)
    · exact app_mono (le_closure (app (Algebra.denote .s) f) g) le_rfl
    · have h := app_mono (map_closure_le (app (Algebra.denote .s) f) g) (le_refl x)
      rwa [subs_apply] at h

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

theorem comp_self_eq_bot_iff (f : Behavior) : Algebra.comp f f = BOT ↔ f = BOT := by
  constructor
  · intro hh
    have hb : app f (app f TOP) = BOT := by
      have h := congrArg (fun t => app t TOP) hh
      rwa [comp_apply, bot_apply] at h
    have hs := ((app_mono le_rfl (_root_.bot_le : BOT ≤ app f TOP)).trans_eq hb).antisymm
      _root_.bot_le
    by_contra hf
    have ht := app_top_eq_top_of_strict_of_ne_bot f hs hf
    rw [ht, ht] at hb
    exact top_ne_bot hb
  · rintro rfl
    apply Algebra.ext
    intro x
    change app (Algebra.comp BOT BOT) x = app BOT x
    simp only [comp_apply, bot_apply]

theorem comp_div_wb : Algebra.comp div (app (Algebra.denote .w) B) = div := by
  apply Algebra.ext
  intro f
  change app (Algebra.comp div (app (Algebra.denote .w) B)) f = app div f
  have hw : app (app (Algebra.denote .w) B) f = Algebra.comp f f :=
    Algebra.w_apply B f
  rw [comp_apply, hw]
  by_cases hf : f = BOT
  · rw [hf, (comp_self_eq_bot_iff BOT).mpr rfl]
  · rw [div_eq_top_of_ne_bot (mt (comp_self_eq_bot_iff f).mp hf), div_eq_top_of_ne_bot hf]

theorem copy_div : app (Algebra.denote .w : Behavior) div = div := by
  apply ext
  intro x
  change Algebra.denote .w ⬝ div ⬝ x = app div x
  rw [Algebra.w_apply]
  change app (app div x) x = app div x
  by_cases hx : x = BOT
  · subst hx
    rw [div_bot, bot_apply]
  · rw [div_eq_top_of_ne_bot hx, top_apply]

/-- A strict function above a BOT reflector also reflects BOT. -/
theorem comp_div_eq_of_le_of_comp_div_eq (t h : Behavior) (ht : Algebra.comp div t = div)
    (hth : t ≤ h) (hh : h ≤ div) : Algebra.comp div h = div := by
  apply le_antisymm
  · exact (Algebra.comp_mono le_rfl hh).trans_eq div_is_closure.2
  · exact ht.ge.trans (Algebra.comp_mono le_rfl hth)

/-- A strict first operand makes substitution above DIV agree with substitution of TOP. -/
theorem strict_subs_eq_tran_of_div_le (f g : Behavior) (hf : f ≤ div) (hg : div ≤ g) :
    app (app (Algebra.denote .s) f) g = app (app (Algebra.denote .c) f) TOP := by
  apply Algebra.ext
  intro x
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) f) g) x =
    Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c) f) TOP) x
  rw [Algebra.s_apply, Algebra.c_apply]
  change app (app f x) (app g x) = app (app f x) TOP
  by_cases hx : x = BOT
  · subst x
    simp only [(le_div_iff_strict _).mp hf, bot_apply]
  · have htop : TOP ≤ app g x :=
      (div_eq_top_of_ne_bot hx).ge.trans (app_mono hg le_rfl)
    rw [_root_.le_top.antisymm htop]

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

theorem comp_div_k : Algebra.comp div (Algebra.denote .k : Behavior) = div := by
  apply ext
  intro x
  rw [comp_apply]
  by_cases hx : x = BOT
  · subst x
    rw [k_bot, div_bot]
  · have hkx : app (Algebra.denote .k : Behavior) x ≠ BOT := by
      intro h
      have h0 := congrArg (app · BOT) h
      rw [k_apply, bot_apply] at h0
      exact hx h0
    rw [div_eq_top_of_ne_bot hkx, div_eq_top_of_ne_bot hx]

theorem comp_k_div : Algebra.comp (Algebra.denote .k : Behavior) div = div := by
  apply ext
  intro x
  rw [comp_apply]
  by_cases hx : x = BOT
  · subst x
    rw [div_bot, k_bot]
  · rw [div_eq_top_of_ne_bot hx]
    apply ext
    intro y
    rw [k_apply, top_apply]

theorem comp_div_eq_top_or_app_bot_le_bot (t : Behavior) :
    Algebra.comp div t = TOP ∨ app t BOT ≤ BOT := by
  by_cases ht : app t BOT = BOT
  · exact Or.inr ht.le
  · left
    apply ext
    intro x
    rw [comp_apply, top_apply]
    exact _root_.le_top.antisymm
      ((div_eq_top_of_ne_bot ht).symm.le.trans (app_mono le_rfl (app_mono le_rfl _root_.bot_le)))

theorem intersection_bot_of_strict {a b : Behavior} (ha : app a BOT = BOT) (hb : app b BOT = BOT) :
    app (app (app P a) b) BOT = BOT := by
  rw [intersection_apply]
  exact (closure_le (a ⊔ b) le_rfl (by rw [sup_app, ha, hb, sup_idem])).antisymm _root_.bot_le

theorem closure_comp_le_comp_closure {a f : Behavior}
    (h : Algebra.comp f a ≤ Algebra.comp a f) :
    Algebra.comp (closure f) a ≤ Algebra.comp a (closure f) := by
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply]
  apply closure_le f
  · exact app_mono le_rfl (le_closure f x)
  · have hstep := app_mono h (le_refl (app (closure f) x))
    rw [comp_apply, comp_apply] at hstep
    exact hstep.trans (app_mono le_rfl (map_closure_le f x))

theorem comp_closure_le_closure_comp_of_preservesJoin {a f : Behavior}
    (ha : PreservesJoin a) (h : Algebra.comp a f ≤ Algebra.comp f a) :
    Algebra.comp a (closure f) ≤ Algebra.comp (closure f) a := by
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply]
  have hcl : closure f = fixed (falseSelector ⊔ app B f) := by
    have hv := congrArg (app · f) universe_eq_fixed_join
    change closure f = _ at hv
    simpa only [comp_apply, sup_app, k_apply, leastFixedPoint_apply] using hv
  conv_lhs => rw [hcl]
  obtain ⟨ac, rfl⟩ := ofCode_surjective a
  obtain ⟨xc, rfl⟩ := ofCode_surjective x
  apply (fixed_context_le_iff_unfold (falseSelector ⊔ app B f) _
    (.appRight ac (.appLeft .hole xc))).mpr
  intro n
  change app (ofCode ac) (app (unfold (falseSelector ⊔ app B f) n) (ofCode xc)) ≤
    app (closure f) (app (ofCode ac) (ofCode xc))
  induction n with
  | zero =>
    rw [unfold, bot_apply]
    exact (app_mono le_rfl (_root_.bot_le : BOT ≤ ofCode xc)).trans (le_closure f _)
  | succ n ih =>
    have hunf : app (unfold (falseSelector ⊔ app B f) (n + 1)) (ofCode xc) =
        ofCode xc ⊔ app f (app (unfold (falseSelector ⊔ app B f) n) (ofCode xc)) := by
      rw [unfold, sup_app, sup_app]
      have h1 : app (app falseSelector (unfold (falseSelector ⊔ app B f) n)) (ofCode xc) =
          ofCode xc := by
        rw [falseSelector, k_apply, identity_apply]
      rw [h1]
      exact congrArg (ofCode xc ⊔ ·) (Algebra.b_apply f _ (ofCode xc))
    rw [hunf, ha]
    refine sup_le (le_closure f _) ?_
    have hstep := app_mono h (le_refl (app (unfold (falseSelector ⊔ app B f) n) (ofCode xc)))
    rw [comp_apply, comp_apply] at hstep
    exact hstep.trans ((app_mono le_rfl ih).trans (map_closure_le f _))

theorem intersection_false_wb :
    app (app P falseSelector) (app (Algebra.denote .w) B) = V := by
  apply ext; intro x
  rw [intersection_apply]
  change app (closure (falseSelector ⊔ app (Algebra.denote .w) B)) x = closure x
  apply le_antisymm
  · apply closure_le _ (behavior_le_closure x)
    rw [sup_app, falseSelector, k_apply, wb_app]
    exact sup_le (identity_le_closure x) (closure_eq_comp_self x).symm.le
  · let y := app (closure (falseSelector ⊔ app (Algebra.denote .w) B)) x
    have hy : app (falseSelector ⊔ app (Algebra.denote .w) B) y ≤ y := map_closure_le _ x
    rw [sup_app, falseSelector, k_apply, wb_app] at hy
    have hI : I ≤ y := le_sup_left.trans hy
    have hcomp : Algebra.comp y y ≤ y := le_sup_right.trans hy
    have hcl : y = closure y :=
      closure_eq_of_identity_le_of_comp_self
        (le_antisymm hcomp (by
          apply le_of_app_le; intro z; rw [comp_apply]
          simpa only [identity_apply] using app_mono hI (le_refl (app y z))))
        hI
    calc closure x ≤ closure y := app_mono le_rfl (le_closure _ x)
      _ = y := hcl.symm

private theorem eq_top_or_eq_bot_of_le_double_bot {y : Behavior}
    (hy : y ≤ app (app y BOT) BOT) : y = TOP ∨ y = BOT := by
  by_cases htop : y = TOP
  · exact Or.inl htop
  · right
    obtain ⟨n, hk⟩ := (ne_top_iff_killed y).mp htop
    induction n using Nat.twoStepInduction with
    | zero => exact hk
    | one =>
      change app y BOT = BOT at hk
      exact (hy.trans_eq (by rw [hk, bot_apply])).antisymm _root_.bot_le
    | more n ih _ =>
      change applyList (app (app y BOT) BOT) (List.replicate n BOT) = BOT at hk
      exact ih (((applyList_mono hy _).trans_eq hk).antisymm _root_.bot_le)

theorem div_eq_closure_comp_k_k :
    div = closure (Algebra.comp (Algebra.denote .k : Behavior) (Algebra.denote .k : Behavior)) := by
  apply ext; intro x
  by_cases hx : x = BOT
  · subst x
    rw [div_bot]
    exact ((closure_le _ le_rfl (by rw [comp_apply, k_bot, k_bot])).antisymm _root_.bot_le).symm
  · rw [div_eq_top_of_ne_bot hx]
    let y := app (closure (Algebra.comp (Algebra.denote .k : Behavior)
      (Algebra.denote .k : Behavior))) x
    have hstep : app (Algebra.denote .k : Behavior) (app (Algebra.denote .k : Behavior) y) ≤ y := by
      simpa only [comp_apply] using map_closure_le
        (Algebra.comp (Algebra.denote .k : Behavior) (Algebra.denote .k : Behavior)) x
    have hbb : y ≤ app (app y BOT) BOT := by
      have h1 := app_mono (app_mono hstep (le_refl BOT)) (le_refl BOT)
      rwa [k_apply, k_apply] at h1
    rcases eq_top_or_eq_bot_of_le_double_bot hbb with htop | hbot
    · exact htop.symm
    · exact absurd ((le_closure _ x).trans_eq hbot |>.antisymm _root_.bot_le) hx

theorem div_eq_closure_comp_k_b :
    div = closure (Algebra.comp (Algebra.denote .k : Behavior) B) := by
  apply ext; intro x
  by_cases hx : x = BOT
  · subst x
    rw [div_bot]
    have hkb : app (Algebra.comp (Algebra.denote .k : Behavior) B) BOT = BOT := by
      rw [comp_apply]
      have hbb : app B BOT = BOT := by
        apply ext; intro g; apply ext; intro z
        rw [b_eval, bot_apply, bot_apply, bot_apply]
      rw [hbb, k_bot]
    exact ((closure_le _ le_rfl hkb.le).antisymm _root_.bot_le).symm
  · rw [div_eq_top_of_ne_bot hx]
    let y := app (closure (Algebra.comp (Algebra.denote .k : Behavior) B)) x
    have hstep : app (Algebra.denote .k : Behavior) (app B y) ≤ y := by
      simpa only [comp_apply] using map_closure_le
        (Algebra.comp (Algebra.denote .k : Behavior) B) x
    have hby : app B y ≤ app y BOT := by
      have h1 := app_mono hstep (le_refl BOT)
      rwa [k_apply] at h1
    have hbb : app y BOT ≤ app (app (app y BOT) BOT) BOT := by
      have h1 := app_mono (app_mono hby (le_refl BOT)) (le_refl BOT)
      rwa [b_eval, bot_apply] at h1
    rcases eq_top_or_eq_bot_of_le_double_bot hbb with htop | hbot
    · symm
      apply ext; intro z
      rw [top_apply]
      exact (htop.ge.trans (app_mono le_rfl _root_.bot_le)).antisymm' _root_.le_top
    · have hy0 : y = BOT := by
        have h1 : app (app B y) I ≤ app BOT I := app_mono (hby.trans_eq hbot) le_rfl
        rw [bot_apply] at h1
        have hy_le : y ≤ BOT := by
          apply le_of_app_le; intro z
          have h2 := app_mono h1 (le_refl z)
          rw [bot_apply]
          rwa [b_eval, identity_apply, bot_apply] at h2
        exact hy_le.antisymm _root_.bot_le
      exact absurd ((le_closure _ x).trans_eq hy0 |>.antisymm _root_.bot_le) hx

end Hstar.Observation.Behavior
