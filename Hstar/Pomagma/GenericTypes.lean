module

public import Hstar.BasicTypes
public import Hstar.Hereditary.CastPayloadMaps
public import Hstar.Polynomial.Inhabitants
public import Hstar.TypeIntersection
import Hstar.CombinatorEquations
import Hstar.A.Join
import Hstar.A.GeneratorCharacterization
import Hstar.A.Reduction
import Hstar.Pomagma.Binder
import Hstar.ArityJoin
import Hstar.CastComposition
import Hstar.ClosureLaws
import Hstar.Oracle.CompletedConstants
import Hstar.Polynomial.Compatibility
import Hstar.Polynomial.Composition
import Hstar.Div
import Hstar.ExactArityClashes
import Hstar.Hereditary.CodeCasts
import Hstar.Semi
import Hstar.StrictPairCompleteness

/-! Generic source rules for closure types and polynomial descriptors. -/

@[expose] public section

namespace Hstar.Pomagma.GenericTypes

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction (IsClosure)
open Hereditary (CastGen Fun)
open Hstar.Polynomial (Valid constant constructorValue constructorValue_apply)
open Hereditary.CodeCombinator (pair_fst pair_snd)

local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

theorem closure_fixes_top {t : Behavior} (ht : IsClosure t) : app t TOP = TOP :=
  ht.top_fixed

theorem closure_fixes_image {t : Behavior} (ht : IsClosure t) (x : Behavior) :
    app t (app t x) = app t x := ht.idempotent x

theorem closure_fixed_of_le {t x : Behavior} (ht : IsClosure t) (h : app t x ≤ x) :
    app t x = x := h.antisymm (ht.extensive x)

theorem closure_div_comp {t : Behavior} (ht : IsClosure t) (h : app t BOT = BOT) :
    Algebra.comp div t = div := ht.div_comp h

/-- A one-sided comparison of the two composition orders gives their intersection
in the indicated order. -/
theorem comp_eq_intersection_of_swap_le {a b : Behavior} (ha : IsClosure a) (hb : IsClosure b)
    (hswap : Algebra.comp b a ≤ Algebra.comp a b) :
    Algebra.comp a b = app (app (Algebra.denote .intersection) a) b := by
  rw [intersection_apply, ← ha.comp_isClosure_iff hb, ha.comp_isClosure_iff_preserves_fixed hb]
  intro x hx
  have h := app_mono hswap (le_rfl : x ≤ x)
  simp only [Behavior.comp_apply, hx] at h
  exact h.antisymm (hb.extensive _)

/-- BOT and I suffice to check preservation of the SEMI inhabitants by a closure. -/
theorem comp_semi_eq_intersection {a : Behavior}
    (hbot : app rawSemi (app a BOT) = app a BOT) (hid : app rawSemi (app a I) = app a I)
    (ha : IsClosure a) :
    Algebra.comp a rawSemi = app (app (Algebra.denote .intersection) a) rawSemi := by
  rw [rawSemi_eq_semiCandidate] at hbot hid ⊢
  rw [intersection_apply, ← ha.comp_isClosure_iff closure_semiCandidate,
    ha.comp_isClosure_iff_preserves_fixed closure_semiCandidate]
  intro x hx
  rcases (semiCandidate_fixed_iff x).mp hx with rfl | rfl | rfl
  · exact hbot
  · exact hid
  · rw [ha.top_fixed, semiCandidate_top]

theorem additive_app {t : Behavior} (ht : PreservesJoin t) (x y : Behavior) :
    app t (x ⊔ y) = app t x ⊔ app t y := ht x y

theorem additiveJoinSection {t : Behavior} (ht : PreservesJoin t) (x : Behavior) :
    Algebra.comp t (app (Algebra.denote .j) x) =
      Algebra.comp (app (Algebra.denote .j) (app t x)) t := by
  apply ext
  intro y
  simpa only [Behavior.comp_apply, j_apply] using ht x y

theorem additive_bot : PreservesJoin (Bot.bot : Behavior) := bot_preservesJoin

theorem additive_top : PreservesJoin (Top.top : Behavior) := top_preservesJoin

theorem additive_identity : PreservesJoin (Algebra.denote .identity : Behavior) :=
  identity_preservesJoin

theorem additive_k : PreservesJoin (Algebra.denote .k : Behavior) := k_preservesJoin

theorem additive_k_app (x : Behavior) : PreservesJoin (app (Algebra.denote .k) x) := by
  intro y z
  rw [k_apply, k_apply, k_apply, sup_idem]

theorem additive_false : PreservesJoin falseSelector := by
  intro x y
  apply ext
  intro z
  rw [falseSelector_apply, sup_app, falseSelector_apply, falseSelector_apply, sup_idem]

theorem additive_j : PreservesJoin (Algebra.denote .j : Behavior) := by
  intro x y
  apply ext
  intro z
  rw [j_apply, sup_app, j_apply, j_apply]
  simpa only [sup_idem] using sup_sup_sup_comm x y z z

theorem additive_j_app (x : Behavior) : PreservesJoin (app (Algebra.denote .j) x) := by
  intro y z
  rw [j_apply, j_apply, j_apply]
  simpa only [sup_idem] using sup_sup_sup_comm x x y z

theorem additive_div : PreservesJoin div := div_preservesJoin

theorem additive_a : PreservesJoin aConstructor := by
  intro f g
  apply le_antisymm
  · apply (aConstructor_head_le_iff (f ⊔ g) [] _).mpr
    intro r s hrs
    change app (app (f ⊔ g) r) s ≤ _
    rw [sup_app, sup_app]
    exact sup_le_sup (aBind_instance_le f [] hrs) (aBind_instance_le g [] hrs)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem additive_b : PreservesJoin (Algebra.denote .b : Behavior) := by
  intro f g
  apply ext; intro x; apply ext; intro y
  simp only [b_eval, sup_app]

theorem additive_s : PreservesJoin (Algebra.denote .s : Behavior) := by
  intro f g
  apply ext; intro x; apply ext; intro y
  simp only [subs_apply, sup_app]

theorem additive_cb_app (x : Behavior) :
    PreservesJoin (app (app (Algebra.denote .c) (Algebra.denote .b)) x) := by
  intro f g
  apply ext; intro y
  simp only [cb_app, Behavior.comp_apply, sup_app]

theorem additive_cc_app (x : Behavior) :
    PreservesJoin (app (app (Algebra.denote .c) (Algebra.denote .c)) x) := by
  intro f g
  apply ext; intro y
  simp only [tran_apply, sup_app]

theorem additive_ci_app (x : Behavior) : PreservesJoin (box x) := by
  intro f g
  simp only [box_apply, sup_app]

theorem additive_cs_app (x : Behavior) :
    PreservesJoin (app (app (Algebra.denote .c) (Algebra.denote .s)) x) := by
  intro f g
  apply ext; intro y
  simp only [tran_apply, subs_apply, sup_app]

theorem additive_inl_app (x : Behavior) : PreservesJoin (inl x) := by
  intro f g
  apply ext; intro y
  simp only [inl_apply, sup_app]

theorem additive_inr_app (x : Behavior) : PreservesJoin (inr x) := by
  intro f g
  apply ext; intro y
  simp only [inr_apply, sup_app, sup_idem]

theorem additive_closure {t : Behavior} (ht : PreservesJoin t) : PreservesJoin (closure t) :=
  closure_preservesJoin ht

theorem additive_comp {s t : Behavior} (hs : PreservesJoin s) (ht : PreservesJoin t) :
    PreservesJoin (Algebra.comp s t) :=
  comp_preservesJoin hs ht

theorem additive_join {s t : Behavior} (hs : PreservesJoin s) (ht : PreservesJoin t) :
    PreservesJoin (s ⊔ t) := by
  intro x y
  rw [sup_app, sup_app, sup_app, hs x y, ht x y]
  exact sup_sup_sup_comm _ _ _ _

theorem closureFixedPoint_eq :
    (Algebra.denote .closureFixedPoint : Behavior) =
      Algebra.comp (Algebra.denote .leastFixedPoint)
        (app (Algebra.denote .b) (Algebra.denote .closure)) := by
  apply ext
  intro f
  rw [TypeConstruction.closureFixedPoint_apply, Behavior.comp_apply, leastFixedPoint_apply]
  rfl

theorem additive_aBind {t : Behavior} (ht : PreservesJoin t) (f : Behavior) :
    app t (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) t) f) :=
  aBind_preservesJoin_comm f _ _ ht (doublePost_apply _ f)

abbrev mixedCastCallback (g h : Behavior) : Behavior :=
  let B := (Algebra.denote Term.b : Behavior)
  let CB := app (Algebra.denote Term.c) B
  let lift := Algebra.comp (app B B)
  Algebra.comp (app B aConstructor) (Algebra.comp (app B (app CB h)) (lift (lift g)))

/-- The source abstraction of
`ABIND r s. ABIND t u. COMP (g r s) (h t u)`.
The binders select their pairs independently. -/
abbrev mixedCastComposition (g h : Behavior) : Behavior := app aConstructor (mixedCastCallback g h)

theorem mixedCastComposition_le_iff (g h z : Behavior) :
    mixedCastComposition g h ≤ z ↔
      ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
        Algebra.comp (app (app g r) s) (app (app h t) u) ≤ z := by
  let B := (Algebra.denote Term.b : Behavior)
  have houter (r s : Behavior) :
      app (app (mixedCastCallback g h) r) s =
        app aConstructor (app (app B (app B (app B (app (app g r) s)))) h) := by
    simp only [mixedCastCallback, B, Behavior.comp_apply, b_eval, tran_apply]
  have hinner (f t u : Behavior) :
      app (app (app (app B (app B (app B f))) h) t) u = Algebra.comp f (app (app h t) u) := by
    simp only [B, b_eval]
    rfl
  have hhead := aConstructor_head_le_iff (mixedCastCallback g h) [] z
  simp only [applyList, houter] at hhead
  rw [mixedCastComposition, hhead]
  constructor
  · intro hb r s t u hrs htu
    have hi := (aConstructor_head_le_iff _ [] z).mp (hb r s hrs) t u htu
    simpa only [applyList, hinner] using hi
  · intro hb r s hrs
    apply (aConstructor_head_le_iff _ [] z).mpr
    intro t u htu
    simpa only [applyList, hinner] using hb r s t u hrs htu

theorem mixedCastComposition_le (g h : Behavior) :
    mixedCastComposition g h ≤ Algebra.comp (app aConstructor g) (app aConstructor h) :=
  (mixedCastComposition_le_iff _ _ _).mpr fun _ _ _ _ hrs htu =>
    TypeConstruction.aBind_instance_comp_le g h hrs htu

theorem additive_mixedCastComposition (g h : Behavior) (hj : PreservesJoin (app aConstructor g)) :
    Algebra.comp (app aConstructor g) (app aConstructor h) = mixedCastComposition g h :=
  ((TypeConstruction.aBind_comp_le_iff _ _ _ hj).mpr
    ((mixedCastComposition_le_iff _ _ _).mp le_rfl)).antisymm (mixedCastComposition_le g h)

theorem additive_aBind_closure {g : Behavior} (hj : PreservesJoin (app aConstructor g))
    (he : I ≤ app aConstructor g) (hm : mixedCastComposition g g ≤ app aConstructor g) :
    IsClosure (app aConstructor g) :=
  (TypeConstruction.isClosure_aBind_iff_mixed_absorption g hj).mpr
    ⟨he, (mixedCastComposition_le_iff _ _ _).mp hm⟩

theorem additive_fixes_a {t : Behavior} (ht : PreservesJoin t)
    (hp : Algebra.comp (app (Algebra.denote .b) t) (Algebra.denote .pair) =
      Algebra.denote .pair) :
    app t aConstructor = aConstructor := by
  have h := additive_aBind ht (Algebra.denote .pair)
  rw [hp, aBind_pair] at h
  exact h

theorem div_comp_sandwich {t f g : Behavior} (ht : t ≤ f) (hf : f ≤ div)
    (hg : g ≤ div) (hc : Algebra.comp t g = div) : Algebra.comp f g = div :=
  ((Algebra.comp_mono hf hg).trans_eq div_is_closure.2).antisymm
    (hc.ge.trans (Algebra.comp_mono ht le_rfl))

/-- A guarded constructor agrees with its constructor on fixed inputs
whose guard evaluates to bottom. -/
theorem guarded_constructor {c e t x : Behavior} (ht : app t x = x)
    (he : app e x = BOT) :
    app (Algebra.comp (app (app (Algebra.denote .s)
      (Algebra.comp (Algebra.denote .j) c)) e) t) x = app c x := by
  rw [Behavior.comp_apply, ht, subs_apply, Behavior.comp_apply, j_apply, he, sup_bot_eq]

theorem simple_is_code {c : Behavior} (hc : Hereditary.IsCodeTerm c) :
    Hereditary.IsLiteralCode c := by
  induction hc with
  | var => exact .var
  | any => exact .lit TypeConstruction.isClosure_identity
  | arr _ _ ha hb => exact .arrow ha hb

/-- Lift function-type conjugation through the two pair arguments. -/
def generatorArrow : Behavior :=
  (LambdaKappa.lam (.lam (.lam (.lam
    (.app (.app (.var 4) (.app (.app (.var 3) (.var 1)) (.var 0)))
      (.app (.app (.var 2) (.var 1)) (.var 0)))))) :
    LambdaKappa 1).denote (fun _ => Algebra.denote .typeArrow)

theorem generatorArrow_apply (a b r s : Behavior) :
    Hereditary.inst (app (app generatorArrow a) b) r s =
      TypeConstruction.arrow (Hereditary.inst a r s) (Hereditary.inst b r s) := by
  rw [Hereditary.inst, generatorArrow, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  rfl

/-- The pair (CI TOP, K) makes every partial arrow generator return TOP under A. -/
theorem a_comp_generatorArrow : Algebra.comp aConstructor generatorArrow = TOP := by
  let k : Behavior := Algebra.denote .k
  let r : Behavior := box TOP
  have hr : Algebra.Admissible r k := by
    have h : Algebra.comp r k = I := by
      apply ext
      intro y
      rw [Behavior.comp_apply, Behavior.identity_apply]
      change app (box TOP) (app (Algebra.denote .k) y) = y
      rw [box_apply, k_apply]
    exact h.le
  apply ext
  intro a
  rw [Behavior.comp_apply, top_apply]
  apply ext
  intro s
  apply ext
  intro f
  apply ext
  intro x
  simp only [top_apply]
  apply le_antisymm le_top
  have h := aBind_instance_le (app generatorArrow a) [s, f, x] hr
  change app (app (Hereditary.inst (app (app generatorArrow a) r) k s) f) x ≤
    app (app (app (app aConstructor (app generatorArrow a)) s) f) x at h
  rw [generatorArrow_apply, TypeConstruction.arrow_apply] at h
  simpa only [Hereditary.inst, r, k, box_apply, k_apply, top_apply] using h

/-- The admissible pair `(BOT, TOP)` makes `A GENARROW` equal `TOP`. -/
theorem a_app_generatorArrow : app aConstructor generatorArrow = TOP := by
  have hadm : Algebra.Admissible BOT TOP := by
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.comp BOT TOP) x ≤ app I x
    rw [Behavior.comp_apply, bot_apply]
    exact _root_.bot_le
  apply ext; intro r; apply ext; intro s; apply ext; intro f; apply ext; intro x
  simp only [top_apply]
  apply le_antisymm le_top
  have h := aBind_instance_le generatorArrow [r, s, f, x] hadm
  change app (app (Hereditary.inst (app (app generatorArrow BOT) TOP) r s) f) x ≤ _ at h
  rw [generatorArrow_apply, TypeConstruction.arrow_apply] at h
  simpa only [applyList, Hereditary.inst, top_apply] using h

theorem tran_generatorArrow_top :
    app (app (Algebra.denote .c) generatorArrow) TOP = TOP := by
  apply ext; intro a; apply ext; intro r; apply ext; intro s; apply ext; intro f; apply ext; intro x
  rw [tran_apply]
  change app (app (Hereditary.inst (app (app generatorArrow a) TOP) r s) f) x = _
  rw [generatorArrow_apply, TypeConstruction.arrow_apply]
  simp only [Hereditary.inst, top_apply]

theorem tran_generatorArrow_bot :
    app (app (Algebra.denote .c) generatorArrow) BOT = BOT := by
  apply ext; intro a; apply ext; intro r; apply ext; intro s; apply ext; intro f; apply ext; intro x
  rw [tran_apply]
  change app (app (Hereditary.inst (app (app generatorArrow a) BOT) r s) f) x = _
  rw [generatorArrow_apply, TypeConstruction.arrow_apply]
  simp only [Hereditary.inst, bot_apply]

theorem generatorArrow_b_false :
    app generatorArrow (app (Algebra.denote .b : Behavior) falseSelector) =
      app (Algebra.denote .b : Behavior)
        (app (Algebra.denote .b : Behavior) (Algebra.denote .b : Behavior)) := by
  apply ext; intro b; apply ext; intro r; apply ext; intro s; apply ext; intro f; apply ext; intro x
  change app (app (Hereditary.inst (app (app generatorArrow
    (app (Algebra.denote .b : Behavior) falseSelector)) b) r s) f) x = _
  rw [generatorArrow_apply, TypeConstruction.arrow_apply]
  simp only [Hereditary.inst, b_eval, falseSelector_apply]

theorem le_bot_of_generatorArrow_le_bot {a b : Behavior}
    (h : app (app generatorArrow a) b ≤ BOT) : b ≤ BOT := by
  have htop : app (app (app b TOP) TOP) TOP ≤ BOT := by
    have h4 := app_mono (app_mono (app_mono (app_mono h (le_refl TOP)) (le_refl TOP))
      (le_refl TOP)) (le_refl TOP)
    change app (app (Hereditary.inst (app (app generatorArrow a) b) TOP TOP) TOP) TOP ≤ _ at h4
    rw [generatorArrow_apply, TypeConstruction.arrow_apply] at h4
    simpa only [Hereditary.inst, top_apply, bot_apply] using h4
  have h2 : app (app b TOP) TOP ≤ BOT := by
    apply le_of_app_le; intro x
    rw [bot_apply]
    exact (app_mono le_rfl _root_.le_top).trans htop
  have h1 : app b TOP ≤ BOT := by
    apply le_of_app_le; intro x
    rw [bot_apply]
    exact (app_mono le_rfl _root_.le_top).trans h2
  apply le_of_app_le; intro x
  rw [bot_apply]
  exact (app_mono le_rfl _root_.le_top).trans h1

theorem top_le_of_top_le_generatorArrow {a b : Behavior}
    (h : TOP ≤ app (app generatorArrow a) b) : TOP ≤ b := by
  have hbot : TOP ≤ app (app (app b BOT) BOT) BOT := by
    have h4 := app_mono (app_mono (app_mono (app_mono h (le_refl BOT)) (le_refl BOT))
      (le_refl BOT)) (le_refl BOT)
    change _ ≤ app (app (Hereditary.inst (app (app generatorArrow a) b) BOT BOT) BOT) BOT at h4
    rw [generatorArrow_apply, TypeConstruction.arrow_apply] at h4
    simpa only [Hereditary.inst, top_apply, bot_apply] using h4
  have h2 : TOP ≤ app (app b BOT) BOT := by
    apply le_of_app_le; intro x
    rw [top_apply]
    exact hbot.trans (app_mono le_rfl _root_.bot_le)
  have h1 : TOP ≤ app b BOT := by
    apply le_of_app_le; intro x
    rw [top_apply]
    exact h2.trans (app_mono le_rfl _root_.bot_le)
  apply le_of_app_le; intro x
  rw [top_apply]
  exact h1.trans (app_mono le_rfl _root_.bot_le)

/-- `COMP A TYPEARR = TYPELIT TOP`: `(CI TOP, K)` attains `PAIR TOP TOP` for every domain. -/
theorem a_comp_arr :
    Algebra.comp aConstructor Hereditary.CodeCombinator.arr =
      Hereditary.CodeCombinator.lit TOP := by
  let k : Behavior := Algebra.denote .k
  let r : Behavior := box TOP
  have hr : Algebra.Admissible r k := by
    have h : Algebra.comp r k = I := by
      apply ext; intro y
      rw [Behavior.comp_apply, Behavior.identity_apply]
      change app (box TOP) (app (Algebra.denote .k) y) = y
      rw [box_apply, k_apply]
    exact h.le
  apply ext; intro a
  rw [Behavior.comp_apply, Hereditary.CodeCombinator.lit, k_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff (app Hereditary.CodeCombinator.arr a) [] _).mpr
    intro u v _
    change app (app (app Hereditary.CodeCombinator.arr a) u) v ≤ Algebra.pair TOP TOP
    rw [Hereditary.CodeCombinator.arr_apply]
    exact app_mono (app_mono le_rfl _root_.le_top) _root_.le_top
  · have h := aBind_instance_le (app Hereditary.CodeCombinator.arr a) [] hr
    change app (app (app Hereditary.CodeCombinator.arr a) r) k ≤ _ at h
    rw [Hereditary.CodeCombinator.arr_apply] at h
    have ht1 : TypeConstruction.arrow (app (app a k) Hereditary.CodeCombinator.sndSel)
        (app (app r k) Hereditary.CodeCombinator.fstSel) = TOP := by
      apply ext; intro f; apply ext; intro x
      rw [TypeConstruction.arrow_apply]
      simp only [r, k, box_apply, k_apply, top_apply]
    have ht2 : TypeConstruction.arrow (app (app a k) Hereditary.CodeCombinator.fstSel)
        (app (app r k) Hereditary.CodeCombinator.sndSel) = TOP := by
      apply ext; intro f; apply ext; intro x
      rw [TypeConstruction.arrow_apply]
      simp only [r, k, box_apply, k_apply, top_apply]
    rwa [ht1, ht2] at h

/-- `APP A TYPEARR = TYPELIT TOP`: `(BOT, TOP)` attains `PAIR TOP TOP` for every pair input. -/
theorem a_app_arr :
    app aConstructor Hereditary.CodeCombinator.arr = Hereditary.CodeCombinator.lit TOP := by
  have hadm : Algebra.Admissible BOT TOP := by
    apply Algebra.le_of_app_le; intro x
    change app (Algebra.comp BOT TOP) x ≤ app I x
    rw [Behavior.comp_apply, bot_apply]
    exact _root_.bot_le
  apply ext; intro p
  rw [Hereditary.CodeCombinator.lit, k_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff Hereditary.CodeCombinator.arr [p] _).mpr
    intro r s _
    change app (app (app Hereditary.CodeCombinator.arr r) s) p ≤ Algebra.pair TOP TOP
    rw [Hereditary.CodeCombinator.arr_apply]
    exact app_mono (app_mono le_rfl _root_.le_top) _root_.le_top
  · have h := aBind_instance_le Hereditary.CodeCombinator.arr [p] hadm
    change app (app (app Hereditary.CodeCombinator.arr BOT) TOP) p ≤ _ at h
    rw [Hereditary.CodeCombinator.arr_apply] at h
    have ht1 : TypeConstruction.arrow (app (app BOT p) Hereditary.CodeCombinator.sndSel)
        (app (app TOP p) Hereditary.CodeCombinator.fstSel) = TOP := by
      apply ext; intro f; apply ext; intro x
      rw [TypeConstruction.arrow_apply]
      simp only [top_apply]
    have ht2 : TypeConstruction.arrow (app (app BOT p) Hereditary.CodeCombinator.fstSel)
        (app (app TOP p) Hereditary.CodeCombinator.sndSel) = TOP := by
      apply ext; intro f; apply ext; intro x
      rw [TypeConstruction.arrow_apply]
      simp only [top_apply]
    rwa [ht1, ht2] at h

theorem tran_arr_top :
    app (app (Algebra.denote .c) Hereditary.CodeCombinator.arr) TOP =
      app (Algebra.denote .k : Behavior) (Hereditary.CodeCombinator.lit TOP) := by
  apply ext; intro a; apply ext; intro p
  rw [tran_apply, k_apply, Hereditary.CodeCombinator.arr_apply,
    Hereditary.CodeCombinator.lit, k_apply]
  refine congrArg₂ Algebra.pair ?_ ?_
  · apply ext; intro f; apply ext; intro x
    rw [TypeConstruction.arrow_apply]; simp only [top_apply]
  · apply ext; intro f; apply ext; intro x
    rw [TypeConstruction.arrow_apply]; simp only [top_apply]

theorem tran_arr_bot :
    app (app (Algebra.denote .c) Hereditary.CodeCombinator.arr) BOT =
      app (Algebra.denote .k : Behavior) (Hereditary.CodeCombinator.lit BOT) := by
  apply ext; intro a; apply ext; intro p
  rw [tran_apply, k_apply, Hereditary.CodeCombinator.arr_apply,
    Hereditary.CodeCombinator.lit, k_apply]
  refine congrArg₂ Algebra.pair ?_ ?_
  · apply ext; intro f; apply ext; intro x
    rw [TypeConstruction.arrow_apply]; simp only [bot_apply]
  · apply ext; intro f; apply ext; intro x
    rw [TypeConstruction.arrow_apply]; simp only [bot_apply]

theorem codeGen_comp_arr_var :
    Algebra.comp Hereditary.CodeCombinator.codeGen
        (app Hereditary.CodeCombinator.arr (Algebra.denote .identity : Behavior)) =
      Algebra.comp (app generatorArrow falseSelector) Hereditary.CodeCombinator.codeGen := by
  apply ext; intro b; apply ext; intro r; apply ext; intro s
  rw [Behavior.comp_apply, Behavior.comp_apply, Hereditary.CodeCombinator.codeGen_apply,
    Hereditary.CodeCombinator.arr_apply, pair_fst]
  change TypeConstruction.arrow (app (app I (Algebra.pair r s)) Hereditary.CodeCombinator.sndSel)
      (app (app b (Algebra.pair r s)) Hereditary.CodeCombinator.fstSel) =
    Hereditary.inst (app (app generatorArrow falseSelector)
      (app Hereditary.CodeCombinator.codeGen b)) r s
  rw [generatorArrow_apply, Behavior.identity_apply, pair_snd]
  simp only [Hereditary.inst, falseSelector_apply, Hereditary.CodeCombinator.codeGen_apply]

theorem codeGen_comp_arr_bot :
    Algebra.comp Hereditary.CodeCombinator.codeGen (app Hereditary.CodeCombinator.arr BOT) =
      Algebra.comp (app generatorArrow BOT) Hereditary.CodeCombinator.codeGen := by
  apply ext; intro b; apply ext; intro r; apply ext; intro s
  rw [Behavior.comp_apply, Behavior.comp_apply, Hereditary.CodeCombinator.codeGen_apply,
    Hereditary.CodeCombinator.arr_apply, pair_fst]
  change TypeConstruction.arrow (app (app BOT (Algebra.pair r s)) Hereditary.CodeCombinator.sndSel)
      (app (app b (Algebra.pair r s)) Hereditary.CodeCombinator.fstSel) =
    Hereditary.inst (app (app generatorArrow BOT)
      (app Hereditary.CodeCombinator.codeGen b)) r s
  rw [generatorArrow_apply]
  simp only [Hereditary.inst, bot_apply, Hereditary.CodeCombinator.codeGen_apply]

theorem codeGen_comp_arr_top :
    Algebra.comp Hereditary.CodeCombinator.codeGen (app Hereditary.CodeCombinator.arr TOP) =
      Algebra.comp (app generatorArrow TOP) Hereditary.CodeCombinator.codeGen := by
  apply ext; intro b; apply ext; intro r; apply ext; intro s
  rw [Behavior.comp_apply, Behavior.comp_apply, Hereditary.CodeCombinator.codeGen_apply,
    Hereditary.CodeCombinator.arr_apply, pair_fst]
  change TypeConstruction.arrow (app (app TOP (Algebra.pair r s)) Hereditary.CodeCombinator.sndSel)
      (app (app b (Algebra.pair r s)) Hereditary.CodeCombinator.fstSel) =
    Hereditary.inst (app (app generatorArrow TOP)
      (app Hereditary.CodeCombinator.codeGen b)) r s
  rw [generatorArrow_apply]
  simp only [Hereditary.inst, top_apply, Hereditary.CodeCombinator.codeGen_apply]

theorem codeGen_comp_arr_lit (c : Behavior) :
    Algebra.comp Hereditary.CodeCombinator.codeGen
        (app Hereditary.CodeCombinator.arr (Hereditary.CodeCombinator.lit c)) =
      Algebra.comp (app generatorArrow (app (Algebra.denote .k : Behavior)
        (app (Algebra.denote .k : Behavior) c))) Hereditary.CodeCombinator.codeGen := by
  apply ext; intro b; apply ext; intro r; apply ext; intro s
  rw [Behavior.comp_apply, Behavior.comp_apply, Hereditary.CodeCombinator.codeGen_apply,
    Hereditary.CodeCombinator.arr_apply, pair_fst]
  change TypeConstruction.arrow
      (app (app (Hereditary.CodeCombinator.lit c) (Algebra.pair r s)) Hereditary.CodeCombinator.sndSel)
      (app (app b (Algebra.pair r s)) Hereditary.CodeCombinator.fstSel) =
    Hereditary.inst (app (app generatorArrow
      (app (Algebra.denote .k : Behavior) (app (Algebra.denote .k : Behavior) c)))
      (app Hereditary.CodeCombinator.codeGen b)) r s
  rw [generatorArrow_apply, Hereditary.CodeCombinator.lit, k_apply, pair_snd]
  simp only [Hereditary.inst, k_apply, Hereditary.CodeCombinator.codeGen_apply]

theorem cov_ret : Fun true (Algebra.denote .k) := .ret k_apply

theorem contra_sec : Fun false falseSelector := .sec falseSelector_apply

theorem cast_ret : CastGen (Algebra.denote .k) := .ret k_apply

theorem cov_const {c : Behavior} (h : IsClosure c) :
    Fun true (app (Algebra.denote .k) (app (Algebra.denote .k) c)) :=
  .const true h (fun r s => by rw [Hereditary.inst, k_apply, k_apply])

theorem contra_const {c : Behavior} (h : IsClosure c) :
    Fun false (app (Algebra.denote .k) (app (Algebra.denote .k) c)) :=
  .const false h (fun r s => by rw [Hereditary.inst, k_apply, k_apply])

theorem cast_const {c : Behavior} (h : IsClosure c) (hj : PreservesJoin c) (hb : app c BOT = BOT) :
    CastGen (app (Algebra.denote .k) (app (Algebra.denote .k) c)) :=
  .const h hj hb (fun r s => by rw [Hereditary.inst, k_apply, k_apply])

theorem cov_arrow {a b : Behavior} (ha : Fun false a) (hb : Fun true b) :
    Fun true (app (app generatorArrow a) b) :=
  .arrow true ha hb (generatorArrow_apply a b)

theorem contra_arrow {a b : Behavior} (ha : Fun true a) (hb : Fun false b) :
    Fun false (app (app generatorArrow a) b) :=
  .arrow false ha hb (generatorArrow_apply a b)

theorem cast_arrow {a b : Behavior} (ha : Fun false a) (hb : CastGen b) :
    CastGen (app (app generatorArrow a) b) :=
  .arrow ha hb (generatorArrow_apply a b)

theorem castGen_closure {g : Behavior} (hg : CastGen g) : IsClosure (app aConstructor g) :=
  hg.isClosure

theorem castGen_additive {g : Behavior} (hg : CastGen g) : PreservesJoin (app aConstructor g) :=
  hg.preservesJoin

theorem castGen_strict {g : Behavior} (hg : CastGen g) : app (app aConstructor g) BOT = BOT :=
  hg.bot

theorem intersection_fixes {a d x : Behavior} (ha : app a x ≤ x) (hd : app d x ≤ x) :
    app (intersection a d) x = x :=
  (intersection_fixed_iff a d x).mpr ⟨ha, hd⟩

theorem intersection_fixes_left {a d x : Behavior} (h : app (intersection a d) x = x) :
    app a x ≤ x := ((intersection_fixed_iff a d x).mp h).1

theorem intersection_fixes_right {a d x : Behavior} (h : app (intersection a d) x = x) :
    app d x ≤ x := ((intersection_fixed_iff a d x).mp h).2

def PreservesClosures (f : Behavior) : Prop := ∀ t, IsClosure t → IsClosure (app f t)

theorem recursive_closure (f : Behavior) : IsClosure (TypeConstruction.closedFixedPoint f) :=
  TypeConstruction.isClosure_closedFixedPoint f

theorem recursive_unfold {f : Behavior} (hf : PreservesClosures f) :
    TypeConstruction.closedFixedPoint f = app f (TypeConstruction.closedFixedPoint f) :=
  TypeConstruction.closedFixedPoint_unfold_of_preserves f hf

theorem intersection_step_preserves (a f : Behavior) :
    PreservesClosures (Algebra.comp (app (Algebra.denote .intersection) a) f) := by
  intro t _
  rw [Observation.Behavior.comp_apply, intersection_apply]
  exact closure_intersection a (app f t)

/-- A closure invariant preserved by the step (as an inequality) contains its least fixed point. -/
theorem fixed_in_closure_of_le {t f : Behavior} (ht : IsClosure t)
    (hb : app t BOT = BOT)
    (hs : Algebra.comp t (Algebra.comp f t) ≤ Algebra.comp f t) :
    app t (app (Algebra.denote .leastFixedPoint) f) =
      app (Algebra.denote .leastFixedPoint) f := by
  rw [leastFixedPoint_apply]
  apply le_antisymm _ (ht.extensive _)
  obtain ⟨code, rfl⟩ := ofCode_surjective t
  apply (fixed_context_le_iff_unfold f _ (.appRight code .hole)).mpr
  have hf (n : Nat) : app (ofCode code) (unfold f n) = unfold f n := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      have h := app_mono hs (le_refl (unfold f n))
      simp only [Observation.Behavior.comp_apply, ih] at h
      exact h.antisymm (ht.extensive _)
  intro n
  change app (ofCode code) (unfold f n) ≤ _
  rw [hf]
  exact unfold_le_fixed f n

/-- A closure invariant preserved by the step contains its least fixed point. -/
theorem fixed_in_closure {t f : Behavior} (ht : IsClosure t)
    (hb : app t BOT = BOT)
    (hs : Algebra.comp t (Algebra.comp f t) = Algebra.comp f t) :
    app t (app (Algebra.denote .leastFixedPoint) f) =
      app (Algebra.denote .leastFixedPoint) f :=
  fixed_in_closure_of_le ht hb hs.le

/-- The join of the constructors with greatest payloads is the exact
envelope tested by polynomial erasure. -/
def envelope {m : Nat} (a : Fin m → Nat) : Behavior :=
  Finset.univ.sup (fun i : Fin m => constructorValue i (List.replicate (a i) TOP))

private theorem apply_envelope_le {m : Nat} (a : Fin m → Nat)
    (xs : List Behavior) (z : Behavior)
    (h : ∀ i : Fin m, applyList (constructorValue i (List.replicate (a i) TOP)) xs ≤ z) :
    applyList (envelope a) xs ≤ z := by
  unfold envelope
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, applyList_bot]; exact _root_.bot_le
  | insert i s hi ih =>
    rw [Finset.sup_insert, applyList_sup]
    exact sup_le (h i) ih

theorem valid_iff_le_envelope {m : Nat} (a : Fin m → Nat) (x : Behavior) :
    Valid a x ↔ x ≤ envelope a := by
  constructor
  · intro hx
    apply le_of_applyList_fin m
    intro env
    let hs := (List.ofFn env).reverse
    let z := applyList (envelope a) hs
    have he (i : Fin m) : env i ≤ constant (a i) z := by
      apply le_of_applyList_fin (a i)
      intro args
      rw [show applyList (constant (a i) z) (List.ofFn args).reverse = z from
        raise_iterate_applyList _ _ _ (by simp)]
      have hbounds : List.Forall₂ (· ≤ ·) (List.ofFn args).reverse
          (List.replicate (a i) (TOP : Behavior)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro j hj hk
        simp only [List.get_eq_getElem, List.getElem_replicate]
        exact le_top
      apply (applyList_mono₂ le_rfl hbounds).trans
      rw [← constructorValue_apply i (List.replicate (a i) TOP) env]
      exact applyList_mono (Finset.le_sup (f := fun i => constructorValue i
        (List.replicate (a i) (TOP : Behavior))) (Finset.mem_univ i)) hs
    exact (applyList_mono₂ le_rfl ((ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr he)).trans (hx z)
  · intro hx z
    apply (applyList_mono hx _).trans
    apply apply_envelope_le
    intro i
    rw [constructorValue_apply]
    exact (raise_iterate_applyList _ _ _ (by simp)).le

private theorem raw_envelope_or_top {m : Nat} (a : Fin m → Nat) {e : Behavior}
    (he : envelope a = e) (x : Behavior) :
    app (Hstar.Polynomial.raw a) x = TOP ∨ x ≤ e := by
  rw [← he]
  by_cases hv : Valid a x
  · exact Or.inr ((valid_iff_le_envelope a x).mp hv)
  · exact Or.inl ((Hstar.Polynomial.cast a).rejects_invalid x hv)

abbrev semiGen : Behavior :=
  app Hereditary.CodeCombinator.codeGen
    (app (app Hereditary.CodeCombinator.arr Hereditary.CodeCombinator.var)
      Hereditary.CodeCombinator.var)

theorem semi_eq_codeCast : rawSemi = app aConstructor semiGen :=
  Hereditary.codeCast_semi.symm

/-! ## Divergence of `MU C BOT BOT` -/

private inductive FlipExpr where
  | bot
  | id
  | sup (f g : FlipExpr)
  | comp (f g : FlipExpr)
  | flip (f : FlipExpr)

private def FlipExpr.denote : FlipExpr → Behavior
  | .bot => BOT
  | .id => I
  | .sup f g => f.denote ⊔ g.denote
  | .comp f g => Algebra.comp f.denote g.denote
  | .flip f => app (Algebra.denote .c) f.denote

private def FlipExpr.size : FlipExpr → Nat
  | .bot => 1
  | .id => 1
  | .sup f g => f.size + g.size + 1
  | .comp f g => f.size + g.size + 1
  | .flip f => f.size + 1

private inductive FlipArg where
  | bot
  | apply (f : FlipExpr) (x : FlipArg)

private def FlipArg.denote : FlipArg → Behavior
  | .bot => BOT
  | .apply f x => app f.denote x.denote

private def FlipArg.size : FlipArg → Nat
  | .bot => 0
  | .apply f x => f.size + x.size

private theorem flipExpr_app_eq_bot :
    ∀ n (f : FlipExpr) (x y : FlipArg),
      f.size + x.size + y.size ≤ n → app (app f.denote x.denote) y.denote = BOT
  | 0, f, _, _, h => by
    have : 0 < f.size := by cases f <;> simp [FlipExpr.size]
    omega
  | n + 1, f, x, y, h => by
    cases f with
    | bot => simp only [FlipExpr.denote, bot_apply]
    | id =>
      rw [FlipExpr.denote, Behavior.identity_apply]
      cases x with
      | bot => rw [FlipArg.denote, bot_apply]
      | apply f' x' =>
        rw [FlipArg.denote]
        exact flipExpr_app_eq_bot n f' x' y (by
          simp only [FlipExpr.size, FlipArg.size] at h; omega)
    | sup f1 f2 =>
      rw [FlipExpr.denote, sup_app, sup_app]
      have h1 := flipExpr_app_eq_bot n f1 x y (by simp only [FlipExpr.size] at h; omega)
      have h2 := flipExpr_app_eq_bot n f2 x y (by simp only [FlipExpr.size] at h; omega)
      rw [h1, h2, sup_idem]
    | comp f1 f2 =>
      rw [FlipExpr.denote, Behavior.comp_apply]
      exact flipExpr_app_eq_bot n f1 (.apply f2 x) y (by
        simp only [FlipExpr.size, FlipArg.size] at h ⊢; omega)
    | flip f1 =>
      rw [FlipExpr.denote, tran_apply]
      exact flipExpr_app_eq_bot n f1 y x (by simp only [FlipExpr.size] at h; omega)

private def flipSup : Observation.Completion :=
  ⨆ f : FlipExpr, Observation.Completion.embed f.denote

private theorem flipExpr_directed : Directed (· ≤ ·) FlipExpr.denote :=
  fun f g => ⟨.sup f g, le_sup_left, le_sup_right⟩

private theorem flipSup_app_c {b : Behavior} (hb : Observation.Completion.embed b ≤ flipSup) :
    Observation.Completion.embed (app (Algebra.denote .c) b) ≤ flipSup := by
  have : Nonempty FlipExpr := ⟨.bot⟩
  refine (Observation.Completion.embed_app_le_iSup flipExpr_directed
    (Algebra.denote .c) hb).trans ?_
  exact iSup_le fun f => le_iSup (fun g : FlipExpr => Observation.Completion.embed g.denote) (.flip f)

private theorem flipSup_comp {a b : Behavior}
    (ha : Observation.Completion.embed a ≤ flipSup)
    (hb : Observation.Completion.embed b ≤ flipSup) :
    Observation.Completion.embed (Algebra.comp a b) ≤ flipSup := by
  have : Nonempty FlipExpr := ⟨.bot⟩
  change Observation.Completion.embed (app (app (Algebra.denote .b) a) b) ≤ flipSup
  refine (Observation.Completion.embed_app_le_iSup flipExpr_directed
    (app (Algebra.denote .b) a) hb).trans ?_
  refine iSup_le fun fb => ?_
  have hcb : app (app (Algebra.denote .b) a) fb.denote =
      app (app (app (Algebra.denote .c) (Algebra.denote .b)) fb.denote) a := by
    rw [cb_app]; rfl
  rw [hcb]
  refine (Observation.Completion.embed_app_le_iSup flipExpr_directed
    (app (app (Algebra.denote .c) (Algebra.denote .b)) fb.denote) ha).trans ?_
  refine iSup_le fun fa => ?_
  have hfe : app (app (app (Algebra.denote .c) (Algebra.denote .b)) fb.denote) fa.denote =
      (FlipExpr.comp fa fb).denote := by
    rw [cb_app]; rfl
  rw [hfe]
  exact le_iSup (fun g : FlipExpr => Observation.Completion.embed g.denote) (.comp fa fb)

private theorem flipSup_closure {b : Behavior} (hb : Observation.Completion.embed b ≤ flipSup) :
    Observation.Completion.embed (closure b) ≤ flipSup := by
  have hcl : closure b = fixed (falseSelector ⊔ app (Algebra.denote .b) b) := by
    have hv := congrArg (app · b) universe_eq_fixed_join
    change closure b = _ at hv
    simpa only [Behavior.comp_apply, sup_app, k_apply, leastFixedPoint_apply] using hv
  rw [hcl]
  refine (Observation.Completion.embed_fixed_le_iff _ _).mpr fun n => ?_
  induction n with
  | zero => exact Observation.Completion.embed_bot_le _
  | succ n ih =>
    change Observation.Completion.embed
      (app (falseSelector ⊔ app (Algebra.denote .b) b) (unfold _ n)) ≤ flipSup
    rw [sup_app, falseSelector, k_apply]
    refine (Observation.Completion.embed_sup_le_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact le_iSup (fun g : FlipExpr => Observation.Completion.embed g.denote) .id
    · exact flipSup_comp hb ih

/-- Every unfolding of `MU C` stays in the finite `I, C, comp, sup` family, so `MU C BOT BOT = BOT`. -/
theorem closedFixedPoint_c_bot_bot :
    app (app (TypeConstruction.closedFixedPoint (Algebra.denote .c : Behavior)) BOT) BOT = BOT := by
  have hmu : Observation.Completion.embed
      (TypeConstruction.closedFixedPoint (Algebra.denote .c : Behavior)) ≤ flipSup := by
    refine (Observation.Completion.embed_fixed_le_iff _ _).mpr fun n => ?_
    induction n with
    | zero => exact Observation.Completion.embed_bot_le _
    | succ n ih =>
      rw [unfold, Behavior.comp_apply]
      change Observation.Completion.embed
        (closure (app (Algebra.denote .c) (unfold _ n))) ≤ flipSup
      exact flipSup_closure (flipSup_app_c ih)
  apply le_antisymm _ _root_.bot_le
  refine (traces_le_iff _ _).mp fun args ha => ?_
  have hbotCode : BOT = ofCode .bot := rfl
  rw [hbotCode, mem_traces_app, mem_traces_app] at ha
  obtain ⟨f, hf⟩ := (Observation.Completion.mem_iSup _ _).mp (hmu ha)
  rw [Observation.Completion.mem_embed, ← mem_traces_app, ← mem_traces_app, ← hbotCode] at hf
  have hzero := flipExpr_app_eq_bot f.size f .bot .bot (by simp [FlipArg.size])
  rw [FlipArg.denote] at hzero
  rwa [hzero] at hf

-- Overhauled types2 combinators (ARROW, G0, G1, G2) and zero-PAIR polynomial predicates.

/-- Step combinator prepending a 0-ary handler to a generator. -/
def genStep0 : Behavior := app generatorArrow falseSelector

/-- Step combinator prepending a 1-ary payload handler to a generator. -/
def genStep1 : Behavior := app generatorArrow (app (Algebra.denote .k) (Algebra.denote .b))

/-- Step combinator prepending a 2-ary payload handler to a generator. -/
def genStep2 : Behavior :=
  app generatorArrow (app (Algebra.denote .k) (Algebra.comp (Algebra.denote .b) (Algebra.denote .b)))

/-- Handler variance for a `k`-ary payload slot: `F`, `K B`, `K (B ∘ B)`, ... -/
def handlerGen : Nat → Behavior
  | 0 => falseSelector
  | k + 1 =>
    app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b))) (handlerGen k)

/-- Unary predicate for polynomial handler variances `handlerGen k`. -/
def IsGenHandler (h : Behavior) : Prop := ∃ k : Nat, handlerGen k = h

/-- Unary predicate for finite Church polynomial generators `Polynomial.generator a`. -/
def IsPolyGen (g : Behavior) : Prop :=
  ∃ (m : Nat) (a : Fin m → Nat), Algebra.denote (Hstar.Polynomial.generator a) = g

/-- Unary predicate for all-nullary finite Church polynomial generators `A (G0^m K)`. -/
def IsNullaryPolyGen (g : Behavior) : Prop :=
  ∃ m : Nat, Algebra.denote (Hstar.Polynomial.generator (fun _ : Fin m => 0)) = g

theorem genStep0_def : genStep0 = app generatorArrow falseSelector := rfl

theorem genStep1_def :
    genStep1 = app generatorArrow (app (Algebra.denote .k) (Algebra.denote .b)) := rfl

theorem genStep2_def :
    genStep2 = app generatorArrow
      (app (Algebra.denote .k) (Algebra.comp (Algebra.denote .b) (Algebra.denote .b))) := rfl

theorem typeArrow_eq_source :
    (Algebra.denote .typeArrow : Behavior) =
      Algebra.comp (app (app (Algebra.denote .c) (Algebra.denote .b)) (Algebra.denote .b))
        (Algebra.comp (app (Algebra.denote .c) (Algebra.denote .b))
          (app (Algebra.denote .c) (Algebra.denote .b))) := by
  apply ext; intro a; apply ext; intro b; apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow a b) f) x = _
  rw [TypeConstruction.arrow_apply]
  simp only [Behavior.comp_apply, cb_app, b_eval]

private theorem genArrow_app (a b r s f x : Behavior) :
    app (app (app (app (app (app generatorArrow a) b) r) s) f) x =
      app (app (app b r) s) (app f (app (app (app a r) s) x)) := by
  change app (app (Hereditary.inst (app (app generatorArrow a) b) r s) f) x = _
  rw [generatorArrow_apply, TypeConstruction.arrow_apply]

theorem generatorArrow_eq_typeArrow :
    generatorArrow =
      Algebra.comp (Algebra.denote .s)
        (Algebra.comp (app (Algebra.denote .b) (Algebra.denote .s))
          (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .typeArrow)))) := by
  apply ext; intro a; apply ext; intro b; apply ext; intro r
  apply ext; intro s; apply ext; intro f; apply ext; intro x
  rw [genArrow_app]
  simp only [Behavior.comp_apply, subs_apply, b_eval]
  exact (TypeConstruction.arrow_apply _ _ _ _).symm

theorem typeArrow_identity_left (b : Behavior) :
    app (app (Algebra.denote .typeArrow : Behavior) I) b = app (Algebra.denote .b) b := by
  apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow I b) f) x = _
  rw [TypeConstruction.arrow_apply, b_eval, Behavior.identity_apply]

theorem typeArrow_identity_right (a : Behavior) :
    app (app (Algebra.denote .typeArrow : Behavior) a) I =
      app (app (Algebra.denote .c) (Algebra.denote .b)) a := by
  apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow a I) f) x = _
  rw [TypeConstruction.arrow_apply, cb_app, Behavior.comp_apply, Behavior.identity_apply]

theorem typeArrow_bot_right (a : Behavior) :
    app (app (Algebra.denote .typeArrow : Behavior) a) BOT = BOT := by
  apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow a BOT) f) x = _
  rw [TypeConstruction.arrow_apply, bot_apply, bot_apply, bot_apply]

theorem typeArrow_top_right (a : Behavior) :
    app (app (Algebra.denote .typeArrow : Behavior) a) TOP = TOP := by
  apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow a TOP) f) x = _
  rw [TypeConstruction.arrow_apply, top_apply, top_apply, top_apply]

theorem typeArrow_isClosure {a b : Behavior} (ha : IsClosure a) (hb : IsClosure b) :
    IsClosure (app (app (Algebra.denote .typeArrow : Behavior) a) b) :=
  ha.arrow hb

theorem typeArrow_additive (a : Behavior) {b : Behavior} (hb : PreservesJoin b) :
    PreservesJoin (app (app (Algebra.denote .typeArrow : Behavior) a) b) := by
  intro f g
  apply ext; intro x
  change app (app (TypeConstruction.arrow a b) (f ⊔ g)) x =
    app (app (TypeConstruction.arrow a b) f ⊔ app (TypeConstruction.arrow a b) g) x
  rw [sup_app, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
    TypeConstruction.arrow_apply, sup_app, hb]

theorem typeArrow_fixes_bot (a : Behavior) {b : Behavior} (hb : app b BOT = BOT) :
    app (app (app (Algebra.denote .typeArrow : Behavior) a) b) BOT = BOT := by
  apply ext; intro x
  change app (app (TypeConstruction.arrow a b) BOT) x = app BOT x
  rw [TypeConstruction.arrow_apply, bot_apply, hb, bot_apply]

theorem closureStep_identity : PreservesClosures I := by
  intro t ht
  simpa only [Behavior.identity_apply] using ht

theorem closureStep_closure : PreservesClosures (Algebra.denote .closure : Behavior) := by
  intro t _
  exact TypeConstruction.isClosure_closure t

theorem closureStep_intersection (a : Behavior) :
    PreservesClosures (app (Algebra.denote .intersection : Behavior) a) := by
  intro t _
  rw [intersection_apply]
  exact TypeConstruction.isClosure_closure _

theorem closureStep_const {t : Behavior} (ht : IsClosure t) :
    PreservesClosures (app (Algebra.denote .k) t) := by
  intro x _
  simpa only [k_apply] using ht

theorem typeArrow_closureStep_right {a : Behavior} (ha : IsClosure a) :
    PreservesClosures (app (Algebra.denote .typeArrow : Behavior) a) :=
  fun _ hb => ha.arrow hb

theorem typeArrow_closureStep_left {b : Behavior} (hb : IsClosure b) :
    PreservesClosures (app (app (Algebra.denote .c) (Algebra.denote .typeArrow)) b) := by
  intro a ha
  rw [tran_apply]
  exact ha.arrow hb

theorem typeArrow_closureStep_diag :
    PreservesClosures (app (Algebra.denote .w) (Algebra.denote .typeArrow)) := by
  intro t ht
  rw [copy_apply]
  exact ht.arrow ht

theorem typeArrow_closureStep_subs {f g : Behavior}
    (hf : PreservesClosures f) (hg : PreservesClosures g) :
    PreservesClosures
      (app (app (Algebra.denote .s) (Algebra.comp (Algebra.denote .typeArrow) f)) g) := by
  intro t ht
  rw [subs_apply, Behavior.comp_apply]
  exact (hf t ht).arrow (hg t ht)

private theorem rawSemi_apply_of_isClosure {t : Behavior} (ht : IsClosure t) :
    app rawSemi t = I ∨ app rawSemi t = TOP := by
  have hi : I ≤ t := by
    apply Algebra.le_of_app_le; intro x
    change app I x ≤ app t x
    rw [Behavior.identity_apply]
    exact ht.extensive x
  have hge : I ≤ app rawSemi t := by
    rw [rawSemi_eq_semiCandidate]
    exact semiCandidate_identity.symm.le.trans (app_mono le_rfl hi)
  rw [rawSemi_eq_semiCandidate] at hge ⊢
  rcases semiCandidate_range t with h | h | h
  · rw [h] at hge
    have hb := app_mono hge (le_refl TOP)
    rw [Behavior.identity_apply, bot_apply] at hb
    exact (_root_.top_ne_bot (hb.antisymm _root_.bot_le)).elim
  · exact Or.inl h
  · exact Or.inr h

private theorem isClosure_top : IsClosure (TOP : Behavior) :=
  TypeConstruction.isClosure_of_extensive_idempotent
    (fun _ => by rw [top_apply]; exact _root_.le_top)
    (fun _ => by rw [top_apply, top_apply])

theorem closureStep_semi : PreservesClosures rawSemi := by
  intro t ht
  rcases rawSemi_apply_of_isClosure ht with h | h
  · rw [h]; exact TypeConstruction.isClosure_identity
  · rw [h]; exact isClosure_top

theorem closureStep_tran_semi {a : Behavior} (ha : IsClosure a) :
    PreservesClosures (app (app (Algebra.denote .c) rawSemi) a) := by
  intro t ht
  rw [tran_apply]
  rcases rawSemi_apply_of_isClosure ht with h | h
  · rw [h, Behavior.identity_apply]; exact ha
  · rw [h, top_apply]; exact isClosure_top

theorem closureStep_subs_semi {f g : Behavior}
    (hf : PreservesClosures f) (hg : PreservesClosures g) :
    PreservesClosures
      (app (app (Algebra.denote .s) (Algebra.comp rawSemi f)) g) := by
  intro t ht
  rw [subs_apply, Behavior.comp_apply]
  rcases rawSemi_apply_of_isClosure (hf t ht) with h | h
  · rw [h, Behavior.identity_apply]; exact hg t ht
  · rw [h, top_apply]; exact isClosure_top

theorem closureStep_comp {f g : Behavior} (hf : PreservesClosures f) (hg : PreservesClosures g) :
    PreservesClosures (Algebra.comp f g) := by
  intro t ht
  rw [Behavior.comp_apply]
  exact hf _ (hg t ht)

theorem closureStep_apply {f t : Behavior} (hf : PreservesClosures f) (ht : IsClosure t) :
    IsClosure (app f t) := hf t ht

theorem additive_generatorArrow_app (a : Behavior) :
    PreservesJoin (app generatorArrow a) := by
  intro b1 b2
  apply ext; intro r; apply ext; intro s; apply ext; intro f; apply ext; intro x
  simp only [sup_app, genArrow_app]

theorem additive_genStep0 : PreservesJoin genStep0 := additive_generatorArrow_app _
theorem additive_genStep1 : PreservesJoin genStep1 := additive_generatorArrow_app _
theorem additive_genStep2 : PreservesJoin genStep2 := additive_generatorArrow_app _

theorem a_generatorArrow_const_dom (c g : Behavior) :
    app aConstructor (app (app generatorArrow (app (Algebra.denote .k) (app (Algebra.denote .k) c))) g) =
      app (app (Algebra.denote .typeArrow : Behavior) c) (app aConstructor g) := by
  apply ext; intro f; apply ext; intro x
  change app (app (app aConstructor _) f) x =
    app (app (TypeConstruction.arrow c (app aConstructor g)) f) x
  rw [TypeConstruction.arrow_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [f, x] _).mpr
    intro r s hrs
    change app (app (app (app (app (app generatorArrow
      (app (Algebra.denote .k) (app (Algebra.denote .k) c))) g) r) s) f) x ≤ _
    rw [genArrow_app, k_apply, k_apply]
    exact aBind_instance_le g [app f (app c x)] hrs
  · apply (aConstructor_head_le_iff g [app f (app c x)] _).mpr
    intro r s hrs
    have h := aBind_instance_le
      (app (app generatorArrow (app (Algebra.denote .k) (app (Algebra.denote .k) c))) g) [f, x] hrs
    change app (app (app (app (app (app generatorArrow
      (app (Algebra.denote .k) (app (Algebra.denote .k) c))) g) r) s) f) x ≤ _ at h
    rw [genArrow_app, k_apply, k_apply] at h
    exact h

theorem comp_a_generatorArrow_k (h g : Behavior) :
    Algebra.comp (app aConstructor (app (app generatorArrow h) g)) (Algebra.denote .k) =
      Algebra.comp (Algebra.denote .k) (app aConstructor g) := by
  apply ext; intro x; apply ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply, k_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [app (Algebra.denote .k) x, y] _).mpr
    intro r s hrs
    change app (app (app (app (app (app generatorArrow h) g) r) s) (app (Algebra.denote .k) x)) y ≤ _
    rw [genArrow_app, k_apply]
    exact aBind_instance_le g [x] hrs
  · apply (aConstructor_head_le_iff g [x] _).mpr
    intro r s hrs
    have hb := aBind_instance_le (app (app generatorArrow h) g) [app (Algebra.denote .k) x, y] hrs
    change app (app (app (app (app (app generatorArrow h) g) r) s) (app (Algebra.denote .k) x)) y ≤ _ at hb
    rw [genArrow_app, k_apply] at hb
    exact hb

theorem contra_arity_step {h : Behavior} (hh : Fun false h) :
    Fun false (app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b))) h) := by
  have heq : app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b))) h =
      app (app generatorArrow (app (Algebra.denote .b) falseSelector)) h := by
    rw [generatorArrow_b_false]
  rw [heq]
  have hbf : Fun true (app (Algebra.denote .b) falseSelector) := by
    have hi : app (Algebra.denote .b) falseSelector =
        app (Algebra.denote .k) (app (Algebra.denote .k) I) := by
      apply ext; intro x; apply ext; intro y; apply ext; intro z
      rw [b_eval, falseSelector_apply, k_apply, k_apply, Behavior.identity_apply]
    rw [hi]
    exact cov_const TypeConstruction.isClosure_identity
  exact contra_arrow hbf hh

theorem contra_kb : Fun false (app (Algebra.denote .k) (Algebra.denote .b)) := by
  have heq : app (Algebra.denote .k) (Algebra.denote .b) =
      app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b))) falseSelector := by
    apply ext; intro x; apply ext; intro y
    rw [k_apply, b_eval, b_eval, falseSelector_apply]
  rw [heq]
  exact contra_arity_step contra_sec

theorem contra_k_comp_b_b :
    Fun false (app (Algebra.denote .k) (Algebra.comp (Algebra.denote .b) (Algebra.denote .b))) := by
  have heq : app (Algebra.denote .k) (Algebra.comp (Algebra.denote .b) (Algebra.denote .b)) =
      app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b)))
        (app (Algebra.denote .k) (Algebra.denote .b)) := by
    apply ext; intro x; apply ext; intro y
    rw [k_apply, b_eval, b_eval, k_apply, Behavior.comp_apply]
  rw [heq]
  exact contra_arity_step contra_kb

theorem cov_genStep0 {g : Behavior} (hg : Fun true g) : Fun true (app genStep0 g) :=
  cov_arrow contra_sec hg

theorem cov_genStep1 {g : Behavior} (hg : Fun true g) : Fun true (app genStep1 g) :=
  cov_arrow contra_kb hg

theorem cov_genStep2 {g : Behavior} (hg : Fun true g) : Fun true (app genStep2 g) :=
  cov_arrow contra_k_comp_b_b hg

theorem castGen_genStep0 {g : Behavior} (hg : CastGen g) : CastGen (app genStep0 g) :=
  cast_arrow contra_sec hg

theorem castGen_genStep1 {g : Behavior} (hg : CastGen g) : CastGen (app genStep1 g) :=
  cast_arrow contra_kb hg

theorem castGen_genStep2 {g : Behavior} (hg : CastGen g) : CastGen (app genStep2 g) :=
  cast_arrow contra_k_comp_b_b hg

theorem handlerGen_apply (k : Nat) (r s : Behavior) :
    app (app (handlerGen k) r) s = Hstar.Polynomial.post k s := by
  induction k with
  | zero =>
    rw [handlerGen, falseSelector_apply]
    rfl
  | succ k ih =>
    rw [handlerGen, b_eval, b_eval, ih]
    rfl

theorem isGenHandler_zero : IsGenHandler falseSelector := ⟨0, rfl⟩

theorem isGenHandler_step {h : Behavior} (hh : IsGenHandler h) :
    IsGenHandler (app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .b))) h) := by
  obtain ⟨k, rfl⟩ := hh
  exact ⟨k + 1, rfl⟩

theorem isGenHandler_contra {h : Behavior} (hh : IsGenHandler h) : Fun false h := by
  obtain ⟨k, rfl⟩ := hh
  induction k with
  | zero => exact contra_sec
  | succ k ih => exact contra_arity_step ih

private theorem generator_elim0 :
    (Algebra.denote (Hstar.Polynomial.generator (Fin.elim0 : Fin 0 → Nat)) : Behavior) =
      (Algebra.denote .k : Behavior) := by
  apply ext; intro r; apply ext; intro s; apply ext; intro f
  have h := Hstar.Polynomial.generator_apply (Fin.elim0 : Fin 0 → Nat) r s f Fin.elim0
  simpa only [Hstar.Polynomial.transport, List.ofFn_zero, List.reverse_nil, applyList, k_apply] using h

private theorem reverse_ofFn_succ' {α : Type*} {m : Nat} (f : Fin (m + 1) → α) :
    (List.ofFn f).reverse = f (Fin.last m) :: (List.ofFn (fun i : Fin m => f i.castSucc)).reverse := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

private theorem generator_snoc {m : Nat} (a : Fin m → Nat) (k : Nat) :
    app (app generatorArrow (handlerGen k)) (Algebra.denote (Hstar.Polynomial.generator a)) =
      Algebra.denote (Hstar.Polynomial.generator (Fin.snoc a k)) := by
  apply ext; intro r; apply ext; intro s; apply ext; intro f
  have hpoint (env : Fin (m + 1) → Behavior) :
      applyList (app (app (app (app (app generatorArrow (handlerGen k))
        (Algebra.denote (Hstar.Polynomial.generator a))) r) s) f) (List.ofFn env).reverse =
      applyList (app (Hstar.Polynomial.transport (Fin.snoc a k) r s) f) (List.ofFn env).reverse := by
    rw [Hstar.Polynomial.generator_apply (Fin.snoc a k) r s f env, reverse_ofFn_succ', applyList,
      genArrow_app, handlerGen_apply]
    have h2 := Hstar.Polynomial.generator_apply a r s
      (app f (app (Hstar.Polynomial.post k s) (env (Fin.last m)))) (fun i => env i.castSucc)
    have hrev2 : (List.ofFn (Hstar.Polynomial.handlers (Fin.snoc a k) s env)).reverse =
        app (Hstar.Polynomial.post k s) (env (Fin.last m)) ::
          (List.ofFn (Hstar.Polynomial.handlers a s (fun i => env i.castSucc))).reverse := by
      rw [reverse_ofFn_succ']
      simp only [Hstar.Polynomial.handlers, Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    change applyList (app (Hstar.Polynomial.transport a r s) _) _ = _
    rw [h2, hrev2, applyList]
  apply le_antisymm
  · apply le_of_applyList_fin (m + 1)
    intro env
    exact (hpoint env).le
  · apply le_of_applyList_fin (m + 1)
    intro env
    exact (hpoint env).symm.le

theorem isPolyGen_zero : IsPolyGen (Algebra.denote .k) := ⟨0, Fin.elim0, generator_elim0⟩

theorem isPolyGen_genArrow {h g : Behavior} (hh : IsGenHandler h) (hg : IsPolyGen g) :
    IsPolyGen (app (app generatorArrow h) g) := by
  obtain ⟨k, rfl⟩ := hh
  obtain ⟨m, a, rfl⟩ := hg
  exact ⟨m + 1, Fin.snoc a k, (generator_snoc a k).symm⟩

private theorem handlerGen_zero : handlerGen 0 = falseSelector := rfl

private theorem handlerGen_one :
    handlerGen 1 = app (Algebra.denote .k) (Algebra.denote .b) := by
  apply ext; intro x; apply ext; intro y
  rw [handlerGen, handlerGen, b_eval, b_eval, falseSelector_apply, k_apply]

private theorem handlerGen_two :
    handlerGen 2 = app (Algebra.denote .k) (Algebra.comp (Algebra.denote .b) (Algebra.denote .b)) := by
  apply ext; intro x; apply ext; intro y
  rw [handlerGen, handlerGen_one, b_eval, b_eval, k_apply, k_apply, Behavior.comp_apply]

theorem isPolyGen_genStep0 {g : Behavior} (hg : IsPolyGen g) : IsPolyGen (app genStep0 g) :=
  isPolyGen_genArrow isGenHandler_zero hg

theorem isPolyGen_genStep1 {g : Behavior} (hg : IsPolyGen g) : IsPolyGen (app genStep1 g) := by
  rw [genStep1, ← handlerGen_one]
  exact isPolyGen_genArrow ⟨1, rfl⟩ hg

theorem isPolyGen_genStep2 {g : Behavior} (hg : IsPolyGen g) : IsPolyGen (app genStep2 g) := by
  rw [genStep2, ← handlerGen_two]
  exact isPolyGen_genArrow ⟨2, rfl⟩ hg

theorem isNullaryPolyGen_zero : IsNullaryPolyGen (Algebra.denote .k) := by
  refine ⟨0, ?_⟩
  have h : (fun _ : Fin 0 => 0) = Fin.elim0 := funext fun i => i.elim0
  rw [h]
  exact generator_elim0

theorem isNullaryPolyGen_genStep0 {g : Behavior} (hg : IsNullaryPolyGen g) :
    IsNullaryPolyGen (app genStep0 g) := by
  obtain ⟨m, rfl⟩ := hg
  refine ⟨m + 1, ?_⟩
  have h : (fun _ : Fin (m + 1) => 0) = Fin.snoc (fun _ : Fin m => 0) 0 := by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [h, genStep0, ← handlerGen_zero, ← generator_snoc]

theorem isNullaryPolyGen_isPolyGen {g : Behavior} (hg : IsNullaryPolyGen g) : IsPolyGen g := by
  obtain ⟨m, rfl⟩ := hg
  exact ⟨m, fun _ => 0, rfl⟩

theorem isPolyGen_castGen {g : Behavior} (hg : IsPolyGen g) : CastGen g := by
  obtain ⟨m, a, rfl⟩ := hg
  induction m with
  | zero =>
    have ha : a = Fin.elim0 := funext fun i => i.elim0
    subst ha
    rw [generator_elim0]
    exact cast_ret
  | succ m ih =>
    have ha : a = Fin.snoc (fun i : Fin m => a i.castSucc) (a (Fin.last m)) := by
      ext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp
    rw [ha, ← generator_snoc]
    exact cast_arrow (isGenHandler_contra ⟨_, rfl⟩) (ih _)

private theorem isPolyGen_comp_step {g : Behavior} (hg : IsPolyGen g) (k1 k2 : Nat) :
    Algebra.comp (app aConstructor (app (app generatorArrow (handlerGen k1)) g))
      (app aConstructor (app (app generatorArrow (handlerGen k2)) g)) =
    app (app (Algebra.denote .intersection)
      (app aConstructor (app (app generatorArrow (handlerGen k1)) g)))
      (app aConstructor (app (app generatorArrow (handlerGen k2)) g)) := by
  obtain ⟨m, a, rfl⟩ := hg
  rw [generator_snoc, generator_snoc, intersection_apply]
  exact Hstar.Polynomial.raw_comp_eq_intersection (Fin.snoc a k1) (Fin.snoc a k2)

theorem isPolyGen_comp_g0_g1 {g : Behavior} (hg : IsPolyGen g) :
    Algebra.comp (app aConstructor (app genStep0 g)) (app aConstructor (app genStep1 g)) =
      app (app (Algebra.denote .intersection) (app aConstructor (app genStep0 g)))
        (app aConstructor (app genStep1 g)) := by
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one]
  exact isPolyGen_comp_step hg 0 1

theorem isPolyGen_comp_g0_g2 {g : Behavior} (hg : IsPolyGen g) :
    Algebra.comp (app aConstructor (app genStep0 g)) (app aConstructor (app genStep2 g)) =
      app (app (Algebra.denote .intersection) (app aConstructor (app genStep0 g)))
        (app aConstructor (app genStep2 g)) := by
  rw [genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two]
  exact isPolyGen_comp_step hg 0 2

theorem isPolyGen_comp_g1_g2 {g : Behavior} (hg : IsPolyGen g) :
    Algebra.comp (app aConstructor (app genStep1 g)) (app aConstructor (app genStep2 g)) =
      app (app (Algebra.denote .intersection) (app aConstructor (app genStep1 g)))
        (app aConstructor (app genStep2 g)) := by
  rw [genStep1, genStep2, ← handlerGen_one, ← handlerGen_two]
  exact isPolyGen_comp_step hg 1 2

-- Bridges from G0/G1/G2 casts to Polynomial.raw.

private abbrev sig1 (k : Nat) : Fin 1 → Nat := Fin.snoc Fin.elim0 k
private abbrev sig2 (k0 k1 : Nat) : Fin 2 → Nat := Fin.snoc (sig1 k1) k0

private theorem a_gen_sig1 (k : Nat) :
    app aConstructor (app (app generatorArrow (handlerGen k)) (Algebra.denote .k)) =
      Hstar.Polynomial.raw (sig1 k) := by
  change _ = app aConstructor (Algebra.denote (Hstar.Polynomial.generator (sig1 k)))
  rw [← generator_elim0, generator_snoc]

private theorem a_gen_sig2 (k0 k1 : Nat) :
    app aConstructor
      (app (app generatorArrow (handlerGen k0))
        (app (app generatorArrow (handlerGen k1)) (Algebra.denote .k))) =
      Hstar.Polynomial.raw (sig2 k0 k1) := by
  change _ = app aConstructor (Algebra.denote (Hstar.Polynomial.generator (sig2 k0 k1)))
  rw [← generator_elim0, generator_snoc, generator_snoc]

theorem rawSemi_eq_a_genStep0_k :
    rawSemi = app aConstructor (app genStep0 (Algebra.denote .k)) := by
  rw [semi_eq_codeCast]
  congr 1
  have h1 := congrArg (app · Hereditary.CodeCombinator.var) codeGen_comp_arr_var
  simp only [Behavior.comp_apply, Hereditary.CodeCombinator.var] at h1
  have h2 : app Hereditary.CodeCombinator.codeGen I = (Algebra.denote .k : Behavior) := by
    apply ext; intro r; apply ext; intro s
    rw [Hereditary.CodeCombinator.codeGen_apply, Behavior.identity_apply,
      Hereditary.CodeCombinator.pair_fst, k_apply]
  rw [h2] at h1
  exact h1

-- Constructor inhabitation laws (1-2 vars, zero PAIRs).

theorem fixes_g1_k_box (x : Behavior) :
    app (app aConstructor (app genStep1 (Algebra.denote .k))) (box x) = box x := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [box x] _).mpr
    intro r s hrs
    apply le_of_app_le; intro f
    change app (app (app (app (app genStep1 (Algebra.denote .k)) r) s) (box x)) f ≤ _
    rw [genStep1, genArrow_app, k_apply, k_apply, box_apply, box_apply, b_eval]
    exact (Behavior.comp_apply r s (app f x) ▸ app_mono hrs (le_refl (app f x))).trans_eq
      (Behavior.identity_apply _)
  · exact (castGen_closure (castGen_genStep1 cast_ret)).extensive _

theorem fixes_g2_k_pair (x y : Behavior) :
    app (app aConstructor (app genStep2 (Algebra.denote .k)))
      (app (app (Algebra.denote .pair) x) y) =
    app (app (Algebra.denote .pair) x) y := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [app (app (Algebra.denote .pair) x) y] _).mpr
    intro r s hrs
    apply le_of_app_le; intro f
    change app (app (app (app (app genStep2 (Algebra.denote .k)) r) s)
      (app (app (Algebra.denote .pair) x) y)) f ≤ _
    rw [genStep2, genArrow_app, k_apply, k_apply, pair_app, pair_app,
      Behavior.comp_apply, b_eval, b_eval]
    exact (Behavior.comp_apply r s (app (app f x) y) ▸
      app_mono hrs (le_refl (app (app f x) y))).trans_eq (Behavior.identity_apply _)
  · exact (castGen_closure (castGen_genStep2 cast_ret)).extensive _

theorem fixes_g0_genArrow_k {h : Behavior} (hh : Fun false h) :
    app (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k))))
      (Algebra.denote .k) = (Algebra.denote .k : Behavior) := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [Algebra.denote .k] _).mpr
    intro r s hrs
    apply le_of_app_le; intro x; apply le_of_app_le; intro y
    change app (app (app (app (app (app genStep0 _) r) s) (Algebra.denote .k)) x) y ≤ _
    rw [genStep0, genArrow_app, falseSelector_apply, genArrow_app, k_apply, k_apply, k_apply]
    exact (Behavior.comp_apply r s x ▸ app_mono hrs (le_refl x)).trans_eq (Behavior.identity_apply x)
  · exact (castGen_closure (castGen_genStep0 (cast_arrow hh cast_ret))).extensive _

theorem fixes_genArrow_g0_f {h : Behavior} (hh : Fun false h) :
    app (app aConstructor (app (app generatorArrow h) (app genStep0 (Algebra.denote .k))))
      falseSelector = falseSelector := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [falseSelector] _).mpr
    intro r s hrs
    apply le_of_app_le; intro x; apply le_of_app_le; intro y
    change app (app (app (app (app (app (app generatorArrow h) _) r) s) falseSelector) x) y ≤ _
    rw [genArrow_app, genStep0, genArrow_app, falseSelector_apply, falseSelector_apply,
      falseSelector_apply, k_apply]
    exact (Behavior.comp_apply r s y ▸ app_mono hrs (le_refl y)).trans_eq (Behavior.identity_apply y)
  · exact (castGen_closure (cast_arrow hh (castGen_genStep0 cast_ret))).extensive _

theorem fixes_g1_genArrow_inl {h : Behavior} (hh : Fun false h) (x : Behavior) :
    app (app aConstructor (app genStep1 (app (app generatorArrow h) (Algebra.denote .k)))) (inl x) =
      inl x := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [inl x] _).mpr
    intro r s hrs
    apply le_of_app_le; intro f; apply le_of_app_le; intro g
    change app (app (app (app (app (app genStep1 _) r) s) (inl x)) f) g ≤ _
    rw [genStep1, genArrow_app, k_apply, genArrow_app, k_apply, inl_apply, inl_apply, b_eval]
    exact (Behavior.comp_apply r s (app f x) ▸ app_mono hrs (le_refl (app f x))).trans_eq
      (Behavior.identity_apply _)
  · exact (castGen_closure (castGen_genStep1 (cast_arrow hh cast_ret))).extensive _

theorem fixes_genArrow_g1_inr {h : Behavior} (hh : Fun false h) (x : Behavior) :
    app (app aConstructor (app (app generatorArrow h) (app genStep1 (Algebra.denote .k))))
      (inr x) = inr x := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [inr x] _).mpr
    intro r s hrs
    apply le_of_app_le; intro f; apply le_of_app_le; intro g
    change app (app (app (app (app (app (app generatorArrow h) _) r) s) (inr x)) f) g ≤ _
    rw [genArrow_app, genStep1, genArrow_app, k_apply, k_apply, inr_apply, inr_apply, b_eval]
    exact (Behavior.comp_apply r s (app g x) ▸ app_mono hrs (le_refl (app g x))).trans_eq
      (Behavior.identity_apply _)
  · exact (castGen_closure (cast_arrow hh (castGen_genStep1 cast_ret))).extensive _

-- Disjoint polynomial compositions (= DIV) over IsGenHandler (1 var, zero PAIRs).

private theorem comp_sig1_sig2_eq_div (k k0 k1 : Nat) (hne : k0 ≠ k + 1) :
    Algebra.comp (Hstar.Polynomial.raw (sig1 k)) (Hstar.Polynomial.raw (sig2 k0 k1)) = div := by
  apply (Hstar.Polynomial.cast (sig2 k0 k1)).comp_eq_div_of_rejects_constructors
    (Hstar.Polynomial.raw (sig1 k))
    (Hstar.Polynomial.cast (sig1 k)).bot
    (Hstar.Polynomial.cast (sig1 k)).top
  intro v i xs hlen heval
  have hreject : ¬ Hstar.Polynomial.Valid (sig1 k) v := by
    intro hv
    have heq := Hstar.Polynomial.valid_two_handlers_at_one_handler (sig1 k) v i xs heval hv
    match i with
    | ⟨0, _⟩ =>
      have h0 : app v (constant (sig1 k 0) ⊥) ≤ ⊥ := by
        simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
          List.reverse_nil, List.nil_append, applyList] using hv ⊥
      have hbot := app_mono h0 (le_refl (TOP : Behavior))
      have hv0 : app (app v (constant (sig1 k 0) ⊥)) TOP = applyList TOP xs := by
        have h := heval (Fin.cases TOP (Fin.cases (constant (sig1 k 0) ⊥) Fin.elim0))
        have hz : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hz] at h
        simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, applyList, Fin.cases_zero, Fin.cases_succ] using h
      rw [hv0, applyList_top, bot_apply] at hbot
      exact _root_.top_ne_bot (hbot.antisymm _root_.bot_le)
    | ⟨1, _⟩ =>
      have hlen' : xs.length = k0 := hlen
      have heq' : xs.length = k + 1 := heq
      omega
  exact (Hstar.Polynomial.cast (sig1 k)).rejects_invalid v hreject

private theorem comp_sig2_sig1_eq_div (k k0 k1 : Nat) (hne : k0 ≠ k + 1) :
    Algebra.comp (Hstar.Polynomial.raw (sig2 k0 k1)) (Hstar.Polynomial.raw (sig1 k)) = div := by
  apply (Hstar.Polynomial.cast (sig1 k)).comp_eq_div_of_rejects_constructors
    (Hstar.Polynomial.raw (sig2 k0 k1))
    (Hstar.Polynomial.cast (sig2 k0 k1)).bot
    (Hstar.Polynomial.cast (sig2 k0 k1)).top
  intro v i xs hlen heval
  have hreject : ¬ Hstar.Polynomial.Valid (sig2 k0 k1) v := by
    intro hv
    have heq := Hstar.Polynomial.valid_one_handler_at_two_handlers (sig2 k0 k1) v xs
      (fun h => by
        simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
          List.reverse_nil, List.nil_append, applyList, Fin.cases_zero] using
          heval (fun _ => h)) hv
    match i with
    | ⟨0, _⟩ =>
      have hlen' : xs.length = k := hlen
      have heq' : k0 = xs.length + 1 := heq
      omega
  exact (Hstar.Polynomial.cast (sig2 k0 k1)).rejects_invalid v hreject

private theorem comp_sig1_sig1_eq_div (k1 k2 : Nat) (hne : k1 ≠ k2) :
    Algebra.comp (Hstar.Polynomial.raw (sig1 k1)) (Hstar.Polynomial.raw (sig1 k2)) = div := by
  apply (Hstar.Polynomial.cast (sig1 k2)).comp_eq_div_of_rejects_constructors
    (Hstar.Polynomial.raw (sig1 k1))
    (Hstar.Polynomial.cast (sig1 k1)).bot
    (Hstar.Polynomial.cast (sig1 k1)).top
  intro v i xs hlen heval
  have hreject : ¬ Hstar.Polynomial.Valid (sig1 k1) v := by
    intro hv
    have hiff := (Hstar.Polynomial.valid_constructor_iff (sig1 k1) v i xs heval).mp hv
    match i with
    | ⟨0, _⟩ =>
      have h1 : xs.length = k1 := hiff
      have h2 : xs.length = k2 := hlen
      omega
  exact (Hstar.Polynomial.cast (sig1 k1)).rejects_invalid v hreject

private theorem comp_sig2_sig2_eq_div (a0 a1 b0 b1 : Nat) (h0 : a0 ≠ b0) (h1 : a1 ≠ b1) :
    Algebra.comp (Hstar.Polynomial.raw (sig2 a0 a1)) (Hstar.Polynomial.raw (sig2 b0 b1)) = div := by
  apply (Hstar.Polynomial.cast (sig2 b0 b1)).comp_eq_div_of_rejects_constructors
    (Hstar.Polynomial.raw (sig2 a0 a1))
    (Hstar.Polynomial.cast (sig2 a0 a1)).bot
    (Hstar.Polynomial.cast (sig2 a0 a1)).top
  intro v i xs hlen heval
  have hreject : ¬ Hstar.Polynomial.Valid (sig2 a0 a1) v := by
    intro hv
    have hiff := (Hstar.Polynomial.valid_constructor_iff (sig2 a0 a1) v i xs heval).mp hv
    match i with
    | ⟨0, _⟩ =>
      have ha : xs.length = a1 := hiff
      have hb : xs.length = b1 := hlen
      omega
    | ⟨1, _⟩ =>
      have ha : xs.length = a0 := hiff
      have hb : xs.length = b0 := hlen
      omega
  exact (Hstar.Polynomial.cast (sig2 a0 a1)).rejects_invalid v hreject

theorem comp_semi_g0_genArrow_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp rawSemi
      (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k)))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [rawSemi_eq_a_genStep0_k, genStep0, ← handlerGen_zero, a_gen_sig1, a_gen_sig2]
  exact comp_sig1_sig2_eq_div 0 0 k (by omega)

theorem comp_g0_genArrow_semi_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp
      (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k)))) rawSemi = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [rawSemi_eq_a_genStep0_k, genStep0, ← handlerGen_zero, a_gen_sig1, a_gen_sig2]
  exact comp_sig2_sig1_eq_div 0 0 k (by omega)

theorem comp_g1_k_g0_genArrow_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep1 (Algebra.denote .k)))
      (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k)))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one, a_gen_sig1, a_gen_sig2]
  exact comp_sig1_sig2_eq_div 1 0 k (by omega)

theorem comp_g0_genArrow_g1_k_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k))))
      (app aConstructor (app genStep1 (Algebra.denote .k))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one, a_gen_sig1, a_gen_sig2]
  exact comp_sig2_sig1_eq_div 1 0 k (by omega)

theorem comp_g1_k_g1_genArrow_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep1 (Algebra.denote .k)))
      (app aConstructor (app genStep1 (app (app generatorArrow h) (Algebra.denote .k)))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep1, ← handlerGen_one, a_gen_sig1, a_gen_sig2]
  exact comp_sig1_sig2_eq_div 1 1 k (by omega)

theorem comp_g1_genArrow_g1_k_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep1 (app (app generatorArrow h) (Algebra.denote .k))))
      (app aConstructor (app genStep1 (Algebra.denote .k))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep1, ← handlerGen_one, a_gen_sig1, a_gen_sig2]
  exact comp_sig2_sig1_eq_div 1 1 k (by omega)

theorem comp_g2_k_g0_genArrow_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep2 (Algebra.denote .k)))
      (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k)))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two, a_gen_sig1, a_gen_sig2]
  exact comp_sig1_sig2_eq_div 2 0 k (by omega)

theorem comp_g0_genArrow_g2_k_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep0 (app (app generatorArrow h) (Algebra.denote .k))))
      (app aConstructor (app genStep2 (Algebra.denote .k))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two, a_gen_sig1, a_gen_sig2]
  exact comp_sig2_sig1_eq_div 2 0 k (by omega)

theorem comp_g2_k_g1_genArrow_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep2 (Algebra.denote .k)))
      (app aConstructor (app genStep1 (app (app generatorArrow h) (Algebra.denote .k)))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep1, genStep2, ← handlerGen_one, ← handlerGen_two, a_gen_sig1, a_gen_sig2]
  exact comp_sig1_sig2_eq_div 2 1 k (by omega)

theorem comp_g1_genArrow_g2_k_eq_div {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app aConstructor (app genStep1 (app (app generatorArrow h) (Algebra.denote .k))))
      (app aConstructor (app genStep2 (Algebra.denote .k))) = div := by
  obtain ⟨k, rfl⟩ := hh
  rw [genStep1, genStep2, ← handlerGen_one, ← handlerGen_two, a_gen_sig1, a_gen_sig2]
  exact comp_sig2_sig1_eq_div 2 1 k (by omega)

theorem comp_semi_g1_k_eq_div :
    Algebra.comp rawSemi (app aConstructor (app genStep1 (Algebra.denote .k))) = div := by
  rw [rawSemi_eq_a_genStep0_k, genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one,
    a_gen_sig1, a_gen_sig1]
  exact comp_sig1_sig1_eq_div 0 1 (by omega)

theorem comp_semi_g2_k_eq_div :
    Algebra.comp rawSemi (app aConstructor (app genStep2 (Algebra.denote .k))) = div := by
  rw [rawSemi_eq_a_genStep0_k, genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two,
    a_gen_sig1, a_gen_sig1]
  exact comp_sig1_sig1_eq_div 0 2 (by omega)

theorem comp_g1_k_g2_k_eq_div :
    Algebra.comp (app aConstructor (app genStep1 (Algebra.denote .k)))
      (app aConstructor (app genStep2 (Algebra.denote .k))) = div := by
  rw [genStep1, genStep2, ← handlerGen_one, ← handlerGen_two, a_gen_sig1, a_gen_sig1]
  exact comp_sig1_sig1_eq_div 1 2 (by omega)

theorem comp_g0_g0_g1_g1_eq_div :
    Algebra.comp (app aConstructor (app genStep0 (app genStep0 (Algebra.denote .k))))
      (app aConstructor (app genStep1 (app genStep1 (Algebra.denote .k)))) = div := by
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one, a_gen_sig2, a_gen_sig2]
  exact comp_sig2_sig2_eq_div 0 0 1 1 (by omega) (by omega)

-- Zero-PAIR erasure and envelope rejection for core polynomial casts (1 var).

private def constComp : Nat → Behavior
  | 0 => I
  | k + 1 => Algebra.comp (Algebra.denote .k) (constComp k)

private theorem erase_sig1_eq (k : Nat) (x : Behavior) :
    Hstar.Polynomial.erase (sig1 k) x = Algebra.comp x (constComp k) := by
  apply ext; intro z
  rw [Hstar.Polynomial.erase_apply, Behavior.comp_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, applyList]
  congr 1
  change Hstar.Polynomial.constant k z = app (constComp k) z
  induction k with
  | zero => rw [constComp, Hstar.Polynomial.constant, Function.iterate_zero_apply, Behavior.identity_apply]
  | succ k ih =>
    rw [constComp, Hstar.Polynomial.constant, Function.iterate_succ_apply', Behavior.comp_apply]
    change app (Algebra.denote .k) (Hstar.Polynomial.constant k z) = _
    rw [ih]

theorem erase_g1_k (x : Behavior) :
    Algebra.comp (app (app aConstructor (app genStep1 (Algebra.denote .k))) x) (Algebra.denote .k) =
      app rawSemi (Algebra.comp x (Algebra.denote .k)) := by
  rw [genStep1, ← handlerGen_one, a_gen_sig1]
  have he := (Hstar.Polynomial.cast (sig1 1)).erase_raw x
  have hfn (y : Behavior) : Hstar.Polynomial.erase (sig1 1) y = Algebra.comp y (Algebra.denote .k) := by
    rw [erase_sig1_eq 1 y, constComp, constComp, Algebra.comp_identity]
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g1_k (x : Behavior) :
    app (app aConstructor (app genStep1 (Algebra.denote .k))) x = TOP ∨ x ≤ box TOP := by
  rw [genStep1, ← handlerGen_one, a_gen_sig1]
  exact raw_envelope_or_top (sig1 1) (e := box TOP) (by
    apply ext; intro f
    simp only [envelope, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, box_apply]
    change app (constructorValue (0 : Fin 1) [TOP]) f = app f TOP
    have hc := constructorValue_apply (0 : Fin 1) [TOP] (fun _ => f)
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, applyList] using hc) x

theorem erase_g2_k (x : Behavior) :
    Algebra.comp (app (app aConstructor (app genStep2 (Algebra.denote .k))) x)
        (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) =
      app rawSemi (Algebra.comp x (Algebra.comp (Algebra.denote .k) (Algebra.denote .k))) := by
  rw [genStep2, ← handlerGen_two, a_gen_sig1]
  have he := (Hstar.Polynomial.cast (sig1 2)).erase_raw x
  have hfn (y : Behavior) :
      Hstar.Polynomial.erase (sig1 2) y =
        Algebra.comp y (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) := by
    rw [erase_sig1_eq 2 y, constComp, constComp, constComp, Algebra.comp_identity]
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g2_k (x : Behavior) :
    app (app aConstructor (app genStep2 (Algebra.denote .k))) x = TOP ∨
      x ≤ app (app (Algebra.denote .pair) TOP) TOP := by
  rw [genStep2, ← handlerGen_two, a_gen_sig1]
  exact raw_envelope_or_top (sig1 2) (e := app (app (Algebra.denote .pair) TOP) TOP) (by
    apply ext; intro f
    simp only [envelope, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, pair_app]
    change app (constructorValue (0 : Fin 1) [TOP, TOP]) f = app (app f TOP) TOP
    have hc := constructorValue_apply (0 : Fin 1) [TOP, TOP] (fun _ => f)
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, applyList] using hc) x

private theorem envelope_sig2_eq (k0 k1 : Nat) (e0 e1 : Behavior)
    (he0 : ∀ h0, app e0 h0 = applyList h0 (List.replicate k0 TOP))
    (he1 : ∀ h1, app e1 h1 = applyList h1 (List.replicate k1 TOP)) :
    envelope (sig2 k0 k1) = Algebra.comp (Algebra.denote .k) e0 ⊔ app (Algebra.denote .k) e1 := by
  apply ext; intro h0; apply ext; intro h1
  rw [sup_app, sup_app, Behavior.comp_apply, k_apply, k_apply, he0, he1]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [envelope, huniv, Finset.sup_insert, Finset.sup_singleton, sup_app, sup_app]
  have hc0 := constructorValue_apply (0 : Fin 2) (List.replicate k1 TOP)
    (Fin.cases h1 (Fin.cases h0 Fin.elim0))
  have hc1 := constructorValue_apply (1 : Fin 2) (List.replicate k0 TOP)
    (Fin.cases h1 (Fin.cases h0 Fin.elim0))
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, applyList, Fin.cases_zero, Fin.cases_succ] at hc0 hc1
  change app (app (constructorValue (0 : Fin 2) (List.replicate k1 TOP)) h0) h1 ⊔
    app (app (constructorValue (1 : Fin 2) (List.replicate k0 TOP)) h0) h1 = _
  rw [hc0, hc1, sup_comm]
  rfl

theorem erase_g0_g0_k (x : Behavior) :
    app (Algebra.denote .w)
        (app (app aConstructor (app genStep0 (app genStep0 (Algebra.denote .k)))) x) =
      app rawSemi (app (Algebra.denote .w) x) := by
  rw [genStep0, ← handlerGen_zero, a_gen_sig2]
  have he := (Hstar.Polynomial.cast (sig2 0 0)).erase_raw x
  have hfn (y : Behavior) : Hstar.Polynomial.erase (sig2 0 0) y = app (Algebra.denote .w) y := by
    apply ext; intro z
    rw [Hstar.Polynomial.erase_apply, copy_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyList]
    rfl
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g0_g0_k (x : Behavior) :
    app (app aConstructor (app genStep0 (app genStep0 (Algebra.denote .k)))) x = TOP ∨
      x ≤ (Algebra.denote .j : Behavior) := by
  rw [genStep0, ← handlerGen_zero, a_gen_sig2]
  exact raw_envelope_or_top (sig2 0 0) (e := Algebra.denote .j) (by
    rw [envelope_sig2_eq 0 0 I I
      (fun h => by rw [Behavior.identity_apply]; rfl)
      (fun h => by rw [Behavior.identity_apply]; rfl)]
    apply ext; intro h0; apply ext; intro h1
    rw [sup_app, sup_app, Behavior.comp_apply, k_apply, k_apply,
      Behavior.identity_apply, Behavior.identity_apply, j_apply]) x

theorem erase_g0_g1_k (x : Behavior) :
    app (app (Algebra.denote .s)
        (app (app aConstructor (app genStep0 (app genStep1 (Algebra.denote .k)))) x))
        (Algebra.denote .k) =
      app rawSemi (app (app (Algebra.denote .s) x) (Algebra.denote .k)) := by
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one, a_gen_sig2]
  have he := (Hstar.Polynomial.cast (sig2 0 1)).erase_raw x
  have hfn (y : Behavior) :
      Hstar.Polynomial.erase (sig2 0 1) y = app (app (Algebra.denote .s) y) (Algebra.denote .k) := by
    apply ext; intro z
    rw [Hstar.Polynomial.erase_apply, subs_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyList]
    rfl
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g0_g1_k (x : Behavior) :
    app (app aConstructor (app genStep0 (app genStep1 (Algebra.denote .k)))) x = TOP ∨
      x ≤ (Algebra.denote .k : Behavior) ⊔ inr TOP := by
  rw [genStep0, genStep1, ← handlerGen_zero, ← handlerGen_one, a_gen_sig2]
  exact raw_envelope_or_top (sig2 0 1) (e := (Algebra.denote .k : Behavior) ⊔ inr TOP) (by
    rw [envelope_sig2_eq 0 1 I (box TOP)
      (fun h => by rw [Behavior.identity_apply]; rfl)
      (fun h => by rw [box_apply]; rfl)]
    apply ext; intro h0; apply ext; intro h1
    rw [sup_app, sup_app, sup_app, sup_app, Behavior.comp_apply, k_apply, k_apply, k_apply,
      Behavior.identity_apply, box_apply, inr_apply]) x

theorem erase_g1_g1_k (x : Behavior) :
    Algebra.comp (app (Algebra.denote .w)
        (app (app aConstructor (app genStep1 (app genStep1 (Algebra.denote .k)))) x))
        (Algebra.denote .k) =
      app rawSemi (Algebra.comp (app (Algebra.denote .w) x) (Algebra.denote .k)) := by
  rw [genStep1, ← handlerGen_one, a_gen_sig2]
  have he := (Hstar.Polynomial.cast (sig2 1 1)).erase_raw x
  have hfn (y : Behavior) :
      Hstar.Polynomial.erase (sig2 1 1) y =
        Algebra.comp (app (Algebra.denote .w) y) (Algebra.denote .k) := by
    apply ext; intro z
    rw [Hstar.Polynomial.erase_apply, Behavior.comp_apply, copy_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyList]
    rfl
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g1_g1_k (x : Behavior) :
    app (app aConstructor (app genStep1 (app genStep1 (Algebra.denote .k)))) x = TOP ∨
      x ≤ inl TOP ⊔ inr TOP := by
  rw [genStep1, ← handlerGen_one, a_gen_sig2]
  exact raw_envelope_or_top (sig2 1 1) (e := inl TOP ⊔ inr TOP) (by
    rw [envelope_sig2_eq 1 1 (box TOP) (box TOP)
      (fun h => by rw [box_apply]; rfl)
      (fun h => by rw [box_apply]; rfl)]
    apply ext; intro h0; apply ext; intro h1
    rw [sup_app, sup_app, sup_app, sup_app, Behavior.comp_apply, k_apply, k_apply,
      box_apply, box_apply, inl_apply, inr_apply]) x

theorem erase_g0_g2_k (x : Behavior) :
    app (app (Algebra.denote .s)
        (app (app aConstructor (app genStep0 (app genStep2 (Algebra.denote .k)))) x))
        (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) =
      app rawSemi (app (app (Algebra.denote .s) x)
        (Algebra.comp (Algebra.denote .k) (Algebra.denote .k))) := by
  rw [genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two, a_gen_sig2]
  have he := (Hstar.Polynomial.cast (sig2 0 2)).erase_raw x
  have hfn (y : Behavior) :
      Hstar.Polynomial.erase (sig2 0 2) y =
        app (app (Algebra.denote .s) y) (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) := by
    apply ext; intro z
    rw [Hstar.Polynomial.erase_apply, subs_apply, Behavior.comp_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyList]
    rfl
  rw [hfn, hfn, ← rawSemi_eq_semiCandidate] at he
  exact he

theorem envelope_g0_g2_k (x : Behavior) :
    app (app aConstructor (app genStep0 (app genStep2 (Algebra.denote .k)))) x = TOP ∨
      x ≤ (Algebra.denote .k : Behavior) ⊔
        app (Algebra.denote .k) (app (app (Algebra.denote .pair) TOP) TOP) := by
  rw [genStep0, genStep2, ← handlerGen_zero, ← handlerGen_two, a_gen_sig2]
  exact raw_envelope_or_top (sig2 0 2)
    (e := (Algebra.denote .k : Behavior) ⊔
      app (Algebra.denote .k) (app (app (Algebra.denote .pair) TOP) TOP)) (by
    rw [envelope_sig2_eq 0 2 I (app (app (Algebra.denote .pair) TOP) TOP)
      (fun h => by rw [Behavior.identity_apply]; rfl)
      (fun h => by rw [pair_app]; rfl)]
    apply ext; intro h0; apply ext; intro h1
    rw [sup_app, sup_app, sup_app, sup_app, Behavior.comp_apply, k_apply, k_apply, k_apply,
      Behavior.identity_apply, pair_app]) x

-- UNIT = COMP SEMI CB characterization and cover (directly from Hstar.Semi).

private theorem comp_semi_cb_apply_ge_id (x : Behavior) :
    I ≤ app rawSemi (app (app (Algebra.denote .c) (Algebra.denote .b)) x) := by
  refine le_trans ?_ (app_mono le_rfl (app_mono le_rfl (_root_.bot_le : BOT ≤ x)))
  rw [rawSemi_eq_a_genStep0_k, genStep0]
  have hadm : Algebra.Admissible (box BOT) (Algebra.denote .k) := by
    apply Algebra.le_of_app_le; intro y
    change app (Algebra.comp (box BOT) (Algebra.denote .k)) y ≤ app I y
    rw [Behavior.comp_apply, box_apply, k_apply, Behavior.identity_apply]
  have h := aBind_instance_le
    (app (app generatorArrow falseSelector) (Algebra.denote .k))
    [app (app (Algebra.denote .c) (Algebra.denote .b)) BOT] hadm
  refine le_trans ?_ h
  apply Algebra.le_of_app_le; intro f
  change app I f ≤ app (app (app (app (app (app generatorArrow falseSelector)
    (Algebra.denote .k)) (box BOT)) (Algebra.denote .k))
    (app (app (Algebra.denote .c) (Algebra.denote .b)) BOT)) f
  rw [genArrow_app, falseSelector_apply, k_apply,
    cb_app, box_apply, Behavior.comp_apply, k_apply, Behavior.identity_apply]

theorem comp_semi_cb_cases (x : Behavior) :
    app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) x = TOP ∨
      app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) x = I := by
  rw [Behavior.comp_apply]
  have hge := comp_semi_cb_apply_ge_id x
  rw [rawSemi_eq_semiCandidate] at hge ⊢
  rcases semiCandidate_range (app (app (Algebra.denote .c) (Algebra.denote .b)) x) with h | h | h
  · exfalso
    rw [h] at hge
    have htop := app_mono hge (le_refl (TOP : Behavior))
    rw [Behavior.identity_apply, bot_apply] at htop
    exact _root_.top_ne_bot (htop.antisymm _root_.bot_le)
  · exact Or.inr h
  · exact Or.inl h

theorem comp_semi_cb_eq_unit :
    Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b)) =
      app (app (Algebra.denote .intersection) rawSemi) (app (Algebra.denote .k) I) := by
  have htop_eq : app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) TOP = TOP := by
    rcases comp_semi_cb_cases TOP with h | h
    · exact h
    · exfalso
      rw [Behavior.comp_apply, rawSemi_eq_semiCandidate] at h
      have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) TOP ≤ I :=
        (semiCandidate_extensive _).trans_eq h
      have hti := app_mono (app_mono hcb (le_refl I)) (le_refl (BOT : Behavior))
      rw [cb_app, Behavior.comp_apply, Behavior.identity_apply, top_apply, Behavior.identity_apply,
        Behavior.identity_apply] at hti
      exact _root_.top_ne_bot (hti.antisymm _root_.bot_le)
  have hcl : IsClosure (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) := by
    apply TypeConstruction.isClosure_of_extensive_idempotent
    · intro x
      rcases comp_semi_cb_cases x with h | h
      · rw [h]; exact _root_.le_top
      · rw [h]
        rw [Behavior.comp_apply, rawSemi_eq_semiCandidate] at h
        have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ I :=
          (semiCandidate_extensive _).trans_eq h
        have := app_mono hcb (le_refl I)
        simpa only [cb_app, Algebra.identity_comp, Behavior.identity_apply] using this
    · intro x
      rcases comp_semi_cb_cases x with h | h
      · rw [h, htop_eq]
      · rw [h, Behavior.comp_apply]
        have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) I = I := by
          apply ext; intro f; rw [cb_app, Algebra.comp_identity, Behavior.identity_apply]
        rw [hcb, rawSemi_eq_semiCandidate]
        exact semiCandidate_identity
  apply le_antisymm
  · apply Algebra.le_of_app_le; intro x
    change app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) x ≤
      app (app (app (Algebra.denote .intersection) rawSemi) (app (Algebra.denote .k) I)) x
    rw [intersection_apply]
    rcases comp_semi_cb_cases x with h | h
    · rw [h]
      have hne : ¬ (x ≤ I) := by
        intro hx
        have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ I := by
          apply Algebra.le_of_app_le; intro f
          change app (app (app (Algebra.denote .c) (Algebra.denote .b)) x) f ≤ app I f
          rw [cb_app, Behavior.identity_apply]
          exact (Algebra.comp_mono le_rfl hx).trans_eq (Algebra.comp_identity f)
        rw [Behavior.comp_apply, rawSemi_eq_semiCandidate] at h
        have hle := (app_mono (le_refl semiCandidate) hcb).trans_eq semiCandidate_identity
        rw [h] at hle
        have hb := app_mono hle (le_refl (BOT : Behavior))
        rw [top_apply, Behavior.identity_apply] at hb
        exact _root_.top_ne_bot (hb.antisymm _root_.bot_le)
      have hsemi : app rawSemi x = TOP := by
        rw [rawSemi_eq_semiCandidate]
        rcases semiCandidate_range x with hs | hs | hs
        · exact (hne ((semiCandidate_extensive x).trans_eq hs |>.trans _root_.bot_le)).elim
        · exact (hne ((semiCandidate_extensive x).trans_eq hs)).elim
        · exact hs
      have hle : app rawSemi x ≤ app (intersection rawSemi (app (Algebra.denote .k) I)) x :=
        (app_mono le_sup_left (le_closure _ x)).trans (map_closure_le _ x)
      rwa [hsemi] at hle
    · rw [h]
      have hle : app (app (Algebra.denote .k) I) x ≤
          app (intersection rawSemi (app (Algebra.denote .k) I)) x :=
        (app_mono le_sup_right (le_closure _ x)).trans (map_closure_le _ x)
      simpa only [k_apply] using hle
  · rw [intersection_apply]
    apply TypeConstruction.closure_le_of_isClosure hcl
    refine sup_le ?_ ?_
    · apply Algebra.le_of_app_le; intro x
      change app rawSemi x ≤ app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) x
      rcases comp_semi_cb_cases x with h | h
      · rw [h]; exact _root_.le_top
      · rw [h]
        rw [Behavior.comp_apply, rawSemi_eq_semiCandidate] at h
        have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ I :=
          (semiCandidate_extensive _).trans_eq h
        have hx : x ≤ I := by
          have := app_mono hcb (le_refl I)
          simpa only [cb_app, Algebra.identity_comp, Behavior.identity_apply] using this
        rw [rawSemi_eq_semiCandidate]
        exact (app_mono (le_refl semiCandidate) hx).trans_eq semiCandidate_identity
    · apply Algebra.le_of_app_le; intro x
      change app (app (Algebra.denote .k) I) x ≤
        app (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) x
      rw [k_apply, Behavior.comp_apply]
      exact comp_semi_cb_apply_ge_id x

theorem comp_semi_cb_cover {f g : Behavior}
    (hi : app f I ≤ app g I) (htop : app f TOP ≤ app g TOP) :
    Algebra.comp f (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) ≤
      Algebra.comp g (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) := by
  apply Algebra.le_of_app_le; intro x
  change app (Algebra.comp f (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b)))) x ≤
    app (Algebra.comp g (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b)))) x
  conv_lhs => rw [Behavior.comp_apply]
  conv_rhs => rw [Behavior.comp_apply]
  rcases comp_semi_cb_cases x with h | h <;> rw [h]
  · exact htop
  · exact hi

theorem comp_closure_intersection :
    Algebra.comp (Algebra.denote .closure : Behavior) (Algebra.denote .intersection : Behavior) =
      (Algebra.denote .intersection : Behavior) := by
  apply ext
  intro x
  rw [Behavior.comp_apply]
  change IsClosure (app (Algebra.denote .intersection) x)
  have hle_left (y : Behavior) : x ≤ closure (x ⊔ y) := by
    apply Algebra.le_of_app_le; intro z
    exact (app_mono le_sup_left (le_closure (x ⊔ y) z)).trans (map_closure_le (x ⊔ y) z)
  have hle_right (y : Behavior) : y ≤ closure (x ⊔ y) := by
    apply Algebra.le_of_app_le; intro z
    exact (app_mono le_sup_right (le_closure (x ⊔ y) z)).trans (map_closure_le (x ⊔ y) z)
  apply TypeConstruction.isClosure_of_extensive_idempotent
  · intro y
    rw [intersection_apply]
    exact hle_right y
  · intro y
    rw [intersection_apply, intersection_apply]
    change closure (x ⊔ closure (x ⊔ y)) = closure (x ⊔ y)
    apply le_antisymm
    · apply TypeConstruction.closure_le_of_isClosure (TypeConstruction.isClosure_closure (x ⊔ y))
      exact sup_le (hle_left y) le_rfl
    · exact hle_right (closure (x ⊔ y))

theorem comp_closure_closedFixedPoint :
    Algebra.comp (Algebra.denote .closure : Behavior)
      (Algebra.denote .closureFixedPoint : Behavior) =
      (Algebra.denote .closureFixedPoint : Behavior) := by
  apply ext
  intro f
  rw [Behavior.comp_apply, TypeConstruction.closureFixedPoint_apply]
  exact TypeConstruction.isClosure_closedFixedPoint f

theorem app_closedFixedPoint_le (f : Behavior) :
    app f (TypeConstruction.closedFixedPoint f) ≤ TypeConstruction.closedFixedPoint f :=
  TypeConstruction.closedFixedPoint_prefixed f

theorem app_identity_le_closedFixedPoint (f : Behavior) :
    app f I ≤ TypeConstruction.closedFixedPoint f := by
  have hi : I ≤ TypeConstruction.closedFixedPoint f := by
    apply Algebra.le_of_app_le; intro x
    change app I x ≤ app (TypeConstruction.closedFixedPoint f) x
    rw [Behavior.identity_apply]
    exact (TypeConstruction.isClosure_closedFixedPoint f).extensive x
  exact (app_mono le_rfl hi).trans (TypeConstruction.closedFixedPoint_prefixed f)

theorem typeArrow_comp (a b c d : Behavior) :
    Algebra.comp (app (app (Algebra.denote .typeArrow : Behavior) a) b)
        (app (app (Algebra.denote .typeArrow : Behavior) c) d) =
      app (app (Algebra.denote .typeArrow : Behavior) (Algebra.comp c a))
        (Algebra.comp b d) :=
  TypeConstruction.arrow_comp a b c d

theorem closedFixedPoint_bot_of_app_div_le {f : Behavior} (hf : app f div ≤ div) :
    app (TypeConstruction.closedFixedPoint f) BOT = BOT := by
  have hle : TypeConstruction.closedFixedPoint f ≤ div :=
    TypeConstruction.closedFixedPoint_le closure_div hf
  exact ((app_mono hle le_rfl).trans_eq div_bot).antisymm _root_.bot_le

theorem comp_b_false :
    Algebra.comp (Algebra.denote .b : Behavior) falseSelector = falseSelector := by
  apply ext; intro x; apply ext; intro y; apply ext; intro z
  simp only [Behavior.comp_apply, b_eval, falseSelector_apply]

private theorem post_identity (k : Nat) : Hstar.Polynomial.post k I = I := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply ext; intro f; apply ext; intro x
    change app (app (app (Algebra.denote .b) (Hstar.Polynomial.post k I)) f) x = _
    rw [b_eval, ih, Behavior.identity_apply, Behavior.identity_apply]

theorem isGenHandler_tran_identity {h : Behavior} (hh : IsGenHandler h) :
    app (app (Algebra.denote .c) h) I = falseSelector := by
  obtain ⟨k, rfl⟩ := hh
  apply ext; intro r
  rw [tran_apply, falseSelector, k_apply, handlerGen_apply, post_identity]

theorem tran_generatorArrow_identity {g h : Behavior}
    (hh : app (app (Algebra.denote .c) h) I = falseSelector) :
    app (app (Algebra.denote .c) (app (app generatorArrow h) g)) I =
      Algebra.comp (Algebra.denote .b : Behavior) (app (app (Algebra.denote .c) g) I) := by
  apply ext; intro r; apply ext; intro f; apply ext; intro x
  have hhr : app (app h r) I = I := by
    have h1 := congrArg (app · r) hh
    rwa [tran_apply, falseSelector, k_apply] at h1
  rw [tran_apply, genArrow_app, Behavior.comp_apply, b_eval, tran_apply, hhr,
    Behavior.identity_apply]

private theorem generator_tran_identity_constant {m : Nat} (a : Fin m → Nat) (x : Behavior) :
    app (app (app (app (Algebra.denote .c) (Algebra.denote (Hstar.Polynomial.generator a))) I)
      (app (Algebra.denote .k) x)) BOT = Hstar.Polynomial.constant m x := by
  have hpoint (env : Fin m → Behavior) :
      applyList (app (app (app (app (Algebra.denote .c)
        (Algebra.denote (Hstar.Polynomial.generator a))) I)
        (app (Algebra.denote .k) x)) BOT) (List.ofFn env).reverse =
      applyList (Hstar.Polynomial.constant m x) (List.ofFn env).reverse := by
    rw [tran_apply]
    change applyList (app (Hstar.Polynomial.transport a (app (Algebra.denote .k) x) I) BOT)
      (List.ofFn env).reverse = _
    rw [Hstar.Polynomial.generator_apply a (app (Algebra.denote .k) x) I BOT env, k_apply]
    exact (raise_iterate_applyList _ _ _ (by simp)).symm
  apply le_antisymm
  · apply le_of_applyList_fin m
    intro env
    exact (hpoint env).le
  · apply le_of_applyList_fin m
    intro env
    exact (hpoint env).ge

theorem isPolyGen_comp_eq_intersection_of_tran_eq {g h : Behavior}
    (htran : app (app (Algebra.denote .c) g) I = app (app (Algebra.denote .c) h) I)
    (hg : IsPolyGen g) (hh : IsPolyGen h) :
    Algebra.comp (app aConstructor g) (app aConstructor h) =
      app (app (Algebra.denote .intersection : Behavior) (app aConstructor g))
        (app aConstructor h) := by
  obtain ⟨m, a, rfl⟩ := hg
  obtain ⟨n, b, rfl⟩ := hh
  have hmn : m = n := by
    apply constant_spine_arity_eq
    intro x
    change Hstar.Polynomial.constant m x ≤ Hstar.Polynomial.constant n x
    rw [← generator_tran_identity_constant a x, ← generator_tran_identity_constant b x, htran]
  subst hmn
  rw [intersection_apply]
  exact Hstar.Polynomial.raw_comp_eq_intersection a b

/-- `e` reflects TOP: `e x = TOP` implies `x = TOP`. -/
def ReflectsTop (e : Behavior) : Prop := ∀ x : Behavior, app e x = TOP → x = TOP

theorem reflectsTop_identity : ReflectsTop I := by
  intro x hx
  rwa [Behavior.identity_apply] at hx

theorem reflectsTop_k : ReflectsTop (Algebra.denote .k : Behavior) := by
  intro x hx
  have h := congrArg (app · BOT) hx
  rwa [k_apply, top_apply] at h

theorem reflectsTop_w : ReflectsTop (Algebra.denote .w : Behavior) := by
  intro x hx
  apply eq_top_of_app_bot
  apply eq_top_of_app_bot
  have h := congrArg (app · BOT) hx
  rwa [copy_apply, top_apply] at h

theorem reflectsTop_cb {u : Behavior} (hu : app u BOT = BOT) :
    ReflectsTop (app (app (Algebra.denote .c) (Algebra.denote .b)) u) := by
  intro x hx
  apply eq_top_of_app_bot
  have h := congrArg (app · BOT) hx
  rwa [cb_app, Behavior.comp_apply, hu, top_apply] at h

theorem reflectsTop_tran_s {u : Behavior} (hu : app u BOT = BOT) :
    ReflectsTop (app (app (Algebra.denote .c) (Algebra.denote .s : Behavior)) u) := by
  intro x hx
  apply eq_top_of_app_bot
  apply eq_top_of_app_bot
  have h := congrArg (app · BOT) hx
  rwa [tran_apply, subs_apply, hu, top_apply] at h

theorem reflectsTop_comp {f g : Behavior} (hf : ReflectsTop f) (hg : ReflectsTop g) :
    ReflectsTop (Algebra.comp f g) := by
  intro x hx
  exact hg x (hf (app g x) (by rwa [Behavior.comp_apply] at hx))

theorem reflectsTop_eq_top {e x : Behavior} (hx : app e x = TOP) (he : ReflectsTop e) :
    x = TOP := he x hx

theorem reflectsTop_eq_div {e f : Behavior} (hef : Algebra.comp e f = div) (hf : f ≤ div)
    (he : ReflectsTop e) : f = div := by
  apply ext
  intro x
  by_cases hx : x = BOT
  · subst x
    rw [div_bot]
    exact ((app_mono hf le_rfl).trans_eq div_bot).antisymm _root_.bot_le
  · rw [div_eq_top_of_ne_bot hx]
    apply he
    have h := congrArg (app · x) hef
    rwa [Behavior.comp_apply, div_eq_top_of_ne_bot hx] at h

theorem reflectsTop_b {f : Behavior} (hf : ReflectsTop f) :
    ReflectsTop (app (Algebra.denote .b : Behavior) f) := by
  intro x hx
  apply ext; intro y
  rw [top_apply]
  apply hf
  have h := congrArg (app · y) hx
  rwa [b_eval, top_apply] at h

theorem typeArrow_identity (a b : Behavior) :
    app (app (app (Algebra.denote .typeArrow : Behavior) a) b) I = Algebra.comp b a := by
  apply ext; intro x
  change app (app (TypeConstruction.arrow a b) I) x = app (Algebra.comp b a) x
  rw [TypeConstruction.arrow_apply, Behavior.comp_apply, Behavior.identity_apply]

theorem typeArrow_comp_k (a b : Behavior) :
    Algebra.comp (app (app (Algebra.denote .typeArrow : Behavior) a) b)
        (Algebra.denote .k : Behavior) =
      Algebra.comp (Algebra.denote .k : Behavior) b := by
  apply ext; intro x; apply ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply]
  change app (app (TypeConstruction.arrow a b) (app (Algebra.denote .k) x)) y =
    app (app (Algebra.denote .k) (app b x)) y
  rw [TypeConstruction.arrow_apply, k_apply, k_apply]

theorem isPolyGen_comp_eq_div_symm {g h : Behavior}
    (hdiv : Algebra.comp (app aConstructor g) (app aConstructor h) = div)
    (hg : IsPolyGen g) (hh : IsPolyGen h) :
    Algebra.comp (app aConstructor h) (app aConstructor g) = div := by
  obtain ⟨m, a, rfl⟩ := hg
  obtain ⟨n, b, rfl⟩ := hh
  change Algebra.comp (Hstar.Polynomial.raw a) (Hstar.Polynomial.raw b) = div at hdiv
  change Algebra.comp (Hstar.Polynomial.raw b) (Hstar.Polynomial.raw a) = div
  rw [Hstar.Polynomial.raw_comp_eq_div_iff] at hdiv ⊢
  intro j ⟨i, hij, hab⟩
  exact hdiv i ⟨j, hij.symm, hab.symm⟩

theorem comp_closedFixedPoint_universe :
    Algebra.comp (Algebra.denote .closureFixedPoint : Behavior)
        (Algebra.denote .closure : Behavior) =
      (Algebra.denote .closureFixedPoint : Behavior) := by
  apply ext; intro f
  rw [Behavior.comp_apply, TypeConstruction.closureFixedPoint_apply,
    TypeConstruction.closureFixedPoint_apply]
  change TypeConstruction.closedFixedPoint (closure f) = TypeConstruction.closedFixedPoint f
  apply le_antisymm
  · exact TypeConstruction.closedFixedPoint_le (TypeConstruction.isClosure_closedFixedPoint f)
      (closure_le f le_rfl (TypeConstruction.closedFixedPoint_prefixed f))
  · rw [← TypeConstruction.closureFixedPoint_apply, ← TypeConstruction.closureFixedPoint_apply]
    exact app_mono le_rfl (behavior_le_closure f)

theorem comp_closedFixedPoint_s_b :
    Algebra.comp (Algebra.denote .closureFixedPoint : Behavior)
        (app (Algebra.denote .s : Behavior) (Algebra.denote .b : Behavior)) =
      (Algebra.denote .closureFixedPoint : Behavior) := by
  apply ext; intro f
  rw [Behavior.comp_apply, TypeConstruction.closureFixedPoint_apply,
    TypeConstruction.closureFixedPoint_apply]
  apply le_antisymm
  · apply TypeConstruction.closedFixedPoint_le (TypeConstruction.isClosure_closedFixedPoint f)
    rw [subs_apply]
    change Algebra.comp (TypeConstruction.closedFixedPoint f)
        (app f (TypeConstruction.closedFixedPoint f)) ≤
      TypeConstruction.closedFixedPoint f
    calc Algebra.comp (TypeConstruction.closedFixedPoint f)
          (app f (TypeConstruction.closedFixedPoint f))
        ≤ Algebra.comp (TypeConstruction.closedFixedPoint f)
          (TypeConstruction.closedFixedPoint f) :=
          Algebra.comp_mono le_rfl (TypeConstruction.closedFixedPoint_prefixed f)
      _ = TypeConstruction.closedFixedPoint f := by
          have hcl := TypeConstruction.isClosure_closedFixedPoint f
          apply ext; intro x; rw [Behavior.comp_apply]; exact hcl.idempotent x
  · apply TypeConstruction.closedFixedPoint_le (TypeConstruction.isClosure_closedFixedPoint _)
    let u := TypeConstruction.closedFixedPoint
      (app (app (Algebra.denote .s : Behavior) (Algebra.denote .b : Behavior)) f)
    have hstep : Algebra.comp u (app f u) ≤ u := by
      have h := TypeConstruction.closedFixedPoint_prefixed
        (app (app (Algebra.denote .s : Behavior) (Algebra.denote .b : Behavior)) f)
      rw [subs_apply] at h
      exact h
    calc app f u = Algebra.comp I (app f u) := (Algebra.identity_comp _).symm
      _ ≤ Algebra.comp u (app f u) :=
          Algebra.comp_mono (TypeConstruction.isClosure_closedFixedPoint _).identity_le le_rfl
      _ ≤ u := hstep

theorem tran_intersection_wb_id :
    app (app (Algebra.denote .c)
          (app (Algebra.denote .intersection : Behavior)
            (app (Algebra.denote .w) (Algebra.denote .b))))
        I =
      (Algebra.denote .closureFixedPoint : Behavior) := by
  apply ext; intro f
  rw [tran_apply, intersection_apply, TypeConstruction.closureFixedPoint_apply]
  apply le_antisymm
  · apply closure_le _ (TypeConstruction.isClosure_closedFixedPoint f).identity_le
    rw [sup_app, wb_app]
    refine sup_le ?_ (TypeConstruction.closedFixedPoint_prefixed f)
    apply le_of_app_le; intro x; rw [Behavior.comp_apply]
    exact (TypeConstruction.isClosure_closedFixedPoint f).idempotent x |>.le
  · let t := app (closure (app (Algebra.denote .w) (Algebra.denote .b) ⊔ f)) I
    have ht : app (app (Algebra.denote .w) (Algebra.denote .b) ⊔ f) t ≤ t := map_closure_le _ I
    rw [sup_app, wb_app] at ht
    have hI : I ≤ t := le_closure _ I
    have hcomp : Algebra.comp t t ≤ t := le_sup_left.trans ht
    have hcl : IsClosure t :=
      TypeConstruction.isClosure_of_extensive_idempotent
        (fun x => by simpa only [Behavior.identity_apply] using app_mono hI (le_refl x))
        (fun x => le_antisymm
          (by simpa only [Behavior.comp_apply] using app_mono hcomp (le_refl x))
          (by simpa only [Behavior.identity_apply] using app_mono hI (le_refl (app t x))))
    exact TypeConstruction.closedFixedPoint_le hcl (le_sup_right.trans ht)

theorem comp_inr (x y : Behavior) : Algebra.comp (inr x) y = inr x := by
  apply ext; intro f; apply ext; intro g
  rw [Behavior.comp_apply, inr_apply, inr_apply]

theorem typeArrow_k (a b : Behavior) :
    app (app (Algebra.denote .typeArrow : Behavior) a) (app (Algebra.denote .k : Behavior) b) =
      app (Algebra.denote .k : Behavior) (app (Algebra.denote .k : Behavior) b) := by
  apply ext; intro f; apply ext; intro x
  change app (app (TypeConstruction.arrow a (app (Algebra.denote .k) b)) f) x = _
  rw [TypeConstruction.arrow_apply, k_apply, k_apply, k_apply]

theorem aConstructor_arrow_k (f : Behavior) :
    app aConstructor
        (app (app (Algebra.denote .typeArrow : Behavior) (Algebra.denote .k : Behavior)) f) =
      app f TOP := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    change app (app (TypeConstruction.arrow (Algebra.denote .k) f) r) s ≤ _
    rw [TypeConstruction.arrow_apply]
    exact app_mono le_rfl _root_.le_top
  · let r2 : Behavior := Algebra.comp (box TOP) (box TOP)
    let s2 : Behavior := Algebra.comp (Algebra.denote .k) (Algebra.denote .k)
    have hadm : Algebra.Admissible r2 s2 := by
      apply Algebra.le_of_app_le; intro x
      change app (Algebra.comp r2 s2) x ≤ app I x
      rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply, box_apply, box_apply,
        k_apply, k_apply, Behavior.identity_apply]
    have h := aBind_instance_le
      (app (app (Algebra.denote .typeArrow : Behavior) (Algebra.denote .k : Behavior)) f) [] hadm
    have hkt : app (Algebra.denote .k : Behavior) TOP = TOP := by
      apply ext; intro x; rw [k_apply, top_apply]
    have hkk : app r2 (app (Algebra.denote .k : Behavior) s2) = TOP := by
      rw [Behavior.comp_apply, box_apply, box_apply, k_apply, Behavior.comp_apply, hkt, hkt]
    change app (app (TypeConstruction.arrow (Algebra.denote .k) f) r2) s2 ≤ _ at h
    rw [TypeConstruction.arrow_apply, hkk] at h
    exact h

theorem subs_genArrow_b_eq_k {f : Behavior}
    (hf : Algebra.comp (Algebra.denote .b : Behavior) f =
      Algebra.comp (Algebra.denote .k : Behavior) f) :
    app (app (Algebra.denote .s) (app generatorArrow (Algebra.denote .b : Behavior))) f =
      app (app (Algebra.denote .s) (app generatorArrow (Algebra.denote .k : Behavior))) f := by
  apply ext; intro x; apply ext; intro s; apply ext; intro g; apply ext; intro y
  rw [subs_apply, subs_apply, genArrow_app, genArrow_app]
  have h1 := congrArg (fun h => app (app (app h x) s) y) hf
  rw [Behavior.comp_apply, Behavior.comp_apply] at h1
  rw [h1]

theorem genArrow_div_eq_top {b : Behavior}
    (hbot : app (app (app generatorArrow BOT) b) BOT =
      app (app (app generatorArrow TOP) b) BOT) :
    app (app generatorArrow div) b = app (app generatorArrow TOP) b := by
  apply ext; intro r
  by_cases hr : r = BOT
  · subst r
    apply ext; intro s; apply ext; intro f; apply ext; intro x
    have h1 := congrArg (fun h => app (app (app h s) f) x) hbot
    rw [genArrow_app, genArrow_app, bot_apply, bot_apply, top_apply, top_apply] at h1
    rw [genArrow_app, genArrow_app, div_bot, bot_apply, top_apply, top_apply]
    exact h1
  · apply ext; intro s; apply ext; intro f; apply ext; intro x
    simp only [genArrow_app, div_eq_top_of_ne_bot hr, top_apply]

theorem aConstructor_comp_c_genArrow (g : Behavior) :
    app (app aConstructor (Algebra.comp (Algebra.denote .c : Behavior) generatorArrow)) g =
      app (app (app generatorArrow (Algebra.denote .b : Behavior)) g) TOP := by
  apply ext; intro u; apply ext; intro f; apply ext; intro x
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [g, u, f, x] _).mpr
    intro r s _
    simpa only [applyList, Behavior.comp_apply, tran_apply, genArrow_app, b_eval, top_apply] using
      app_mono (app_mono (app_mono le_rfl _root_.le_top) le_rfl) (app_mono le_rfl _root_.le_top)
  · rw [genArrow_app, b_eval, top_apply]
    have hfg : app (app (app g TOP) u) (app f TOP) =
        app (app (app g TOP) u) (app f BOT) ⊔ app (app (app g BOT) u) (app f TOP) := by
      have h1 := app_top_top_eq_sup
        (Algebra.comp (app (app (Algebra.denote .c) (Algebra.denote .b)) f)
          (app (app (Algebra.denote .c) g) u))
      simp only [Behavior.comp_apply, tran_apply, b_eval] at h1
      exact h1
    rw [hfg]
    refine sup_le ?_ ?_
    · have hsafe : Algebra.Admissible BOT TOP := by
        apply Algebra.le_of_app_le; intro z
        change app (Algebra.comp BOT TOP) z ≤ _; rw [Behavior.comp_apply, bot_apply]; exact _root_.bot_le
      have h := aBind_instance_le
        (Algebra.comp (Algebra.denote .c : Behavior) generatorArrow) [g, u, f, x] hsafe
      simpa only [applyList, Behavior.comp_apply, tran_apply, genArrow_app, bot_apply] using h
    · have hadm : Algebra.Admissible (box TOP) (Algebra.denote .k) := by
        apply Algebra.le_of_app_le; intro z
        change app (Algebra.comp (box TOP) (Algebra.denote .k)) z ≤ app I z
        rw [Behavior.comp_apply, box_apply, k_apply, Behavior.identity_apply]
      have h := aBind_instance_le
        (Algebra.comp (Algebra.denote .c : Behavior) generatorArrow) [g, u, f, x] hadm
      have hkt : app (Algebra.denote .k : Behavior) TOP = TOP := by
        apply ext; intro z; rw [k_apply, top_apply]
      simp only [applyList, Behavior.comp_apply, tran_apply, genArrow_app, box_apply, hkt,
        top_apply] at h
      exact (app_mono (app_mono (app_mono le_rfl _root_.bot_le) le_rfl) le_rfl).trans h

private theorem post_top (k : Nat) : Hstar.Polynomial.post k TOP = TOP := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply ext; intro f; apply ext; intro x
    change app (app (app (Algebra.denote .b) (Hstar.Polynomial.post k TOP)) f) x = _
    rw [b_eval, ih, top_apply, top_apply, top_apply]

theorem isGenHandler_comp_a_genArrow_k {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp aConstructor (Algebra.comp (app generatorArrow h) (Algebra.denote .k : Behavior)) =
      Algebra.comp (app (Algebra.denote .typeArrow : Behavior) TOP) (box TOP) := by
  obtain ⟨k, rfl⟩ := hh
  apply ext; intro f; apply ext; intro g; apply ext; intro x
  rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply, box_apply]
  change app (app (app aConstructor (app (app generatorArrow (handlerGen k))
      (app (Algebra.denote .k) f))) g) x =
    app (app (TypeConstruction.arrow TOP (app f TOP)) g) x
  rw [TypeConstruction.arrow_apply, top_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [g, x] _).mpr
    intro r s _
    simpa only [applyList, genArrow_app, k_apply] using
      app_mono (app_mono le_rfl _root_.le_top) (app_mono le_rfl _root_.le_top)
  · have hsafe : Algebra.Admissible BOT TOP := by
      apply Algebra.le_of_app_le; intro z
      change app (Algebra.comp BOT TOP) z ≤ _; rw [Behavior.comp_apply, bot_apply]; exact _root_.bot_le
    have h := aBind_instance_le
      (app (app generatorArrow (handlerGen k)) (app (Algebra.denote .k) f)) [g, x] hsafe
    simpa only [applyList, genArrow_app, handlerGen_apply, post_top, k_apply, top_apply] using h

theorem isGenHandler_comp_a_genArrow_b {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp aConstructor (Algebra.comp (app generatorArrow h) (Algebra.denote .b : Behavior)) =
      Algebra.comp (app (Algebra.denote .typeArrow : Behavior) TOP) (box TOP) := by
  obtain ⟨k, rfl⟩ := hh
  apply ext; intro f; apply ext; intro g; apply ext; intro x
  rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply, box_apply]
  change app (app (app aConstructor (app (app generatorArrow (handlerGen k))
      (app (Algebra.denote .b) f))) g) x =
    app (app (TypeConstruction.arrow TOP (app f TOP)) g) x
  rw [TypeConstruction.arrow_apply, top_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [g, x] _).mpr
    intro r s _
    simpa only [applyList, genArrow_app, b_eval] using
      app_mono (app_mono le_rfl _root_.le_top) (app_mono le_rfl _root_.le_top)
  · have hfg : app (app f TOP) (app g TOP) =
        app (app f BOT) (app g TOP) ⊔ app (app f TOP) (app g BOT) := by
      have h3 := app_top_top_eq_sup
        (Algebra.comp (app (app (Algebra.denote .c) (Algebra.denote .b)) g) f)
      simp only [Behavior.comp_apply, cb_app] at h3
      rw [sup_comm] at h3
      exact h3
    rw [hfg]
    refine sup_le ?_ ?_
    · have hsafe : Algebra.Admissible BOT TOP := by
        apply Algebra.le_of_app_le; intro z
        change app (Algebra.comp BOT TOP) z ≤ _; rw [Behavior.comp_apply, bot_apply]; exact _root_.bot_le
      have h := aBind_instance_le
        (app (app generatorArrow (handlerGen k)) (app (Algebra.denote .b) f)) [g, x] hsafe
      simpa only [applyList, genArrow_app, handlerGen_apply, post_top, b_eval, bot_apply,
        top_apply] using h
    · have hadm : Algebra.Admissible (box TOP) (Algebra.denote .k) := by
        apply Algebra.le_of_app_le; intro z
        change app (Algebra.comp (box TOP) (Algebra.denote .k)) z ≤ app I z
        rw [Behavior.comp_apply, box_apply, k_apply, Behavior.identity_apply]
      have h := aBind_instance_le
        (app (app generatorArrow (handlerGen k)) (app (Algebra.denote .b) f)) [g, x] hadm
      have hkt : app (Algebra.denote .k : Behavior) TOP = TOP := by
        apply ext; intro z; rw [k_apply, top_apply]
      simp only [applyList, genArrow_app, b_eval, box_apply, hkt] at h
      exact (app_mono le_rfl (app_mono le_rfl _root_.bot_le)).trans h

theorem aConstructor_genArrow_id (g : Behavior) :
    app aConstructor (app (app generatorArrow I) g) =
      app (app (Algebra.denote .typeArrow : Behavior) TOP) (app aConstructor g) := by
  apply ext; intro f; apply ext; intro x
  change app (app (app aConstructor (app (app generatorArrow I) g)) f) x =
    app (app (TypeConstruction.arrow TOP (app aConstructor g)) f) x
  rw [TypeConstruction.arrow_apply, top_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [f, x] _).mpr
    intro r s hadm
    have h := aBind_instance_le g [app f TOP] hadm
    simpa only [applyList, genArrow_app, Behavior.identity_apply] using
      (app_mono le_rfl (app_mono le_rfl _root_.le_top)).trans h
  · apply (aConstructor_head_le_iff_app_top g [app f TOP] _).mpr
    intro r s hadm hrs
    have h := aBind_instance_le (app (app generatorArrow I) g) [f, x] hadm
    simpa only [applyList, genArrow_app, Behavior.identity_apply, hrs, top_apply] using h

private theorem lowerRaiseIter_snd_top (m : Nat) :
    app (lowerRaiseIter (m + 1)).2 TOP = TOP := by
  induction m with
  | zero =>
    change app (Algebra.comp I (Algebra.denote .k)) TOP = TOP
    rw [Behavior.comp_apply, Behavior.identity_apply]
    apply ext; intro x; rw [k_apply, top_apply]
  | succ m ih =>
    change app (Algebra.comp (lowerRaiseIter (m + 1)).2 (Algebra.denote .k)) TOP = TOP
    have hkt : app (Algebra.denote .k : Behavior) TOP = TOP := by
      apply ext; intro x; rw [k_apply, top_apply]
    rw [Behavior.comp_apply, hkt, ih]

private theorem idSec_apply_top (n p : Nat) (x : Behavior)
    (hx : applyList x (List.replicate p TOP) = TOP) :
    applyList (app (ASimpleIdentity.idSec n) x) (List.replicate (2 * n + p) TOP) = TOP := by
  induction n generalizing p x with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add]
    change applyList (app I x) (List.replicate p TOP) = TOP
    rwa [Behavior.identity_apply]
  | succ n ih =>
    have h2 : 2 * (n + 1) + p = 1 + (2 * n + (p + 1)) := by omega
    rw [h2, List.replicate_add, applyList_append]
    change applyList (app (app (ASimpleIdentity.idSec (n + 1)) x) TOP)
      (List.replicate (2 * n + (p + 1)) TOP) = TOP
    have hsec : app (app (ASimpleIdentity.idSec (n + 1)) x) TOP =
        app (ASimpleIdentity.idSec n) (Algebra.pair x TOP) := ASimple.sectionStep_apply _ _ _
    rw [hsec]
    apply ih (p + 1) (Algebra.pair x TOP)
    rw [List.replicate_succ, applyList, Behavior.pair_apply, top_apply, top_apply, applyList_top]

theorem isGenHandler_comp_wb_a_genArrow {h : Behavior} (hh : IsGenHandler h) :
    Algebra.comp (app (app (Algebra.denote .w) (Algebra.denote .b)) aConstructor)
        (app generatorArrow h) =
      app (app (Algebra.denote .c) aConstructor) TOP := by
  obtain ⟨k, rfl⟩ := hh
  apply ext; intro g
  rw [Behavior.comp_apply, wb_app, Behavior.comp_apply, tran_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    change app (app (app aConstructor (app (app generatorArrow (handlerGen k)) g)) r) s ≤ _
    apply (aConstructor_head_le_iff _ [r, s] _).mpr
    intro r1 s1 hadm1
    have h := aBind_instance_le g [TOP] hadm1
    simpa only [applyList, genArrow_app] using (app_mono le_rfl _root_.le_top).trans h
  · apply (aConstructor_head_le_iff_widthPair g [TOP] _).mpr
    intro n
    change app (app (app g (ASimpleIdentity.retract aConstructor n)) (ASimpleIdentity.idSec n)) TOP ≤ _
    let m := 2 * n + k + 1
    have hout := aBind_instance_le
      (app aConstructor (app (app generatorArrow (handlerGen k)) g)) []
      (lowerRaiseIter_exact m).le
    have hin := aBind_instance_le
      (app (app generatorArrow (handlerGen k)) g)
      [(lowerRaiseIter m).1, (lowerRaiseIter m).2]
      (widthPair_admissible n)
    have htop : app (lowerRaiseIter m).1
        (app (Hstar.Polynomial.post k (ASimpleIdentity.idSec n)) (lowerRaiseIter m).2) = TOP := by
      rw [lowerRaiseIter_apply]
      cases k with
      | zero =>
        change applyList (app (ASimpleIdentity.idSec n) (lowerRaiseIter (2 * n + 0 + 1)).2)
            (List.replicate (2 * n + 1) TOP) = TOP
        exact idSec_apply_top n 1 _ (by rw [List.replicate_one, applyList, lowerRaiseIter_snd_top]; rfl)
      | succ k' =>
        have hm : 2 * n + (k' + 1) + 1 = (k' + 1) + (2 * n + 1) := by omega
        change applyList (app (Hstar.Polynomial.post (k' + 1) (ASimpleIdentity.idSec n))
            (lowerRaiseIter (2 * n + (k' + 1) + 1)).2)
            (List.replicate (2 * n + (k' + 1) + 1) TOP) = TOP
        rw [hm, List.replicate_add, applyList_append,
          Hstar.Polynomial.post_apply (k' + 1) _ _ _ List.length_replicate]
        have hkt : applyList (lowerRaiseIter ((k' + 1) + (2 * n + 1))).2
            (List.replicate (k' + 1) TOP) = TOP := by
          rw [List.replicate_succ, applyList]
          have hpos : (k' + 1) + (2 * n + 1) = (k' + 2 * n + 1) + 1 := by omega
          rw [hpos, lowerRaiseIter_snd_top, applyList_top]
        rw [hkt]
        exact idSec_apply_top n 1 TOP (by rw [List.replicate_one, applyList, top_apply]; rfl)
    have hcomb := hin.trans hout
    simpa only [applyList, genArrow_app, handlerGen_apply, htop] using hcomb

theorem comp_aConstructor_genArrow_k_b (h : Behavior) :
    Algebra.comp aConstructor
        (app (app generatorArrow (app (Algebra.denote .k) h)) (Algebra.denote .b)) =
      app (app (Algebra.denote .c) (Algebra.denote .b)) (app h div) := by
  apply ext; intro x
  rw [Behavior.comp_apply, tran_apply]
  have heq : app aConstructor
      (app (app (app generatorArrow (app (Algebra.denote .k) h)) (Algebra.denote .b)) x) =
      app aConstructor (Algebra.comp (Algebra.denote .k)
        (Algebra.comp (app (Algebra.denote .b) x) h)) := by
    apply aConstructor_eq_of_eq_on_exact_pairs
    intro r s hrs
    apply ext; intro u
    rw [genArrow_app, k_apply, b_eval, Behavior.comp_apply, k_apply, Behavior.comp_apply,
      b_eval, ← Behavior.comp_apply (f := r), hrs, Behavior.identity_apply]
  rw [heq, aBind_retraction, Behavior.comp_apply]

end Hstar.Pomagma.GenericTypes
