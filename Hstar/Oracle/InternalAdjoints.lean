module

public import Hstar.Oracle.BinderResidual
public import Hstar.Oracle.KernelBinder
public import Hstar.Oracle.ClassifierClosure
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Transfer
import Hstar.Oracle.HornFamilies
import Hstar.Oracle.Callback

/-! # Internal right adjoints and continuity obstructions

Extends the finite right-adjoint pattern of `BinderResidual` to the invariant
binder `mask (V f)`, and proves sharp Scott-continuity obstructions ruling out
pure SKJA right adjoints for `DIV ∘ _`, `Orbit.search`, and even two-sign
extensional universal quantification `∀ n` on complementary classifier pairs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

open PartrecCompiler (num)
open ClosedLambda
open scoped ClosedLambda

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "DIV" => embed Behavior.div

/-! ## Finite right adjoint of the invariant binder -/

/-- Exact join of a binary callback over all `f`-prefixed points paired with
their maximal failure tests. -/
def invBinder (f q : Completion) : Completion :=
  ⨆ y : {y : Completion // app f y ≤ y}, app (app q (annihilator y.val)) y.val

theorem invariant_residual (f q z : Completion) :
    invBinder f q ≤ z ↔ q ≤ ceiling (mask (app V f)) z := by
  have hm : ∀ h x, app (app (mask (app V f)) h) x = BOT ∨
      app (app (mask (app V f)) h) x = TOP := by
    intro h x
    rw [mask_at]
    by_cases e : app h (app (app V f) x) = BOT
    · exact .inl ((normalize_zero _).mpr e)
    · exact .inr (nonzero e)
  rw [ceiling_iff _ _ _ hm]
  simp only [invBinder, iSup_le_iff, Subtype.forall, mask_at, normalize_zero]
  constructor
  · intro h a x he
    let y := app (app V f) x
    have hy : app f y ≤ y := map_closure_le f x
    have ha : a ≤ annihilator y := le_annihilator_iff.mpr he
    have hx : x ≤ y := le_closure f x
    exact (app_mono (app_mono le_rfl ha) hx).trans (h y hy)
  · intro h y hy
    apply h (annihilator y) y
    rw [closure_fixed hy, annihilator_apply_of_le le_rfl]

theorem invariant_section (f z : Completion) :
    invBinder f (ceiling (mask (app V f)) z) = z := by
  refine le_antisymm ((invariant_residual f _ z).mpr le_rfl) ?_
  have htop : app f TOP ≤ TOP := le_embed_top _
  have hle := le_iSup (fun y : {y : Completion // app f y ≤ y} =>
    app (app (ceiling (mask (app V f)) z) (annihilator y.val)) y.val) ⟨TOP, htop⟩
  refine le_trans ?_ hle
  rw [ceiling, sup_app, sup_app, k_apply, k_apply]
  exact le_sup_right

/-- Although `ceiling (mask (V f)) z` is a pure SKJA combinator monotone in `f`,
its left adjoint `invBinder f` is antitone in `f` and thus not uniform in `f`. -/
theorem no_uniform_invBinder :
    ¬ ∃ u : Completion, ∀ f q, app (app u f) q = invBinder f q := by
  rintro ⟨u, hu⟩
  let q0 : Completion := comp K (Church.atArg I)
  have hq0 (h x : Completion) : app (app q0 h) x = app h I := by
    rw [comp_apply, k_apply, Church.atArg_apply]
  have hle : I ≤ app K TOP := le_of_app_le fun _ => by rw [k_apply]; exact le_embed_top _
  have hmono : invBinder I q0 ≤ invBinder (app K TOP) q0 := by
    rw [← hu, ← hu]
    exact app_mono (app_mono le_rfl hle) le_rfl
  have htop : TOP ≤ invBinder I q0 := by
    have hbot : app I BOT ≤ BOT := by rw [identity_apply]
    have e := le_iSup (fun y : {y : Completion // app I y ≤ y} =>
      app (app q0 (annihilator y.val)) y.val) ⟨BOT, hbot⟩
    rw [hq0, annihilator_apply_of_not_le (fun hi =>
      Plotkin.idB_ne_bot (le_bot_iff.mp ((embed_le_iff _ _).mp hi)))] at e
    exact e
  have hbot : invBinder (app K TOP) q0 ≤ BOT := by
    refine iSup_le fun y => ?_
    have hy : y.val = TOP := le_antisymm (le_embed_top _) (by
      have h := y.property; rwa [k_apply] at h)
    rw [hq0, hy, annihilator_apply_of_le (le_embed_top _)]
  exact Behavior.bot_ne_top (embedding.injective
    (le_antisymm (embed_bot_le _) (htop.trans (hmono.trans hbot))))

/-! ## Continuity obstructions for internal right adjoints -/

/-- `DIV ∘ _` has no continuous right adjoint in `Completion`. -/
theorem no_div_right_adjoint :
    ¬ ∃ r : Completion, ∀ f g, comp DIV f ≤ g ↔ f ≤ app r g := by
  rintro ⟨r, hr⟩
  obtain ⟨x, hx, hn, ht⟩ := not_compact_top
  let g : ℕ → Completion := fun n => app K (embed (x n))
  have hg_mono : Monotone g := fun _ _ h =>
    app_mono le_rfl ((embed_le_iff _ _).mpr (hx h))
  have hg_sup : (⨆ n, g n) = app K TOP := by
    apply ext_app
    intro a
    rw [iSup_app_left, k_apply]
    simp only [g, k_apply, ht]
  have hbot (n : ℕ) : app r (g n) ≤ BOT := by
    apply le_of_app_le
    intro a
    rw [bot_apply]
    by_contra hne
    have hne' : app (app r (g n)) a ≠ BOT := fun e => hne e.le
    have h1 : comp DIV (app r (g n)) ≤ g n := (hr _ _).mpr le_rfl
    have h2 := app_mono h1 (le_refl a)
    rw [comp_apply, nonzero hne', k_apply] at h2
    exact hn n (le_antisymm _root_.le_top ((embed_le_iff _ _).mp h2))
  have hlim : app r (app K TOP) ≤ BOT := by
    rw [← hg_sup]
    exact app_chain r g hg_mono BOT hbot
  have htop : TOP ≤ app r (app K TOP) := (hr TOP (app K TOP)).mp
    (le_of_app_le fun _ => by rw [k_apply]; exact le_embed_top _)
  exact Behavior.bot_ne_top (embedding.injective
    (le_antisymm (embed_bot_le _) (htop.trans hlim)))

private theorem tableOf_lt_sup :
    (⨆ k : ℕ, tableOf DiscreteTestable.nat (fun m => m < k)) =
      tableOf DiscreteTestable.nat (fun _ => True) := by
  let T := DiscreteTestable.nat
  apply le_antisymm
  · exact iSup_le fun k => (tableOf_le_iff T _ _).mpr fun _ _ => trivial
  · refine le_of_app_le fun y => ?_
    rw [iSup_app_left]
    refine iSup_le fun u => iSup_le fun v => ?_
    have h0 : app (tableOf T (fun _ => True)) (embed v.val) ≤
        ⨆ k, app (tableOf T (fun m => m < k)) (embed v.val) := by
      unfold tableOf
      rcases testable_cases T.toTestable v.val with hb | ⟨m, hv, hc⟩ | ht
      · rw [(classifies_domStates T _).bot v.val hb]; exact embed_bot_le _
      · refine le_iSup_of_le (m + 1) ?_
        rw [(classifies_domStates T _).valid v.val m hv hc,
          (classifies_domStates T _).valid v.val m hv hc,
          ite_eq_left trivial, ite_eq_left (Nat.lt_succ_self m)]
      · refine le_iSup_of_le 0 ?_
        rw [(classifies_domStates T _).top v.val ht,
          (classifies_domStates T _).top v.val ht]
    exact (embed_app_le u.property (le_refl (embed v.val))).trans
      (h0.trans (iSup_mono fun k => app_mono le_rfl v.property))

/-- Helper step mapping every canonical numeral to `encode 0`, partial numerals to
`BOT`, and invalid inputs to `TOP`. -/
def collapseNat : Completion :=
  embed (lam1 (cst DiscreteTestable.nat.testOn ⋆ v0 ⋆ cst (DiscreteTestable.nat.encode 0)))

theorem collapseNat_apply (x : Behavior) :
    app collapseNat (embed x) =
      app (app (embed DiscreteTestable.nat.testOn) (embed x))
        (embed (DiscreteTestable.nat.encode 0)) := by
  unfold collapseNat
  rw [app_embed, app_embed, app_embed]
  apply congrArg embed
  beta

private theorem nat_cast_enc (k : ℕ) :
    Behavior.app DiscreteTestable.nat.cast (DiscreteTestable.nat.encode k) =
      DiscreteTestable.nat.encode k :=
  ((DiscreteTestable.nat.toTestable.total_iff (DiscreteTestable.nat.encode k)).mpr ⟨k, rfl⟩).1

private theorem nat_testOn_enc (k : ℕ) :
    Behavior.app DiscreteTestable.nat.testOn (DiscreteTestable.nat.encode k) =
      Algebra.denote Term.identity := by
  rw [TestingLogic.Testable.testOn_apply, nat_cast_enc k]
  exact ((DiscreteTestable.nat.toTestable.total_iff (DiscreteTestable.nat.encode k)).mpr ⟨k, rfl⟩).2

/-- `Orbit.search s` does not admit a continuous right adjoint in general. -/
theorem no_search_right_adjoint :
    ∃ s : Completion, ¬ ∃ r : Completion, ∀ f g, Orbit.search s f ≤ g ↔ f ≤ app r g := by
  refine ⟨collapseNat, ?_⟩
  rintro ⟨r, hr⟩
  let T := DiscreteTestable.nat
  let g : ℕ → Completion := fun k => tableOf T (fun m => m < k)
  have hg_mono : Monotone g := fun _ _ h =>
    (tableOf_le_iff T _ _).mpr fun _ hm => Nat.lt_of_lt_of_le hm h
  have hr_zero (k : ℕ) : app (app r (g k)) (embed (T.encode 0)) ≤ BOT := by
    have h1 : Orbit.search collapseNat (app r (g k)) ≤ g k := (hr _ _).mpr le_rfl
    have h2 : app (app r (g k)) (app collapseNat (embed (T.encode k))) ≤
        app (g k) (embed (T.encode k)) := by
      have hs : Orbit.stage collapseNat (app r (g k)) 1 ≤ Orbit.search collapseNat (app r (g k)) := by
        rw [Orbit.search_eq]; exact le_iSup _ 1
      have h3 := app_mono (hs.trans h1) (le_refl (embed (T.encode k)))
      simpa only [Orbit.stage, Orbit.shift_at] using h3
    have hcol : app collapseNat (embed (T.encode k)) = embed (T.encode 0) := by
      rw [collapseNat_apply, app_embed, nat_testOn_enc k, identity_apply]
    have hgk : app (g k) (embed (T.encode k)) = BOT := by
      have hv := (classifies_domStates T (fun m => m < k)).valid (T.encode k) k
        (nat_testOn_enc k) (nat_cast_enc k)
      simpa [g, tableOf, Nat.lt_irrefl] using hv
    rw [hcol, hgk] at h2
    exact h2
  have hlim : app (app r (tableOf T (fun _ => True))) (embed (T.encode 0)) ≤ BOT := by
    rw [← tableOf_lt_sup]
    have hc := app_chain (comp (Church.atArg (embed (T.encode 0))) r) g hg_mono BOT (fun k => by
      rw [comp_apply, Church.atArg_apply]; exact hr_zero k)
    simpa only [comp_apply, Church.atArg_apply] using hc
  let f0 := tableOf T (fun m => m = 0)
  have hf0 : Orbit.search collapseNat f0 ≤ tableOf T (fun _ => True) := by
    rw [Orbit.search_eq]
    refine iSup_le fun n => ?_
    induction n with
    | zero => exact (tableOf_le_iff T _ _).mpr fun _ _ => trivial
    | succ n ih =>
      refine le_of_app_le fun y => ?_
      refine iSup_le fun u => iSup_le fun v => ?_
      have hstep : app (Orbit.stage collapseNat f0 (n + 1)) (embed v.val) ≤
          app (tableOf T (fun _ => True)) (embed v.val) := by
        rw [Orbit.stage, Orbit.shift_at, collapseNat_apply]
        unfold tableOf
        rcases testable_cases T.toTestable v.val with hb | ⟨m, hv, hc⟩ | ht
        · rw [(classifies_domStates T _).bot v.val hb, app_embed, hb, bot_apply]
          have hbot : Behavior.app T.testOn ⊥ = ⊥ :=
            le_bot_iff.mp ((Behavior.app_mono le_rfl _root_.bot_le).trans_eq hb)
          exact (app_mono ih (le_refl BOT)).trans
            (show app (tableOf T fun _ => True) BOT ≤ BOT from
              ((classifies_domStates T _).bot ⊥ hbot).le)
        · rw [(classifies_domStates T _).valid v.val m hv hc, ite_eq_left trivial,
            app_embed, hv, identity_apply]
          have e := app_mono ih (le_refl (embed (T.encode 0)))
          have hv0 := (classifies_domStates T (fun _ => True)).valid (T.encode 0) 0
            (nat_testOn_enc 0) (nat_cast_enc 0)
          simpa [tableOf] using e.trans hv0.le
        · rw [(classifies_domStates T _).top v.val ht]
          exact le_embed_top _
      exact (embed_app_le u.property (le_refl (embed v.val))).trans
        (hstep.trans (app_mono le_rfl v.property))
  have hi : I ≤ app (app r (tableOf T (fun _ => True))) (embed (T.encode 0)) := by
    have hle := app_mono ((hr _ _).mp hf0) (le_refl (embed (T.encode 0)))
    have hv0 := (classifies_domStates T (fun m => m = 0)).valid (T.encode 0) 0
      (nat_testOn_enc 0) (nat_cast_enc 0)
    simpa [f0, tableOf] using hv0.ge.trans hle
  exact Plotkin.idB_ne_bot (le_bot_iff.mp ((embed_le_iff _ _).mp (hi.trans hlim)))

/-! ## Obstruction for two-sign extensional quantification -/

/-- Even when every numerical predicate is supplied alongside its exact negative
classifier `⟨tableOf Q, tableOf (¬ Q)⟩`, no completed combinator decides `∀ n`. -/
theorem no_two_sign_forall :
    ¬ ∃ f : Completion, ∀ Q : ℕ → Prop,
      app f (pair (tableOf DiscreteTestable.nat Q)
        (tableOf DiscreteTestable.nat (fun n => ¬ Q n))) = BOT ↔ ¬ ∀ n, Q n := by
  rintro ⟨f, hf⟩
  let T := DiscreteTestable.nat
  let p : ℕ → Completion := fun k =>
    pair (tableOf T (fun m => m < k)) (tableOf T (fun _ => False))
  have hp_mono : Monotone p := fun _ _ h =>
    app_mono (app_mono le_rfl ((tableOf_le_iff T _ _).mpr fun _ hm => Nat.lt_of_lt_of_le hm h)) le_rfl
  have hp_sup : (⨆ k, p k) =
      pair (tableOf T (fun _ => True)) (tableOf T (fun _ => False)) := by
    rw [← tableOf_lt_sup]
    apply ext_app
    intro c
    rw [iSup_app_left]
    simp only [p]
    have h1 : ∀ k, app (pair (tableOf T (fun m => m < k)) (tableOf T (fun _ => False))) c =
        app (app c (tableOf T (fun m => m < k))) (tableOf T (fun _ => False)) :=
      fun _ => Horn.pair_at _ _ _
    simp only [h1, Horn.pair_at]
    have h2 : app c (⨆ k, tableOf T (fun m => m < k)) =
        ⨆ k, app c (tableOf T (fun m => m < k)) := by
      apply le_antisymm
      · exact app_chain c (fun k => tableOf T (fun m => m < k))
          (fun _ _ h => (tableOf_le_iff T _ _).mpr fun _ hm => Nat.lt_of_lt_of_le hm h)
          _ (fun k => le_iSup (fun k => app c (tableOf T (fun m => m < k))) k)
      · exact iSup_le fun k => app_mono le_rfl
          (le_iSup (fun k => tableOf T (fun m => m < k)) k)
    rw [h2, iSup_app_left]
  have hfp (k : ℕ) : app f (p k) ≤ BOT := by
    have hle : p k ≤ pair (tableOf T (fun m => m < k)) (tableOf T (fun m => ¬ m < k)) :=
      app_mono le_rfl ((tableOf_le_iff T _ _).mpr fun _ h => False.elim h)
    have hbot : app f (pair (tableOf T (fun m => m < k)) (tableOf T (fun m => ¬ m < k))) = BOT :=
      (hf (fun m => m < k)).mpr fun h => Nat.lt_irrefl k (h k)
    exact (app_mono le_rfl hle).trans_eq hbot
  have hlim : app f (pair (tableOf T (fun _ => True)) (tableOf T (fun _ => False))) = BOT := by
    apply le_antisymm _ (embed_bot_le _)
    rw [← hp_sup]
    exact app_chain f p hp_mono BOT hfp
  have htrue : app f (pair (tableOf T (fun _ => True)) (tableOf T (fun _ => ¬ True))) = BOT := by
    have e : (fun _ : ℕ => ¬ True) = (fun _ : ℕ => False) := funext fun _ => propext not_true
    rwa [e]
  exact ((hf (fun _ => True)).mp htrue) fun _ => trivial

end Hstar.Observation.Completion.Kernel
