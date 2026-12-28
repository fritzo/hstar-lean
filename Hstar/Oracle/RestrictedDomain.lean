module

public import Hstar.Oracle.DomainGuard
public import Hstar.Oracle.RestrictedRecursion
import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Unifying domain guards with localized restricted recursion

Connects `DomainGuard` (`guardOp`, `Classifies`) to `RestrictedRecursion`
(`op`, `fix`, `Edge`, `table`). Proves localized Park and Noetherian
fixed-point rules under `H_d`, recovers `NatGuard.natGuard_induct` as a
factored corollary, establishes observer commutation and `WFIX` fusion, and
builds relation combinators (transitive closure, pullback, disjoint sum,
product, and lexicographic product) with Ackermann totality and uniqueness.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num eqC eq_num)
open Restricted

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "SEMI" => embed Behavior.rawSemi

private theorem semi_bot_pure : ap Behavior.rawSemi ⊥ = ⊥ :=
  (Hstar.TestingLogic.rawSemi_fixed_iff ⊥).mpr (.inl rfl)

private theorem semi_id_pure : ap Behavior.rawSemi (Algebra.denote Term.identity) =
    Algebra.denote Term.identity :=
  (Hstar.TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inl rfl))

private theorem semi_top_pure : ap Behavior.rawSemi Top.top = Top.top :=
  (Hstar.TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))

private theorem pure_le' {a b : Completion}
    (h : ∀ x : Behavior, app a (embed x) ≤ app b (embed x)) : a ≤ b := by
  apply le_of_app_le
  intro x
  refine iSup_le fun u => iSup_le fun v => ?_
  exact (embed_app_le u.property (le_refl (embed v.val))).trans
    ((h v.val).trans (app_mono le_rfl v.property))

private theorem pure_eq' {a b : Completion}
    (h : ∀ x : Behavior, app a (embed x) = app b (embed x)) : a = b :=
  le_antisymm (pure_le' fun x => (h x).le) (pure_le' fun x => (h x).ge)

/-! ## General 3-variable localized Park induction -/

/-- General localized Park induction: if `h ∘ F ≤ h ∘ F ∘ h`, then any
`h`-post-fixed point `b` bounds `Y F` under `h`. -/
theorem guard_Y_le {h F b : Completion}
    (hloc : comp h F ≤ comp h (comp F h))
    (hb : app h (app F (app h b)) ≤ app h b) :
    app h (app Y F) ≤ app h b := by
  apply app_Y_le
  intro n
  induction n with
  | zero => exact app_mono le_rfl (embed_bot_le b)
  | succ n ih =>
    have h1 := app_mono hloc (le_refl (iter F n))
    rw [comp_apply, comp_apply, comp_apply] at h1
    exact h1.trans ((app_mono le_rfl (app_mono le_rfl ih)).trans hb)

/-- Exact localized Park induction when `h ∘ F ∘ h = h ∘ F`. -/
theorem guard_Y_le_of_local {h F b : Completion}
    (hloc : comp h (comp F h) = comp h F)
    (hb : app h (app F b) ≤ app h b) :
    app h (app Y F) ≤ app h b :=
  guard_Y_le hloc.ge (by
    have he := congrArg (fun u => app u b) hloc
    rw [comp_apply, comp_apply, comp_apply] at he
    rwa [he])

/-! ## Domain-filtered call relations on any `Testable` base -/

/-- A completed binary semiboolean relation representing `Rel : α → α → Prop`
(child first, parent second) on canonical values of `T`. -/
def RepresentsRel {α : Type} (T : Testable α) (Rel : α → α → Prop) (rel : Completion) : Prop :=
  ∀ b a : α, app (app rel (embed (T.encode b))) (embed (T.encode a)) =
    @ite _ (Rel b a) (Classical.propDecidable _) I BOT

/-- Pure combinator filtering call edges to canonical elements of `T`, parent first. -/
def relMask {α : Type} (T : Testable α) : Behavior :=
  lam3 (cst T.testOn ⋆ v0 ⋆ (cst T.testOn ⋆ v1 ⋆ (v2 ⋆ (cst T.cast ⋆ v1) ⋆ (cst T.cast ⋆ v0))))

/-- Domain-filtered call relation for `Restricted.op` and `Restricted.fix`. -/
def filterRel {α : Type} (T : Testable α) (rel : Completion) : Completion :=
  app (embed (relMask T)) rel

theorem filterRel_apply {α : Type} (T : Testable α) (rel : Completion) (y x : Behavior) :
    app (app (filterRel T rel) (embed y)) (embed x) =
      app (embed (ap T.testOn x))
        (app (embed (ap T.testOn y))
          (app (app rel (embed (ap T.cast y))) (embed (ap T.cast x)))) := by
  unfold filterRel
  approximate_completion
  unfold relMask
  beta

theorem filterRel_encode {α : Type} {T : Testable α} {Rel : α → α → Prop} {rel : Completion}
    (hrel : RepresentsRel T Rel rel) (b a : α) :
    app (app (filterRel T rel) (embed (T.encode b))) (embed (T.encode a)) =
      @ite _ (Rel b a) (Classical.propDecidable _) I BOT := by
  rw [filterRel_apply, testable_testOn_encode T a, testable_testOn_encode T b,
    testable_cast_encode T a, testable_cast_encode T b, identity_apply, identity_apply, hrel]

theorem filterRel_semi {α : Type} {T : Testable α} {Rel : α → α → Prop} {rel : Completion}
    (hrel : RepresentsRel T Rel rel) (y x : Behavior) :
    app SEMI (app (app (filterRel T rel) (embed y)) (embed x)) =
      app (app (filterRel T rel) (embed y)) (embed x) := by
  rw [filterRel_apply]
  rcases testable_cases T x with hbx | ⟨a, hvx, hcx⟩ | htx
  · rw [hbx, bot_apply, app_embed, semi_bot_pure]
  · rw [hvx, identity_apply, hcx]
    rcases testable_cases T y with hby | ⟨b, hvy, hcy⟩ | hty
    · rw [hby, bot_apply, app_embed, semi_bot_pure]
    · rw [hvy, identity_apply, hcy, hrel]
      split
      · rw [app_embed, semi_id_pure]
      · rw [app_embed, semi_bot_pure]
    · rw [hty, top_apply, app_embed, semi_top_pure]
  · rw [htx, top_apply, app_embed, semi_top_pure]

private theorem filterRel_table_code {α : Type} (T : Testable α) (rel f : Completion)
    {x : Behavior} {a : α}
    (hv : ap T.testOn x = Algebra.denote Term.identity) (hc : ap T.cast x = T.encode a) :
    table (filterRel T rel) f (embed x) = table (filterRel T rel) f (embed (T.encode a)) := by
  apply pure_eq'; intro y
  rw [table_apply, table_apply, filterRel_apply, filterRel_apply, hv, hc,
    testable_testOn_encode T a, testable_cast_encode T a]

/-- Moving a domain guard `H_d` into the step `s` preserves `Restricted.op`. -/
theorem guard_op_eq {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) (rel s f : Completion) :
    app (guardOp T.cast d) (app (op (filterRel T rel) s) f) =
      app (op (filterRel T rel) (app (guardOp T.cast d) s)) f := by
  apply pure_eq'; intro x
  rw [guardOp_apply, op_apply, op_apply, guardOp_apply]
  rcases testable_cases T x with hb | ⟨a, hv, hc⟩ | ht
  · rw [hd.bot x hb, bot_apply, bot_apply, bot_apply]
  · rw [hd.valid x a hv hc, hc]
    split
    next => rw [identity_apply, identity_apply, filterRel_table_code T rel f hv hc]
    next => rw [bot_apply, bot_apply, bot_apply]
  · rw [hd.top x ht, top_apply, top_apply, top_apply]

/-- Active edges of `filterRel T rel` on a valid parent land on valid children
related by `Rel`. -/
theorem filterRel_active_child {α : Type} {T : Testable α} {Rel : α → α → Prop} {rel s : Completion}
    (hrel : RepresentsRel T Rel rel) {x y : Behavior} {a : α}
    (hv : ap T.testOn x = Algebra.denote Term.identity) (hc : ap T.cast x = T.encode a)
    (he : Edge (filterRel T rel) s y x) :
    ∃ b : α, ap T.testOn y = Algebra.denote Term.identity ∧ ap T.cast y = T.encode b ∧ Rel b a := by
  have hr := he.2
  unfold Sensitive at hr
  rw [filterRel_apply, hv, identity_apply, hc] at hr
  rcases testable_cases T y with hby | ⟨b, hvy, hcy⟩ | hty
  · rw [hby, bot_apply, bot_apply, bot_apply] at hr; exact (hr rfl).elim
  · refine ⟨b, hvy, hcy, ?_⟩
    by_contra hnr
    rw [hvy, identity_apply, hcy, hrel, ite_eq_right hnr, bot_apply, bot_apply] at hr
    exact hr rfl
  · rw [hty, top_apply, top_apply, top_apply] at hr; exact (hr rfl).elim

/-- Restricting the step `s` by `H_d` makes `Edge (filterRel T rel) (H_d s)`
globally well-founded on all of `Behavior`, even when `Rel` is only partially
well-founded (`∀ a, P a → Acc Rel a`). -/
theorem wellFounded_guard_edge {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ a : α, P a → Acc Rel a) (s : Completion) :
    WellFounded (Edge (filterRel T rel) (app (guardOp T.cast d) s)) := by
  have hvalid : ∀ a : α, Acc Rel a →
      ∀ x : Behavior, ap T.testOn x = Algebra.denote Term.identity → ap T.cast x = T.encode a →
      Acc (Edge (filterRel T rel) (app (guardOp T.cast d) s)) x := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      intro x hv hc
      constructor; intro y hy
      obtain ⟨b, hvy, hcy, hba⟩ := filterRel_active_child hrel hv hc hy
      exact ih b hba y hvy hcy
  constructor; intro x
  rcases testable_cases T x with hb | ⟨a, hv, hc⟩ | ht
  · constructor; intro y hy
    have hs := hy.1
    unfold Sensitive at hs
    rw [guardOp_apply, hd.bot x hb, bot_apply, bot_apply, bot_apply] at hs
    exact (hs rfl).elim
  · by_cases hp : P a
    · exact hvalid a (hacc a hp) x hv hc
    · constructor; intro y hy
      have hs := hy.1
      unfold Sensitive at hs
      rw [guardOp_apply, hd.valid x a hv hc, ite_eq_right hp, bot_apply, bot_apply, bot_apply] at hs
      exact (hs rfl).elim
  · constructor; intro y hy
    have hs := hy.1
    unfold Sensitive at hs
    rw [guardOp_apply, hd.top x ht, top_apply, top_apply, top_apply] at hs
    exact (hs rfl).elim

/-! ## Localized `WFIX` rules under `H_d` -/

/-- Localized lower bound (Park induction, no accessibility premise):
`H_d (op r s (H_d b)) ≤ H_d b → fix r (H_d s) ≤ H_d b`. -/
theorem guard_fix_le {α : Type} {T : Testable α} {P : α → Prop} {d rel s b : Completion}
    (hd : Classifies T P d)
    (hb : app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) b)) ≤
      app (guardOp T.cast d) b) :
    fix (filterRel T rel) (app (guardOp T.cast d) s) ≤ app (guardOp T.cast d) b := by
  rw [guard_op_eq hd] at hb
  exact fix_le hb

/-- Localized upper bound (Noetherian induction):
`H_d a ≤ H_d (op r s (H_d a)) → H_d a ≤ fix r (H_d s)`. -/
theorem le_guard_fix {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s a : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (ha : app (guardOp T.cast d) a ≤
      app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) a))) :
    app (guardOp T.cast d) a ≤ fix (filterRel T rel) (app (guardOp T.cast d) s) := by
  rw [guard_op_eq hd] at ha
  exact le_fix (wellFounded_guard_edge hd hrel hacc s) ha

/-- Downward-closed monotonicity: on a `Rel`-downward-closed domain `P`, replacing
`a` by `H_d a` inside `op (filterRel T rel) s` can only increase the output on `H_d`
(since `y ≤ T.cast y = T.encode b`). -/
theorem guard_op_le_guard_op_guard {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s a : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hdown : ∀ x y : α, P x → Rel y x → P y) :
    app (guardOp T.cast d) (app (op (filterRel T rel) s) a) ≤
      app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) a)) := by
  rw [hd.guard_le_iff]
  intro x hx
  apply local_mono
  intro y hy
  obtain ⟨b, hvy, hcy, hbx⟩ := filterRel_active_child hrel (testable_testOn_encode T x)
    (testable_cast_encode T x) hy
  have hpb : P b := hdown x b hx hbx
  rw [guardOp_apply, hd.valid y b hvy hcy, ite_eq_left hpb, identity_apply, hcy]
  exact app_mono le_rfl ((embed_le_iff _ _).mpr ((T.isClosure.extensive y).trans_eq hcy))

/-- Localized upper bound without inner `H_d` on `a`, for downward-closed accessible domains
(in particular `P = Acc Rel`). -/
theorem le_guard_fix_raw {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s a : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (hdown : ∀ x y : α, P x → Rel y x → P y)
    (ha : app (guardOp T.cast d) a ≤ app (guardOp T.cast d) (app (op (filterRel T rel) s) a)) :
    app (guardOp T.cast d) a ≤ fix (filterRel T rel) (app (guardOp T.cast d) s) :=
  le_guard_fix hd hrel hacc (ha.trans (guard_op_le_guard_op_guard hd hrel hdown))

/-- Localized uniqueness of restricted recursion on an accessible domain. -/
theorem guard_fix_unique {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s a : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (ha : app (guardOp T.cast d) a =
      app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) a))) :
    app (guardOp T.cast d) a = fix (filterRel T rel) (app (guardOp T.cast d) s) :=
  le_antisymm (le_guard_fix hd hrel hacc ha.le) (guard_fix_le hd ha.ge)

/-- Restricting the unguarded fixed point lies below the guarded fixed point on
any downward-closed accessible domain. -/
theorem guard_fix_le_fix_guard {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (hdown : ∀ x y : α, P x → Rel y x → P y) :
    app (guardOp T.cast d) (fix (filterRel T rel) s) ≤
      fix (filterRel T rel) (app (guardOp T.cast d) s) := by
  apply le_guard_fix_raw hd hrel hacc hdown
  conv_lhs => rw [unfold_fix]

/-- Guarding the fixed point commutes with guarding the step when `op` is domain-local. -/
theorem guard_fix_eq_fix_guard {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (hdown : ∀ x y : α, P x → Rel y x → P y)
    (hloc : comp (guardOp T.cast d) (comp (op (filterRel T rel) s) (guardOp T.cast d)) =
      comp (guardOp T.cast d) (op (filterRel T rel) s)) :
    app (guardOp T.cast d) (fix (filterRel T rel) s) =
      fix (filterRel T rel) (app (guardOp T.cast d) s) := by
  refine le_antisymm (guard_fix_le_fix_guard hd hrel hacc hdown) (guard_fix_le hd ?_)
  have he := congrArg (fun u => app u (fix (filterRel T rel) s)) hloc
  rw [comp_apply, comp_apply, comp_apply] at he
  rw [he, ← unfold_fix]

/-- Factored comparison rule: comparing two arbitrary completed programs `a, b` on `H_d`
via a shared restricted recursion witness `s`. -/
theorem guard_compare_via_fix {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s a b : Completion} (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (ha : app (guardOp T.cast d) a ≤
      app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) a)))
    (hb : app (guardOp T.cast d) (app (op (filterRel T rel) s) (app (guardOp T.cast d) b)) ≤
      app (guardOp T.cast d) b) :
    app (guardOp T.cast d) a ≤ app (guardOp T.cast d) b :=
  (le_guard_fix hd hrel hacc ha).trans (guard_fix_le hd hb)

/-! ## Recovering `NatGuard.natGuard_induct` as a special case -/

/-- Predecessor relation `y ≺ x ↔ x = y + 1` on Scott numerals. -/
def natPredRel : Behavior := lam2 (v0 ⋆ cst ⊥ ⋆ (cst eqC ⋆ v1))

theorem natPredRel_apply (y x : Behavior) :
    ap (ap natPredRel y) x = ap (ap x ⊥) (ap eqC y) := by
  unfold natPredRel; beta

theorem representsRel_natPred :
    RepresentsRel Testable.nat (fun i n : ℕ => n = i + 1) (embed natPredRel) := by
  intro i n
  rw [app_embed, app_embed, natPredRel_apply]
  change embed (ap (ap (numeral n) ⊥) (ap eqC (numeral i))) = _
  rw [Reach.numeral_eq, Reach.numeral_eq]
  cases n with
  | zero =>
    rw [num, Behavior.k_apply, ite_eq_right (by omega)]
  | succ n =>
    rw [num, Behavior.inr_apply, eq_num]
    by_cases h : i = n
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem wf_natPred : WellFounded (fun i n : ℕ => n = i + 1) := by
  refine Subrelation.wf (r := (· < ·)) (fun {i n} h => by omega) wellFounded_lt

/-- Inner step `s t p ↦ s p (t p)`. -/
def natParaInner : Behavior := lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ v0))

/-- Paramorphism step `z s x t ↦ x z (λ p. s p (t p))` for Scott numerals. -/
def natParaStepProg : Behavior :=
  lam4 (v1 ⋆ v3 ⋆ (cst natParaInner ⋆ v2 ⋆ v0))

def natParaStep (z s : Completion) : Completion :=
  app (app (embed natParaStepProg) z) s

theorem natParaStep_zero (z s t : Completion) :
    app (app (natParaStep z s) K) t = z := by
  unfold natParaStep
  approximate_completion
  rename_i i
  have h (a b c : Behavior) :
      ap (ap (ap (ap natParaStepProg a) b) (Algebra.denote .k)) c = a := by
    have h1 : ap (ap (ap (ap natParaStepProg a) b) (Algebra.denote .k)) c =
        ap (ap (Algebra.denote .k) a) (ap (ap natParaInner b) c) := by
      unfold natParaStepProg; beta
    rw [h1, Behavior.k_apply]
  exact h _ _ _

theorem natParaStep_succ (z s t : Completion) (n : ℕ) :
    app (app (natParaStep z s) (embed (num (n + 1)))) t =
      app (app s (embed (num n))) (app t (embed (num n))) := by
  unfold natParaStep
  approximate_completion
  have h1 (a b x c : Behavior) :
      ap (ap (ap (ap natParaStepProg a) b) x) c =
        ap (ap x a) (ap (ap natParaInner b) c) := by
    unfold natParaStepProg; beta
  have h2 (b c p : Behavior) :
      ap (ap (ap natParaInner b) c) p = ap (ap b p) (ap c p) := by
    unfold natParaInner; beta
  rw [h1, num, Behavior.inr_apply, h2]

theorem op_natParaStep_zero (z s f : Completion) :
    app (app (op (filterRel Testable.nat (embed natPredRel)) (natParaStep z s)) f) K = z := by
  rw [op_apply, natParaStep_zero]

theorem op_natParaStep_succ (z s f : Completion) (n : ℕ) :
    app (app (op (filterRel Testable.nat (embed natPredRel)) (natParaStep z s)) f)
      (embed (num (n + 1))) = app (app s (embed (num n))) (app f (embed (num n))) := by
  rw [op_apply, natParaStep_succ, table_apply]
  have hr : app (app (filterRel Testable.nat (embed natPredRel)) (embed (num n)))
      (embed (num (n + 1))) = I := by
    have h := filterRel_encode representsRel_natPred n (n + 1)
    rw [ite_eq_left rfl] at h
    simpa only [Testable.nat, Reach.numeral_eq] using h
  rw [hr, identity_apply]

/-- `NatGuard.natGuard_induct` recovered as a direct corollary of localized `WFIX`
via `guard_compare_via_fix` on `natPredRel` and `natParaStep (app a K) s`. -/
theorem natGuard_induct_from_wfix {a b s : Completion}
    (hz : app a K ≤ app b K)
    (ha : app (embed natGuard) (comp a R) ≤ app (embed natGuard) (app (app S s) a))
    (hb : app (embed natGuard) (app (app S s) b) ≤ app (embed natGuard) (comp b R)) :
    app (embed natGuard) a ≤ app (embed natGuard) b := by
  rw [← guardOp_nat_testOn_eq_natGuard] at ha hb ⊢
  let hd := classifies_testOn Testable.nat
  let step := natParaStep (app a K) s
  apply guard_compare_via_fix hd representsRel_natPred (fun n _ => wf_natPred.apply n) (s := step)
  · rw [hd.guard_le_iff]
    intro n _
    change app a (embed (numeral n)) ≤
      app (app (op (filterRel Testable.nat (embed natPredRel)) step) _) (embed (numeral n))
    rw [Reach.numeral_eq]
    cases n with
    | zero =>
      change app a K ≤ app (app (op (filterRel Testable.nat (embed natPredRel)) step) _) K
      rw [op_natParaStep_zero]
    | succ n =>
      rw [op_natParaStep_succ]
      have hga : app (app (guardOp Testable.nat.cast (embed Testable.nat.testOn)) a)
          (embed (num n)) = app a (embed (num n)) := by
        have hg := hd.guard_apply_encode a (x := n) trivial
        simpa only [Testable.nat, Reach.numeral_eq] using hg
      rw [hga]
      have hha := (hd.guard_le_iff.mp ha) n trivial
      change app (comp a R) (embed (numeral n)) ≤ app (app (app S s) a) (embed (numeral n)) at hha
      rw [Reach.numeral_eq, comp_apply, subs_apply, app_embed] at hha
      exact hha
  · rw [hd.guard_le_iff]
    intro n _
    change app (app (op (filterRel Testable.nat (embed natPredRel)) step) _) (embed (numeral n)) ≤
      app b (embed (numeral n))
    rw [Reach.numeral_eq]
    cases n with
    | zero =>
      change app (app (op (filterRel Testable.nat (embed natPredRel)) step) _) K ≤ app b K
      rw [op_natParaStep_zero]
      exact hz
    | succ n =>
      rw [op_natParaStep_succ]
      have hgb : app (app (guardOp Testable.nat.cast (embed Testable.nat.testOn)) b)
          (embed (num n)) = app b (embed (num n)) := by
        have hg := hd.guard_apply_encode b (x := n) trivial
        simpa only [Testable.nat, Reach.numeral_eq] using hg
      rw [hgb]
      have hhb := (hd.guard_le_iff.mp hb) n trivial
      change app (app (app S s) b) (embed (numeral n)) ≤ app (comp b R) (embed (numeral n)) at hhb
      rw [Reach.numeral_eq, comp_apply, subs_apply, app_embed] at hhb
      exact hhb

/-! ## Observer commutation and `WFIX` fusion -/

/-- In `Completion`, fixed points of `SEMI` are precisely `BOT`, `I`, and `TOP`. -/
theorem completed_semi_fixed_iff {z : Completion} :
    app SEMI z = z ↔ z = BOT ∨ z = I ∨ z = TOP := by
  constructor
  · intro hz
    by_cases htop : ∃ b : Below z, ap Behavior.rawSemi b.val = Top.top
    · obtain ⟨b, hb⟩ := htop
      right; right
      refine le_antisymm (le_embed_top z) ?_
      rw [← hz]
      exact (congrArg embed hb).symm.trans_le (embed_app_le le_rfl b.property)
    · push Not at htop
      by_cases hid : ∃ b : Below z, ap Behavior.rawSemi b.val = Algebra.denote Term.identity
      · obtain ⟨b, hb⟩ := hid
        right; left
        refine le_antisymm ?_ ?_
        · rw [← hz, app_right]
          refine iSup_le fun c => ?_
          rcases Hstar.TestingLogic.isSemi_rawSemi c.val with hc | hc | hc
          · rw [hc]; exact embed_bot_le _
          · rw [hc]
          · exact (htop c hc).elim
        · rw [← hz]
          exact (congrArg embed hb).symm.trans_le (embed_app_le le_rfl b.property)
      · push Not at hid
        left
        refine le_antisymm ?_ (embed_bot_le _)
        rw [← hz, app_right]
        refine iSup_le fun c => ?_
        rcases Hstar.TestingLogic.isSemi_rawSemi c.val with hc | hc | hc
        · rw [hc]
        · exact (hid c hc).elim
        · exact (htop c hc).elim
  · rintro (rfl | rfl | rfl)
    · rw [app_embed, semi_bot_pure]
    · rw [app_embed, semi_id_pure]
    · rw [app_embed, semi_top_pure]

/-- Any strict `TOP`-preserving observer `h` commutes with `Restricted.table`
whenever `r y x` is `SEMI`-valued for every pure `y`. -/
theorem observer_commute_table {h r a : Completion} {x : Behavior}
    (hbot : app h BOT = BOT) (htop : app h TOP = TOP)
    (hsemi : ∀ y : Behavior,
      app SEMI (app (app r (embed y)) (embed x)) = app (app r (embed y)) (embed x)) :
    comp h (table r a (embed x)) = table r (comp h a) (embed x) := by
  apply pure_eq'; intro y
  rw [comp_apply, table_apply, table_apply, comp_apply]
  rcases completed_semi_fixed_iff.mp (hsemi y) with hb | hi | ht
  · rw [hb, bot_apply, hbot, bot_apply]
  · rw [hi, identity_apply, identity_apply]
  · rw [ht, top_apply, htop, top_apply]

/-- Upper half of `WFIX` fusion via observer commutation. -/
theorem guard_fix_fusion_le {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s s' h : Completion}
    (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (hdown : ∀ x y : α, P x → Rel y x → P y)
    (hbot : app h BOT = BOT) (htop : app h TOP = TOP)
    (hstep : ∀ (x : α) (t : Completion), P x →
      app h (app (app s (embed (T.encode x))) t) ≤
        app (app s' (embed (T.encode x))) (comp h t)) :
    app (guardOp T.cast d) (comp h (fix (filterRel T rel) (app (guardOp T.cast d) s))) ≤
      fix (filterRel T rel) (app (guardOp T.cast d) s') := by
  apply le_guard_fix_raw hd hrel hacc hdown
  rw [hd.guard_le_iff]
  intro x hx
  rw [comp_apply]
  conv_lhs => rw [unfold_fix]
  rw [op_apply, op_apply, hd.guard_apply_encode s hx]
  refine (hstep x _ hx).trans ?_
  rw [observer_commute_table hbot htop (fun y => filterRel_semi hrel y (T.encode x))]

/-- Lower half of `WFIX` fusion via observer commutation (requires `op` locality for `s'`). -/
theorem guard_fix_fusion_ge {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s s' h : Completion}
    (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hbot : app h BOT = BOT) (htop : app h TOP = TOP)
    (hloc : comp (guardOp T.cast d) (comp (op (filterRel T rel) s') (guardOp T.cast d)) =
      comp (guardOp T.cast d) (op (filterRel T rel) s'))
    (hstep : ∀ (x : α) (t : Completion), P x →
      app (app s' (embed (T.encode x))) (comp h t) ≤
        app h (app (app s (embed (T.encode x))) t)) :
    fix (filterRel T rel) (app (guardOp T.cast d) s') ≤
      app (guardOp T.cast d) (comp h (fix (filterRel T rel) (app (guardOp T.cast d) s))) := by
  apply guard_fix_le hd
  have he := congrArg (fun u => app u (comp h (fix (filterRel T rel) (app (guardOp T.cast d) s)))) hloc
  rw [comp_apply, comp_apply, comp_apply] at he
  rw [he, hd.guard_le_iff]
  intro x hx
  rw [op_apply, comp_apply]
  conv_rhs => rw [unfold_fix]
  rw [op_apply, hd.guard_apply_encode s hx,
    ← observer_commute_table hbot htop (fun y => filterRel_semi hrel y (T.encode x))]
  exact hstep x _ hx

/-- Exact `WFIX` fusion: `H_d (h ∘ fix r (H_d s)) = fix r (H_d s')`. -/
theorem guard_fix_fusion_eq {α : Type} {T : Testable α} {P : α → Prop} {Rel : α → α → Prop}
    {d rel s s' h : Completion}
    (hd : Classifies T P d) (hrel : RepresentsRel T Rel rel)
    (hacc : ∀ x : α, P x → Acc Rel x)
    (hdown : ∀ x y : α, P x → Rel y x → P y)
    (hbot : app h BOT = BOT) (htop : app h TOP = TOP)
    (hloc : comp (guardOp T.cast d) (comp (op (filterRel T rel) s') (guardOp T.cast d)) =
      comp (guardOp T.cast d) (op (filterRel T rel) s'))
    (hstep : ∀ (x : α) (t : Completion), P x →
      app h (app (app s (embed (T.encode x))) t) =
        app (app s' (embed (T.encode x))) (comp h t)) :
    app (guardOp T.cast d) (comp h (fix (filterRel T rel) (app (guardOp T.cast d) s))) =
      fix (filterRel T rel) (app (guardOp T.cast d) s') :=
  le_antisymm
    (guard_fix_fusion_le hd hrel hacc hdown hbot htop (fun x t hx => (hstep x t hx).le))
    (guard_fix_fusion_ge hd hrel hbot htop hloc (fun x t hx => (hstep x t hx).ge))

/-! ## Relation combinators: TC, Pullback, Disjoint Sum, Product, Lexicographic Product -/

/-- Transitive closure preserves accessibility pointwise. -/
theorem acc_transGen_iff {α : Type} {Rel : α → α → Prop} {a : α} :
    Acc (Relation.TransGen Rel) a ↔ Acc Rel a := by
  constructor
  · intro h
    induction h with
    | intro x _ ih => exact Acc.intro x fun y hy => ih y (.single hy)
  · intro h
    induction h with
    | intro x _ ih =>
      refine Acc.intro x fun y hy => ?_
      cases hy with
      | single h => exact ih y h
      | tail hxy hyx =>
        have hax := ih _ hyx
        exact hax.inv hxy

/-- Pure pullback combinator for relations along a measure `m`. -/
def pullbackRel : Behavior :=
  lam4 (v3 ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))

theorem pullbackRel_apply (rel m y x : Completion) :
    app (app (app (app (embed pullbackRel) rel) m) y) x =
      app (app rel (app m y)) (app m x) := by
  approximate_completion
  unfold pullbackRel; beta

theorem representsRel_pullback {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {Rel : β → β → Prop} {rel m : Completion} {φ : α → β}
    (hrel : RepresentsRel T₂ Rel rel)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    RepresentsRel T₁ (InvImage Rel φ) (app (app (embed pullbackRel) rel) m) := by
  intro b a
  rw [pullbackRel_apply, hm b, hm a, hrel]
  rfl

/-- Pullback of a classification along a measure `m`. -/
def pullbackClass {α : Type} (T₁ : Testable α) (m d : Completion) : Completion :=
  app (app (embed (lam3 (cst T₁.testOn ⋆ v0 ⋆ (v1 ⋆ (v2 ⋆ (cst T₁.cast ⋆ v0)))))) m) d

theorem pullbackClass_apply {α : Type} (T₁ : Testable α) (m d : Completion) (x : Behavior) :
    app (pullbackClass T₁ m d) (embed x) =
      app (embed (ap T₁.testOn x)) (app d (app m (embed (ap T₁.cast x)))) := by
  unfold pullbackClass; approximate_completion; beta

theorem classifies_pullback {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {P : β → Prop} {d m : Completion} {φ : α → β}
    (hd : Classifies T₂ P d)
    (hm : ∀ a : α, app m (embed (T₁.encode a)) = embed (T₂.encode (φ a))) :
    Classifies T₁ (fun a => P (φ a)) (pullbackClass T₁ m d) where
  bot x hx := by rw [pullbackClass_apply, hx, bot_apply]
  valid x a hv hc := by
    rw [pullbackClass_apply, hv, hc, identity_apply, hm a, hd.encode (φ a)]
  top x hx := by rw [pullbackClass_apply, hx, top_apply]

/-- Disjoint sum of two relations on `α ⊕ β`. -/
def sumRel {α β : Type} (R₁ : α → α → Prop) (R₂ : β → β → Prop) : (α ⊕ β) → (α ⊕ β) → Prop
  | .inl a', .inl a => R₁ a' a
  | .inr b', .inr b => R₂ b' b
  | _, _ => False

def sumRelL : Behavior :=
  lam3 (v1 ⋆ (v2 ⋆ v0) ⋆ (cst (Algebra.denote .k) ⋆ cst ⊥))

def sumRelR : Behavior :=
  lam3 (v1 ⋆ (cst (Algebra.denote .k) ⋆ cst ⊥) ⋆ (v2 ⋆ v0))

/-- Disjoint sum combinator on relations `(r₁, r₂, y, x)`. -/
def sumRelProg : Behavior :=
  lam4 (v1 ⋆ (cst sumRelL ⋆ v3 ⋆ v0) ⋆ (cst sumRelR ⋆ v2 ⋆ v0))

theorem representsRel_sum {α β : Type} {T₁ : Testable α} {T₂ : Testable β}
    {R₁ : α → α → Prop} {R₂ : β → β → Prop} {r₁ r₂ : Completion}
    (h₁ : RepresentsRel T₁ R₁ r₁) (h₂ : RepresentsRel T₂ R₂ r₂) :
    RepresentsRel (Testable.sum T₁ T₂) (sumRel R₁ R₂)
      (app (app (embed sumRelProg) r₁) r₂) := by
  have happ (a b : Completion) (y x : Behavior) :
      app (app (app (app (embed sumRelProg) a) b) (embed y)) (embed x) =
        app (app (embed y) (app (app (embed sumRelL) a) (embed x)))
          (app (app (embed sumRelR) b) (embed x)) := by
    approximate_completion; unfold sumRelProg; beta
  have hL (a : Completion) (x u : Behavior) :
      app (app (app (embed sumRelL) a) (embed x)) (embed u) =
        app (app (embed x) (app a (embed u))) (app K BOT) := by
    approximate_completion; unfold sumRelL; beta
  have hR (b : Completion) (x v : Behavior) :
      app (app (app (embed sumRelR) b) (embed x)) (embed v) =
        app (app (embed x) (app K BOT)) (app b (embed v)) := by
    approximate_completion; unfold sumRelR; beta
  intro y x
  cases y with
  | inl a' =>
    cases x with
    | inl a =>
      change app (app (app (app (embed sumRelProg) r₁) r₂)
        (embed (Behavior.inl (T₁.encode a')))) (embed (Behavior.inl (T₁.encode a))) = _
      rw [happ]
      have hinl1 : app (app (embed (Behavior.inl (T₁.encode a')))
          (app (app (embed sumRelL) r₁) (embed (Behavior.inl (T₁.encode a)))))
          (app (app (embed sumRelR) r₂) (embed (Behavior.inl (T₁.encode a)))) =
          app (app (app (embed sumRelL) r₁) (embed (Behavior.inl (T₁.encode a))))
            (embed (T₁.encode a')) := by
        approximate_completion; exact Behavior.inl_apply _ _ _
      rw [hinl1, hL]
      have hinl2 : app (app (embed (Behavior.inl (T₁.encode a))) (app r₁ (embed (T₁.encode a'))))
          (app K BOT) = app (app r₁ (embed (T₁.encode a'))) (embed (T₁.encode a)) := by
        approximate_completion; exact Behavior.inl_apply _ _ _
      rw [hinl2, h₁]; rfl
    | inr b =>
      change app (app (app (app (embed sumRelProg) r₁) r₂)
        (embed (Behavior.inl (T₁.encode a')))) (embed (Behavior.inr (T₂.encode b))) = _
      rw [happ]
      have hinl1 : app (app (embed (Behavior.inl (T₁.encode a')))
          (app (app (embed sumRelL) r₁) (embed (Behavior.inr (T₂.encode b)))))
          (app (app (embed sumRelR) r₂) (embed (Behavior.inr (T₂.encode b)))) =
          app (app (app (embed sumRelL) r₁) (embed (Behavior.inr (T₂.encode b))))
            (embed (T₁.encode a')) := by
        approximate_completion; exact Behavior.inl_apply _ _ _
      rw [hinl1, hL]
      have hinr2 : app (app (embed (Behavior.inr (T₂.encode b))) (app r₁ (embed (T₁.encode a'))))
          (app K BOT) = app (app K BOT) (embed (T₂.encode b)) := by
        approximate_completion; exact Behavior.inr_apply _ _ _
      rw [hinr2, k_apply]; simp [sumRel]
  | inr b' =>
    cases x with
    | inl a =>
      change app (app (app (app (embed sumRelProg) r₁) r₂)
        (embed (Behavior.inr (T₂.encode b')))) (embed (Behavior.inl (T₁.encode a))) = _
      rw [happ]
      have hinr1 : app (app (embed (Behavior.inr (T₂.encode b')))
          (app (app (embed sumRelL) r₁) (embed (Behavior.inl (T₁.encode a)))))
          (app (app (embed sumRelR) r₂) (embed (Behavior.inl (T₁.encode a)))) =
          app (app (app (embed sumRelR) r₂) (embed (Behavior.inl (T₁.encode a))))
            (embed (T₂.encode b')) := by
        approximate_completion; exact Behavior.inr_apply _ _ _
      rw [hinr1, hR]
      have hinl2 : app (app (embed (Behavior.inl (T₁.encode a))) (app K BOT))
          (app r₂ (embed (T₂.encode b'))) = app (app K BOT) (embed (T₁.encode a)) := by
        approximate_completion; exact Behavior.inl_apply _ _ _
      rw [hinl2, k_apply]; simp [sumRel]
    | inr b =>
      change app (app (app (app (embed sumRelProg) r₁) r₂)
        (embed (Behavior.inr (T₂.encode b')))) (embed (Behavior.inr (T₂.encode b))) = _
      rw [happ]
      have hinr1 : app (app (embed (Behavior.inr (T₂.encode b')))
          (app (app (embed sumRelL) r₁) (embed (Behavior.inr (T₂.encode b)))))
          (app (app (embed sumRelR) r₂) (embed (Behavior.inr (T₂.encode b)))) =
          app (app (app (embed sumRelR) r₂) (embed (Behavior.inr (T₂.encode b))))
            (embed (T₂.encode b')) := by
        approximate_completion; exact Behavior.inr_apply _ _ _
      rw [hinr1, hR]
      have hinr2 : app (app (embed (Behavior.inr (T₂.encode b))) (app K BOT))
          (app r₂ (embed (T₂.encode b'))) = app (app r₂ (embed (T₂.encode b'))) (embed (T₂.encode b)) := by
        approximate_completion; exact Behavior.inr_apply _ _ _
      rw [hinr2, h₂]; rfl

theorem acc_sumRel_inl {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop} {a : α} :
    Acc (sumRel R₁ R₂) (Sum.inl a) ↔ Acc R₁ a := by
  constructor
  · intro h
    generalize hx : (Sum.inl a : α ⊕ β) = x at h
    induction h generalizing a with
    | intro x _ ih =>
      subst hx
      exact Acc.intro a fun a' ha' => ih (Sum.inl a') ha' rfl
  · intro h
    induction h with
    | intro a _ ih =>
      refine Acc.intro (Sum.inl a) fun y hy => ?_
      cases y with
      | inl a' => exact ih a' hy
      | inr _ => exact hy.elim

theorem acc_sumRel_inr {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop} {b : β} :
    Acc (sumRel R₁ R₂) (Sum.inr b) ↔ Acc R₂ b := by
  constructor
  · intro h
    generalize hx : (Sum.inr b : α ⊕ β) = x at h
    induction h generalizing b with
    | intro x _ ih =>
      subst hx
      exact Acc.intro b fun b' hb' => ih (Sum.inr b') hb' rfl
  · intro h
    induction h with
    | intro b _ ih =>
      refine Acc.intro (Sum.inr b) fun y hy => ?_
      cases y with
      | inl _ => exact hy.elim
      | inr b' => exact ih b' hy

/-- Independent product relation on `α × β` (avoids cross-cycles; pullback along
the diagonal yields exact intersection `Acc R₁ a ∧ Acc R₂ a`). -/
def prodRel {α β : Type} (R₁ : α → α → Prop) (R₂ : β → β → Prop) : (α × β) → (α × β) → Prop :=
  fun p q => (R₁ p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ R₂ p.2 q.2)

theorem acc_prodRel_iff {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop} {a : α} {b : β} :
    Acc (prodRel R₁ R₂) (a, b) ↔ Acc R₁ a ∧ Acc R₂ b := by
  constructor
  · intro h
    generalize hp : (a, b) = p at h
    induction h generalizing a b with
    | intro p _ ih =>
      subst hp
      refine ⟨Acc.intro a fun a' ha' => (ih (a', b) (.inl ⟨ha', rfl⟩) rfl).1,
        Acc.intro b fun b' hb' => (ih (a, b') (.inr ⟨rfl, hb'⟩) rfl).2⟩
  · rintro ⟨ha, hb⟩
    induction ha generalizing b with
    | intro a _ iha =>
      induction hb with
      | intro b hb ihb =>
        refine Acc.intro (a, b) fun ⟨a', b'⟩ hp => ?_
        rcases hp with ⟨ha', hbeq⟩ | ⟨haeq, hb'⟩
        · cases hbeq; exact iha a' ha' (Acc.intro b hb)
        · cases haeq; exact ihb b' hb'

/-- Lexicographic product relation on `α × β`. -/
def lexRel {α β : Type} (R₁ : α → α → Prop) (R₂ : β → β → Prop) : (α × β) → (α × β) → Prop :=
  fun p q => R₁ p.1 q.1 ∨ (p.1 = q.1 ∧ R₂ p.2 q.2)

theorem acc_lexRel {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₂ : WellFounded R₂) {a : α} (ha : Acc R₁ a) (b : β) :
    Acc (lexRel R₁ R₂) (a, b) := by
  induction ha generalizing b with
  | intro a _ iha =>
    induction h₂.apply b with
    | intro b _ ihb =>
      refine Acc.intro (a, b) fun ⟨a', b'⟩ hp => ?_
      rcases hp with ha' | ⟨rfl, hb'⟩
      · exact iha a' ha' b'
      · exact ihb b' hb'

theorem wf_lexRel {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₁ : WellFounded R₁) (h₂ : WellFounded R₂) : WellFounded (lexRel R₁ R₂) :=
  ⟨fun ⟨a, b⟩ => acc_lexRel h₂ (h₁.apply a) b⟩

/-- Pure SKJ combinator forming the lexicographic product of two semiboolean
relations over a discrete first coordinate `eq₁`. -/
def lexRelProg (eq₁ : Behavior) : Behavior :=
  lam4 (cst (Algebra.denote .j) ⋆
    (v3 ⋆ (v1 ⋆ cst (Algebra.denote .k)) ⋆ (v0 ⋆ cst (Algebra.denote .k))) ⋆
    (cst eq₁ ⋆ (v1 ⋆ cst (Algebra.denote .k)) ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
      (v2 ⋆ (v1 ⋆ cst Behavior.falseSelector) ⋆ (v0 ⋆ cst Behavior.falseSelector))))

theorem representsRel_lex {α β : Type} (T₁ : DiscreteTestable α) (T₂ : Testable β)
    {R₁ : α → α → Prop} {R₂ : β → β → Prop} {r₁ r₂ : Completion}
    (h₁ : RepresentsRel T₁.toTestable R₁ r₁) (h₂ : RepresentsRel T₂ R₂ r₂) :
    RepresentsRel (Testable.prod T₁.toTestable T₂) (lexRel R₁ R₂)
      (app (app (embed (lexRelProg T₁.eq)) r₁) r₂) := by
  have happ (a b : Completion) (p q : Behavior) :
      app (app (app (app (embed (lexRelProg T₁.eq)) a) b) (embed p)) (embed q) =
        app (app a (embed (ap p (Algebra.denote .k)))) (embed (ap q (Algebra.denote .k))) ⊔
        app (embed (ap (ap T₁.eq (ap p (Algebra.denote .k))) (ap q (Algebra.denote .k))))
          (app (app b (embed (ap p Behavior.falseSelector))) (embed (ap q Behavior.falseSelector))) := by
    approximate_completion
    unfold lexRelProg; beta
  intro ⟨a', b'⟩ ⟨a, b⟩
  change app (app (app (app (embed (lexRelProg T₁.eq)) r₁) r₂)
    (embed (Algebra.pair (T₁.encode a') (T₂.encode b'))))
    (embed (Algebra.pair (T₁.encode a) (T₂.encode b))) = _
  rw [happ, Behavior.pair_k_apply, Behavior.pair_k_apply, Behavior.pair_false_apply,
    Behavior.pair_false_apply, h₁, h₂, T₁.eq_encode]
  unfold lexRel; dsimp only
  by_cases hr1 : R₁ a' a
  · rw [ite_eq_left hr1]
    by_cases heq : a' = a
    · rw [ite_eq_left heq, identity_apply]
      by_cases hr2 : R₂ b' b
      · rw [ite_eq_left hr2, sup_idem, ite_eq_left (Or.inl hr1)]
      · rw [ite_eq_right hr2, sup_eq_left.mpr (embed_bot_le _), ite_eq_left (Or.inl hr1)]
    · rw [ite_eq_right heq, bot_apply, sup_eq_left.mpr (embed_bot_le _), ite_eq_left (Or.inl hr1)]
  · rw [ite_eq_right hr1, sup_eq_right.mpr (embed_bot_le _)]
    by_cases heq : a' = a
    · rw [ite_eq_left heq, identity_apply]
      by_cases hr2 : R₂ b' b
      · rw [ite_eq_left hr2, ite_eq_left (Or.inr ⟨heq, hr2⟩)]
      · rw [ite_eq_right hr2, ite_eq_right (fun hc => hc.elim hr1 (fun h => hr2 h.2))]
    · rw [ite_eq_right heq, bot_apply, ite_eq_right (fun hc => hc.elim hr1 (fun h => heq h.1))]

/-! ## Benchmark: Ackermann totality and uniqueness via lexicographic `WFIX` -/

/-- Mathematical Ackermann function on `ℕ × ℕ`. -/
def ackNat : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ackNat m 1
  | m + 1, n + 1 => ackNat m (ackNat (m + 1) n)

def ackStepSS : Behavior :=
  lam3 (v1 ⋆ (cst (Algebra.denote .pair) ⋆ v2 ⋆
    (v1 ⋆ (cst (Algebra.denote .pair) ⋆ (cst (Algebra.denote .inr) ⋆ v2) ⋆ v0))))

def ackStepS : Behavior :=
  lam3 (v2 ⋆ cst Behavior.falseSelector ⋆
    (v1 ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ cst (num 1))) ⋆
    (cst ackStepSS ⋆ v0 ⋆ v1))

/-- Pure SKJ step combinator for Ackermann on Scott numeral pairs:
- `(0, n) ↦ INR n`
- `(m + 1, 0) ↦ t (PAIR m (num 1))`
- `(m + 1, n + 1) ↦ t (PAIR m (t (PAIR (INR m) n)))`. -/
def ackStep : Behavior :=
  lam2 (v1 ⋆ cst (Algebra.denote .k) ⋆
    (cst (Algebra.denote .inr) ⋆ (v1 ⋆ cst Behavior.falseSelector)) ⋆
    (cst ackStepS ⋆ v1 ⋆ v0))

theorem ackStep_zero (t : Completion) (n : ℕ) :
    app (app (embed ackStep) (embed (Algebra.pair (num 0) (num n)))) t =
      embed (num (n + 1)) := by
  approximate_completion
  have h (p u : Behavior) :
      ap (ap ackStep p) u =
        ap (ap (ap p (Algebra.denote .k)) (Behavior.inr (ap p Behavior.falseSelector)))
          (ap (ap ackStepS p) u) := by
    unfold ackStep; beta
  rw [h, Behavior.pair_k_apply, Behavior.pair_false_apply, num, Behavior.k_apply]; rfl

theorem ackStep_succ_zero (t : Completion) (m : ℕ) :
    app (app (embed ackStep) (embed (Algebra.pair (num (m + 1)) (num 0)))) t =
      app t (embed (Algebra.pair (num m) (num 1))) := by
  approximate_completion
  have h1 (p u : Behavior) :
      ap (ap ackStep p) u =
        ap (ap (ap p (Algebra.denote .k)) (Behavior.inr (ap p Behavior.falseSelector)))
          (ap (ap ackStepS p) u) := by
    unfold ackStep; beta
  have h2 (p u m' : Behavior) :
      ap (ap (ap ackStepS p) u) m' =
        ap (ap (ap p Behavior.falseSelector) (ap u (Algebra.pair m' (num 1))))
          (ap (ap ackStepSS m') u) := by
    unfold ackStepS; beta
  rw [h1, Behavior.pair_k_apply, show num (m + 1) = Behavior.inr (num m) from rfl,
    Behavior.inr_apply, h2, Behavior.pair_false_apply,
    show num 0 = Algebra.denote .k from rfl, Behavior.k_apply]

theorem ackStep_succ_succ (t : Completion) (m n : ℕ) :
    app (app (embed ackStep) (embed (Algebra.pair (num (m + 1)) (num (n + 1))))) t =
      app t (pair (embed (num m)) (app t (embed (Algebra.pair (num (m + 1)) (num n))))) := by
  unfold pair
  approximate_completion
  have h1 (p u : Behavior) :
      ap (ap ackStep p) u =
        ap (ap (ap p (Algebra.denote .k)) (Behavior.inr (ap p Behavior.falseSelector)))
          (ap (ap ackStepS p) u) := by
    unfold ackStep; beta
  have h2 (p u m' : Behavior) :
      ap (ap (ap ackStepS p) u) m' =
        ap (ap (ap p Behavior.falseSelector) (ap u (Algebra.pair m' (num 1))))
          (ap (ap ackStepSS m') u) := by
    unfold ackStepS; beta
  have h3 (m' u n' : Behavior) :
      ap (ap (ap ackStepSS m') u) n' =
        ap u (Algebra.pair m' (ap u (Algebra.pair (Behavior.inr m') n'))) := by
    unfold ackStepSS; beta
  rw [h1, Behavior.pair_k_apply, show num (m + 1) = Behavior.inr (num m) from rfl,
    Behavior.inr_apply, h2, Behavior.pair_false_apply,
    show num (n + 1) = Behavior.inr (num n) from rfl, Behavior.inr_apply, h3]
  rfl

/-- Lexicographic predecessor filter on `Nat × Nat`. -/
def natLexFilter : Completion :=
  filterRel (Testable.prod Testable.nat Testable.nat)
    (app (app (embed (lexRelProg eqC)) (embed natPredRel)) (embed natPredRel))

/-- Pure SKJ Ackermann implementation via restricted recursion on `natLexFilter`. -/
def ackFix : Completion :=
  fix natLexFilter
    (app (guardOp (Testable.prod Testable.nat Testable.nat).cast
      (embed (Testable.prod Testable.nat Testable.nat).testOn)) (embed ackStep))

theorem representsRel_natLex :
    RepresentsRel (Testable.prod Testable.nat Testable.nat)
      (lexRel (fun i n : ℕ => n = i + 1) (fun i n : ℕ => n = i + 1))
      (app (app (embed (lexRelProg eqC)) (embed natPredRel)) (embed natPredRel)) :=
  representsRel_lex DiscreteTestable.nat Testable.nat representsRel_natPred representsRel_natPred

/-- Ackermann totality: `ackFix` evaluates exactly to `num (ackNat m n)` on every
pair of Scott numerals `(num m, num n)`. -/
theorem ackFix_total (m n : ℕ) :
    app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num (ackNat m n)) := by
  have hd := classifies_testOn (Testable.prod Testable.nat Testable.nat)
  have hpair (a b : ℕ) :
      (Testable.prod Testable.nat Testable.nat).encode (a, b) = Algebra.pair (num a) (num b) := by
    change Algebra.pair (numeral a) (numeral b) = Algebra.pair (num a) (num b)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  have hrel_step (a' b' a b : ℕ)
      (h : lexRel (fun i n : ℕ => n = i + 1) (fun i n : ℕ => n = i + 1) (a', b') (a, b)) :
      app (app natLexFilter (embed (Algebra.pair (num a') (num b'))))
        (embed (Algebra.pair (num a) (num b))) = I := by
    have hr := filterRel_encode representsRel_natLex (a', b') (a, b)
    rw [ite_eq_left h, hpair, hpair] at hr
    exact hr
  have hacc := (wf_lexRel wf_natPred wf_natPred).apply (m, n)
  generalize hp : (m, n) = p at hacc
  induction hacc generalizing m n with
  | intro p _ ih =>
    subst hp
    have hunf : app ackFix (embed (Algebra.pair (num m) (num n))) =
        app (app (embed ackStep) (embed (Algebra.pair (num m) (num n))))
          (table natLexFilter ackFix (embed (Algebra.pair (num m) (num n)))) := by
      unfold ackFix
      conv_lhs => rw [unfold_fix]
      rw [op_apply]
      have hg := hd.guard_apply_encode (embed ackStep) (x := (m, n)) trivial
      rw [hpair] at hg
      rw [hg]
    rw [hunf]
    cases m with
    | zero =>
      rw [ackStep_zero, ackNat]
    | succ m =>
      cases n with
      | zero =>
        rw [ackStep_succ_zero, table_apply, hrel_step m 1 (m + 1) 0 (.inl rfl),
          identity_apply, ackNat]
        exact ih (m, 1) (.inl rfl) m 1 rfl
      | succ n =>
        rw [ackStep_succ_succ]
        have hinner : app (table natLexFilter ackFix
            (embed (Algebra.pair (num (m + 1)) (num (n + 1)))))
            (embed (Algebra.pair (num (m + 1)) (num n))) =
            embed (num (ackNat (m + 1) n)) := by
          rw [table_apply, hrel_step (m + 1) n (m + 1) (n + 1) (.inr ⟨rfl, rfl⟩),
            identity_apply]
          exact ih (m + 1, n) (.inr ⟨rfl, rfl⟩) (m + 1) n rfl
        rw [hinner]
        have hp' : pair (embed (num m)) (embed (num (ackNat (m + 1) n))) =
            embed (Algebra.pair (num m) (num (ackNat (m + 1) n))) := by
          rw [pair, app_embed, app_embed]; rfl
        rw [hp', table_apply, hrel_step m (ackNat (m + 1) n) (m + 1) (n + 1) (.inl rfl),
          identity_apply, ackNat]
        exact ih (m, ackNat (m + 1) n) (.inl rfl) m (ackNat (m + 1) n) rfl

/-- Ackermann uniqueness: any arbitrary completed `a` satisfying the guarded
Ackermann recursion equation agrees with `ackFix` on all `Nat × Nat`. -/
theorem ackFix_unique {a : Completion}
    (h : app (guardOp (Testable.prod Testable.nat Testable.nat).cast
          (embed (Testable.prod Testable.nat Testable.nat).testOn)) a =
        app (guardOp (Testable.prod Testable.nat Testable.nat).cast
          (embed (Testable.prod Testable.nat Testable.nat).testOn))
          (app (op natLexFilter (embed ackStep))
            (app (guardOp (Testable.prod Testable.nat Testable.nat).cast
              (embed (Testable.prod Testable.nat Testable.nat).testOn)) a))) :
    app (guardOp (Testable.prod Testable.nat Testable.nat).cast
      (embed (Testable.prod Testable.nat Testable.nat).testOn)) a = ackFix :=
  guard_fix_unique (classifies_testOn _) representsRel_natLex
    (fun p _ => (wf_lexRel wf_natPred wf_natPred).apply p) h

end Hstar.Observation.Completion
