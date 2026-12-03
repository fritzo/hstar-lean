module

public import Hstar.A.Applications
import Hstar.StrictPairCompleteness

/-!
# The self-marked chain does not denote A (AS7)

The candidate

```text
T = Y λa. ⟨I, I⟩ ⊔ a (λr s. ⟨λu. r (u TOP) K ⊔ r (u (s ⊥)) (K r), λx y. s ⟨x, y⟩⟩)
```

checks each widened field with the pair being widened as its own marker,
instead of a fresh pair drawn from `a`. Its unfoldings are the finite joins
of one chain of exact pairs `(r_n, s_n)`, with `s_n = ASimpleIdentity.idSec n`.
The chain is sound, so `T ⊑ A`, but the inclusion is strict.

The callback `f r s = r (λz. s ⊥ (s ⊥ ⊥ ⊔ z)) ⊥ ⊥` separates them. Since
`s_{n+1} ⊥ ⊥ = s_n ⟨⊥, ⊥⟩` is a section of the same width as the marker
`s_n ⊥`, the self-marked check decodes the non-forwarding field instead of
rejecting it, and `r_n` sends the operand to `⟨⊥, ⊥⟩`. So `f r_n s_n = ⊥`
for every n and `T f = ⊥`. The admissible pair
`(λu. u TOP K ⊔ u ⊥ (K DIV), λx y. ⟨x, y⟩)` rejects the field, so `A f = TOP`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Hstar.ASelfChain

open Observation (Behavior Completion Code)
open Observation.Behavior
open ASimple (sectionStep sectionStep_apply kk ii pair_kk pair_kk_app)
open ASimpleIdentity (idSec)

local notation "TOP" => (Top.top : Behavior)
local infixl:75 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t
local notation "v0" => Expr.var 0
local notation "v1" => Expr.var 1
local notation "v2" => Expr.var 2

/-! ### The program -/

/-- `λr s u. r (u TOP) K ⊔ r (u (s ⊥)) (K r)`. -/
def selfStepBody : Expr (Fin 3) :=
  tm[.j] @@ (v2 @@ (v0 @@ tm[.top]) @@ tm[.k]) @@
    (v2 @@ (v0 @@ (v1 @@ tm[.bottom])) @@ (tm[.k] @@ v2))

def selfStepTerm : Term := selfStepBody.bindAll

theorem selfStep_apply (r s u : Behavior) :
    app (app (app (Algebra.denote selfStepTerm) r) s) u =
      app (app r (app u TOP)) kk ⊔ app (app r (app u (app s ⊥))) (app kk r) := by
  have h := Expr.bindAll_apply selfStepBody (Fin.cases u (Fin.cases s (Fin.cases r Fin.elim0)))
  change app (app (app (Algebra.denote selfStepTerm) r) s) u =
    app (app (Algebra.denote .j) (app (app r (app u (Algebra.denote .top))) kk))
      (app (app r (app u (app s (Algebra.denote .bottom)))) (app kk r)) at h
  rw [h, Behavior.j_apply, denote_top, denote_bottom]

/-- `λr s. ⟨selfStep r s, sectionStep s⟩`. -/
def widenBody : Expr (Fin 2) :=
  tm[.pair] @@ (tm[selfStepTerm] @@ v1 @@ v0) @@ (tm[sectionStep] @@ v0)

def widenTerm : Term := widenBody.bindAll

def widen : Behavior := Algebra.denote widenTerm

theorem widen_apply (r s : Behavior) :
    app (app widen r) s =
      Algebra.pair (app (app (Algebra.denote selfStepTerm) r) s) (app (Algebra.denote sectionStep) s) := by
  have h := Expr.bindAll_apply widenBody (Fin.cases s (Fin.cases r Fin.elim0))
  exact h

/-- `λa. ⟨I, I⟩ ⊔ a widen`. -/
def operatorBody : Expr (Fin 1) :=
  tm[.j] @@ (tm[.pair] @@ tm[.identity] @@ tm[.identity]) @@ (v0 @@ tm[widenTerm])

def operatorTerm : Term := operatorBody.bindAll

def operator : Behavior := Algebra.denote operatorTerm

theorem operator_apply (a : Behavior) :
    app operator a = Algebra.pair ii ii ⊔ app a widen := by
  have h := Expr.bindAll_apply operatorBody (Fin.cases a Fin.elim0)
  change app operator a = app (app (Algebra.denote .j) (Algebra.pair ii ii)) (app a widen) at h
  rw [h, Behavior.j_apply]

/-- The self-marked candidate, the least fixed point of `operator`. -/
def term : Term := .app .leastFixedPoint operatorTerm

theorem denote_term : (Algebra.denote term : Behavior) = fixed operator := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote operatorTerm) = _
  exact leastFixedPoint_apply _

/-! ### The chain -/

/-- The retraction paired with `idSec n`. -/
def retract : Nat → Behavior
  | 0 => ii
  | n + 1 => app (app (Algebra.denote selfStepTerm) (retract n)) (idSec n)

theorem retract_succ_apply (n : Nat) (u : Behavior) :
    app (retract (n + 1)) u = app (app (retract n) (app u TOP)) kk ⊔
      app (app (retract n) (app u (app (idSec n) ⊥))) (app kk (retract n)) :=
  selfStep_apply _ _ _

theorem idSec_succ_apply (n : Nat) (x y : Behavior) :
    app (app (idSec (n + 1)) x) y = app (idSec n) (Algebra.pair x y) :=
  sectionStep_apply _ _ _

/-- Every chain pair is exact. -/
theorem retract_exact (n : Nat) (x : Behavior) : app (retract n) (app (idSec n) x) = x := by
  induction n generalizing x with
  | zero =>
    change app ii (app ii x) = x
    rw [Observation.Behavior.identity_apply, Observation.Behavior.identity_apply]
  | succ n ih =>
    rw [retract_succ_apply, idSec_succ_apply, idSec_succ_apply, ih, ih, pair_kk, pair_kk_app, ih,
      sup_bot_eq]

theorem retract_join (n : Nat) (u v : Behavior) :
    app (retract n) (u ⊔ v) = app (retract n) u ⊔ app (retract n) v := by
  induction n generalizing u v with
  | zero =>
    change app ii (u ⊔ v) = app ii u ⊔ app ii v
    rw [Observation.Behavior.identity_apply, Observation.Behavior.identity_apply,
      Observation.Behavior.identity_apply]
  | succ n ih =>
    rw [retract_succ_apply, retract_succ_apply, retract_succ_apply, sup_app, sup_app, ih, ih,
      sup_app, sup_app]
    ac_rfl

/-- The finite join of the first `k` chain pairs. -/
def chain : Nat → Behavior
  | 0 => ⊥
  | k + 1 => chain k ⊔ Algebra.pair (retract k) (idSec k)

theorem operator_chain (k : Nat) : app operator (chain k) = chain (k + 1) := by
  induction k with
  | zero =>
    rw [operator_apply, chain, bot_apply, sup_bot_eq, chain, chain, bot_sup_eq]
    rfl
  | succ k ih =>
    rw [operator_apply] at ih
    rw [operator_apply, chain, sup_app, Behavior.pair_apply, widen_apply, ← sup_assoc, ih]
    rfl

theorem unfold_eq_chain (k : Nat) : unfold operator k = chain k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change app operator (unfold operator k) = _
    rw [ih, operator_chain]

/-! ### The separating callback -/

/-- `λz. s ⊥ (s ⊥ ⊥ ⊔ z)`, written as a composition with a join. -/
def operandExpr {n : Nat} (s : Expr (Fin n)) : Expr (Fin n) :=
  tm[.b] @@ (s @@ tm[.bottom]) @@ (tm[.j] @@ (s @@ tm[.bottom] @@ tm[.bottom]))

/-- `λr s. r (λz. s ⊥ (s ⊥ ⊥ ⊔ z)) ⊥ ⊥`. -/
def callbackBody : Expr (Fin 2) := v1 @@ operandExpr v0 @@ tm[.bottom] @@ tm[.bottom]

def callbackTerm : Term := callbackBody.bindAll

def callback : Behavior := Algebra.denote callbackTerm

def operand (s : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (app s ⊥)) (app (Algebra.denote .j) (app (app s ⊥) ⊥))

theorem operand_apply (s z : Behavior) :
    app (operand s) z = app (app s ⊥) (app (app s ⊥) ⊥ ⊔ z) := by
  change app (Algebra.comp (app s ⊥) (app (Algebra.denote .j) (app (app s ⊥) ⊥))) z = _
  rw [Behavior.comp_apply, Behavior.j_apply]

theorem callback_apply (r s : Behavior) :
    app (app callback r) s = app (app (app r (operand s)) ⊥) ⊥ := by
  have h := Expr.bindAll_apply callbackBody (Fin.cases s (Fin.cases r Fin.elim0))
  change app (app callback r) s =
    app (app (app r (app (app (Algebra.denote .b) (app s (Algebra.denote .bottom)))
      (app (Algebra.denote .j) (app (app s (Algebra.denote .bottom)) (Algebra.denote .bottom)))))
      (Algebra.denote .bottom)) (Algebra.denote .bottom) at h
  rw [h, denote_bottom]
  rfl

/-- The self-marked check accepts the field `s ⊥ ⊥ ⊔ z`. -/
theorem retract_operand (n : Nat) :
    app (retract (n + 1)) (operand (idSec (n + 1))) = Algebra.pair ⊥ ⊥ := by
  simp only [retract_succ_apply, operand_apply, idSec_succ_apply, sup_top_eq, retract_exact,
    pair_kk, pair_kk_app, retract_join, bot_sup_eq, sup_bot_eq]

theorem callback_chain (n : Nat) : app (app callback (retract n)) (idSec n) = ⊥ := by
  rw [callback_apply]
  cases n with
  | zero =>
    change app (app (app ii (operand ii)) ⊥) ⊥ = ⊥
    rw [Observation.Behavior.identity_apply, operand_apply, Observation.Behavior.identity_apply,
      bot_apply, bot_apply]
  | succ n =>
    rw [retract_operand, Behavior.pair_apply, bot_apply, bot_apply, bot_apply]

theorem chain_callback (k : Nat) : app (chain k) callback = ⊥ := by
  induction k with
  | zero => exact bot_apply _
  | succ k ih => rw [chain, sup_app, ih, Behavior.pair_apply, callback_chain, sup_bot_eq]

theorem fixed_callback : app (fixed operator) callback = ⊥ := by
  by_contra hn
  have htrace : [Code.ofTerm callbackTerm] ∈ (fixed operator).traces := by
    apply (trace_iff_applyList_ne_bot _ _).mpr
    simp only [List.map_cons, List.map_nil, applyList, ← Behavior.denote_eq]
    exact hn
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Completion.embed_fixed operator).le htrace
  have hne := (trace_iff_applyList_ne_bot _ _).mp hk
  simp only [List.map_cons, List.map_nil, applyList, ← Behavior.denote_eq] at hne
  exact hne (by rw [unfold_eq_chain]; exact chain_callback k)

/-! ### A rejects the field -/

/-- `λu. u TOP K ⊔ u ⊥ (K DIV)`. -/
def rhoBody : Expr (Fin 1) :=
  tm[.j] @@ (v0 @@ tm[.top] @@ tm[.k]) @@ (v0 @@ tm[.bottom] @@ (tm[.k] @@ tm[.div]))

def rho : Behavior := Algebra.denote rhoBody.bindAll

theorem rho_apply (u : Behavior) :
    app rho u = app (app u TOP) kk ⊔ app (app u ⊥) (app kk div) := by
  have h := Expr.bindAll_apply rhoBody (Fin.cases u Fin.elim0)
  change app rho u = app (app (Algebra.denote .j) (app (app u (Algebra.denote .top)) kk))
    (app (app u (Algebra.denote .bottom)) (app kk (Algebra.denote .div))) at h
  rw [h, Behavior.j_apply, denote_top, denote_bottom, denote_div]

theorem rho_admissible : Algebra.Admissible rho (idSec 1) := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app rho (app (idSec 1) x) ≤ x
  simp only [rho_apply, idSec_succ_apply, show idSec 0 = ii from rfl,
    Observation.Behavior.identity_apply, pair_kk, pair_kk_app, div_bot, sup_bot_eq, le_refl]

theorem pair_bot_ne_bot : Algebra.pair (⊥ : Behavior) ⊥ ≠ ⊥ := by
  intro h
  have ht := congrArg (fun p => app p TOP) h
  rw [Behavior.pair_apply, top_apply, top_apply, bot_apply] at ht
  exact _root_.bot_ne_top ht.symm

theorem callback_rho : app (app callback rho) (idSec 1) = TOP := by
  simp only [callback_apply, rho_apply, operand_apply, idSec_succ_apply, show idSec 0 = ii from rfl,
    Observation.Behavior.identity_apply, sup_bot_eq, pair_kk_app,
    div_eq_top_of_ne_bot pair_bot_ne_bot, sup_top_eq, top_apply]

theorem aConstructor_callback : app aConstructor callback = TOP := by
  apply top_unique
  rw [← callback_rho]
  exact (aConstructor_head_le_iff callback [] _).mp le_rfl _ _ rho_admissible

/-! ### Soundness and strictness -/

theorem widen_admissible {r s : Behavior} (h : Algebra.Admissible r s) :
    Algebra.Admissible (app (app (Algebra.denote selfStepTerm) r) s)
      (app (Algebra.denote sectionStep) s) := by
  have hr := (Algebra.admissible_iff r s).mp h
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app (app (app (Algebra.denote selfStepTerm) r) s)
    (app (app (Algebra.denote sectionStep) s) x) ≤ x
  rw [selfStep_apply, sectionStep_apply, sectionStep_apply]
  apply sup_le
  · exact (app_mono (hr _) le_rfl).trans (pair_kk x TOP).le
  · refine (app_mono (hr _) le_rfl).trans ?_
    rw [pair_kk_app]
    exact (hr ⊥).trans _root_.bot_le

theorem operator_aConstructor_le : app operator aConstructor ≤ aConstructor := by
  rw [operator_apply]
  apply sup_le (pair_le_aConstructor Algebra.admissible_identity)
  apply (aConstructor_head_le_iff widen [] aConstructor).mpr
  intro r s h
  change app (app widen r) s ≤ aConstructor
  rw [widen_apply]
  exact pair_le_aConstructor (widen_admissible h)

/-- The self-marked chain is sound: its fixed point lies below A. -/
theorem term_le_A : (Algebra.denote term : Behavior) ≤ aConstructor := by
  rw [denote_term]
  exact fixed_le operator_aConstructor_le

/-- The self-marked chain lies strictly below A: AS7 is refuted. -/
theorem term_lt_A : (Algebra.denote term : Behavior) < aConstructor := by
  refine lt_of_le_of_ne term_le_A fun h => ?_
  have hc := congrArg (fun a => app a callback) h
  simp only [denote_term, fixed_callback, aConstructor_callback] at hc
  exact _root_.bot_ne_top hc

/-- The self-marked candidate does not denote the specified completed supremum. -/
theorem embed_term_ne_A : Completion.embed (Algebra.denote term) ≠ Completion.A := by
  intro h
  rw [← Completion.aConstructor_eq_A] at h
  exact (ne_of_lt term_lt_A) ((Completion.embed_le_iff _ _).mp h.le |>.antisymm
    ((Completion.embed_le_iff _ _).mp h.ge))

end Hstar.ASelfChain
