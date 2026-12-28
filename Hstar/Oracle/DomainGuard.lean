module

public import Hstar.Oracle.NatGuard
public import Hstar.Oracle.HuffmanCode
import Hstar.Oracle.Callback
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Induction

/-! # Domain guards, classifications, and obstructions in `Completion`

Unifies `inductiveSup` accessible domains with `natGuard`-style function
restrictions over any `DiscreteTestable` base type, compares the function-guard
and boxed-graph representations, establishes idempotence, commutativity,
acceleration, simulation transport, the cycle obstruction for `f ⊔ g`, and the
no-go theorems for extensional well-foundedness combinators.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num eqC eq_num)
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.QLess.Trees (ComputesChild)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "S" => embed (Algebra.denote Term.s)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "PAIR" => embed (Algebra.denote Term.pair)

private theorem id_ne_bot : (Algebra.denote Term.identity : Behavior) ≠ ⊥ := idB_ne_bot

/-! ## Discrete testable base types -/

/-- A testable type equipped with a pure semiboolean equality test on canonical
encoded values. -/
structure DiscreteTestable (α : Type) extends Testable α where
  eq : Behavior
  eq_encode : ∀ a b : α, ap (ap eq (encode a)) (encode b) =
    @ite _ (a = b) (Classical.propDecidable _) (Algebra.denote Term.identity) ⊥

theorem testable_cases {α : Type} (T : Testable α) (x : Behavior) :
    ap T.testOn x = ⊥ ∨
      (∃ a : α, ap T.testOn x = Algebra.denote Term.identity ∧ ap T.cast x = T.encode a) ∨
      ap T.testOn x = Top.top := by
  rw [Testable.testOn_apply]
  rcases T.isTest.isSemi (ap T.cast x) with h | h | h
  · exact .inl h
  · obtain ⟨a, ha⟩ := (T.total_iff (ap T.cast x)).mp ⟨T.isClosure.idempotent x, h⟩
    exact .inr (.inl ⟨a, h, ha⟩)
  · exact .inr (.inr h)

theorem testable_testOn_encode {α : Type} (T : Testable α) (a : α) :
    ap T.testOn (T.encode a) = Algebra.denote Term.identity := by
  rw [Testable.testOn_apply, (T.total_encode a).1]
  exact (T.total_encode a).2

theorem testable_cast_encode {α : Type} (T : Testable α) (a : α) :
    ap T.cast (T.encode a) = T.encode a :=
  (T.total_encode a).1

theorem DiscreteTestable.encode_injective {α : Type} (T : DiscreteTestable α) {a b : α}
    (h : T.encode a = T.encode b) : a = b := by
  by_contra hne
  have he := T.eq_encode a b
  rw [h] at he
  have he' := T.eq_encode b b
  rw [ite_eq_left rfl] at he'
  rw [ite_eq_right hne] at he
  exact id_ne_bot (he'.symm.trans he)

namespace DiscreteTestable

/-- Scott numerals with `eqC`. -/
def nat : DiscreteTestable ℕ where
  toTestable := Testable.nat
  eq := eqC
  eq_encode a b := by
    change ap (ap eqC (numeral a)) (numeral b) = _
    rw [Reach.numeral_eq, Reach.numeral_eq, eq_num]
    by_cases h : a = b <;> simp [h, idB]

/-- Product of discrete testable types. -/
def prodEq (e₁ e₂ : Behavior) : Behavior :=
  lam2 (cst e₁ ⋆ (v1 ⋆ cst (Algebra.denote .k)) ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
    (cst e₂ ⋆ (v1 ⋆ cst Behavior.falseSelector) ⋆ (v0 ⋆ cst Behavior.falseSelector)))

theorem prodEq_pair (e₁ e₂ a₁ b₁ a₂ b₂ : Behavior) :
    ap (ap (prodEq e₁ e₂) (Algebra.pair a₁ b₁)) (Algebra.pair a₂ b₂) =
      ap (ap (ap e₁ a₁) a₂) (ap (ap e₂ b₁) b₂) := by
  have h : ap (ap (prodEq e₁ e₂) (Algebra.pair a₁ b₁)) (Algebra.pair a₂ b₂) =
      ap (ap (ap e₁ (ap (Algebra.pair a₁ b₁) (Algebra.denote .k)))
          (ap (Algebra.pair a₂ b₂) (Algebra.denote .k)))
        (ap (ap e₂ (ap (Algebra.pair a₁ b₁) Behavior.falseSelector))
          (ap (Algebra.pair a₂ b₂) Behavior.falseSelector)) := by
    unfold prodEq; beta
  rw [h, Behavior.pair_k_apply, Behavior.pair_k_apply, Behavior.pair_false_apply,
    Behavior.pair_false_apply]

def prod {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) :
    DiscreteTestable (α × β) where
  toTestable := Testable.prod T₁.toTestable T₂.toTestable
  eq := prodEq T₁.eq T₂.eq
  eq_encode p q := by
    change ap (ap (prodEq T₁.eq T₂.eq) (Algebra.pair (T₁.encode p.1) (T₂.encode p.2)))
      (Algebra.pair (T₁.encode q.1) (T₂.encode q.2)) = _
    rw [prodEq_pair, T₁.eq_encode, T₂.eq_encode]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2 = q.2
      · have hpq : p = q := Prod.ext h1 h2
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hpq, Behavior.identity_apply]
      · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hpq, Behavior.identity_apply]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      rw [ite_eq_right h1, ite_eq_right hpq, Behavior.bot_apply]

/-- Disjoint sum of discrete testable types. -/
def sumEq (e₁ e₂ : Behavior) : Behavior :=
  ap (ap HuffmanCode.eqSumProgram e₁) e₂

def sum {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β) :
    DiscreteTestable (α ⊕ β) where
  toTestable := Testable.sum T₁.toTestable T₂.toTestable
  eq := sumEq T₁.eq T₂.eq
  eq_encode x y := by
    have hsum (u v : Behavior) :
        ap (ap (sumEq T₁.eq T₂.eq) u) v =
          ap (ap u (ap (ap HuffmanCode.eqSumLeft T₁.eq) v))
            (ap (ap HuffmanCode.eqSumRight T₂.eq) v) := by
      unfold sumEq HuffmanCode.eqSumProgram; beta
    have hL (v a : Behavior) :
        ap (ap (ap HuffmanCode.eqSumLeft T₁.eq) v) a =
          ap (ap v (ap T₁.eq a)) (ap (Algebra.denote .k) ⊥) := by
      unfold HuffmanCode.eqSumLeft; beta
    have hR (v b : Behavior) :
        ap (ap (ap HuffmanCode.eqSumRight T₂.eq) v) b =
          ap (ap v (ap (Algebra.denote .k) ⊥)) (ap T₂.eq b) := by
      unfold HuffmanCode.eqSumRight; beta
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        change ap (ap (sumEq T₁.eq T₂.eq) (Behavior.inl (T₁.encode a)))
          (Behavior.inl (T₁.encode a')) = _
        rw [hsum, Behavior.inl_apply, hL, Behavior.inl_apply, T₁.eq_encode]
        by_cases h : a = a' <;> simp [h]
      | inr b' =>
        change ap (ap (sumEq T₁.eq T₂.eq) (Behavior.inl (T₁.encode a)))
          (Behavior.inr (T₂.encode b')) = _
        rw [hsum, Behavior.inl_apply, hL, Behavior.inr_apply, Behavior.k_apply]
        simp
    | inr b =>
      cases y with
      | inl a' =>
        change ap (ap (sumEq T₁.eq T₂.eq) (Behavior.inr (T₂.encode b)))
          (Behavior.inl (T₁.encode a')) = _
        rw [hsum, Behavior.inr_apply, hR, Behavior.inl_apply, Behavior.k_apply]
        simp
      | inr b' =>
        change ap (ap (sumEq T₁.eq T₂.eq) (Behavior.inr (T₂.encode b)))
          (Behavior.inr (T₂.encode b')) = _
        rw [hsum, Behavior.inr_apply, hR, Behavior.inr_apply, T₂.eq_encode]
        by_cases h : b = b' <;> simp [h]

/-- Structural Huffman codes with `eqCode`. -/
def huffman {root : HuffmanCode.CodeShape} (hnb : root.NonBin) :
    DiscreteTestable (HuffmanCode.CodeTerm root) where
  toTestable := HuffmanCode.data hnb
  eq := HuffmanCode.eqCode root
  eq_encode t u := by
    have h := HuffmanCode.eq_code t u
    by_cases htu : t = u
    · rw [ite_eq_left htu] at h ⊢; exact h
    · rw [ite_eq_right htu] at h ⊢; exact h

end DiscreteTestable

/-! ## Domain classifications and guarded function restriction -/

/-- Pure SKJ combinator restricting an arbitrary completed function `a` to the
domain classified by `d` over base cast `cast`. -/
def domainGuard (cast : Behavior) : Behavior :=
  lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ (cst cast ⋆ v0)))

/-- Function restriction operator `H_d` associated with a classification `d`. -/
def guardOp (cast : Behavior) (d : Completion) : Completion :=
  app (embed (domainGuard cast)) d

theorem guardOp_apply (cast : Behavior) (d a : Completion) (x : Behavior) :
    app (app (guardOp cast d) a) (embed x) =
      app (app d (embed x)) (app a (embed (ap cast x))) := by
  unfold guardOp
  approximate_completion
  unfold domainGuard
  beta

/-- A completed element `d` classifies a predicate `P : α → Prop` on a testable
base `T` if it vanishes on partial inputs, errors on invalid inputs, and returns
`I` or `BOT` on canonical values according to `P`. -/
structure Classifies {α : Type} (T : Testable α) (P : α → Prop) (d : Completion) : Prop where
  bot : ∀ x : Behavior, ap T.testOn x = ⊥ → app d (embed x) = BOT
  valid : ∀ (x : Behavior) (a : α),
    ap T.testOn x = Algebra.denote Term.identity → ap T.cast x = T.encode a →
    app d (embed x) = @ite _ (P a) (Classical.propDecidable _) I BOT
  top : ∀ x : Behavior, ap T.testOn x = Top.top → app d (embed x) = TOP

theorem Classifies.encode {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) (a : α) :
    app d (embed (T.encode a)) = @ite _ (P a) (Classical.propDecidable _) I BOT :=
  hd.valid (T.encode a) a (testable_testOn_encode T a) (testable_cast_encode T a)

/-- The full base type `T.testOn` classifies `fun _ => True`. -/
theorem classifies_testOn {α : Type} (T : Testable α) :
    Classifies T (fun _ => True) (embed T.testOn) where
  bot x hx := by rw [app_embed, hx]
  valid x a hv _ := by rw [app_embed, hv, ite_eq_left trivial]
  top x hx := by rw [app_embed, hx]

private theorem pure_le {a b : Completion}
    (h : ∀ x : Behavior, app a (embed x) ≤ app b (embed x)) : a ≤ b := by
  apply le_of_app_le
  intro x
  refine iSup_le fun u => iSup_le fun v => ?_
  exact (embed_app_le u.property (le_refl (embed v.val))).trans
    ((h v.val).trans (app_mono le_rfl v.property))

private theorem pure_eq {a b : Completion}
    (h : ∀ x : Behavior, app a (embed x) = app b (embed x)) : a = b :=
  le_antisymm (pure_le fun x => (h x).le) (pure_le fun x => (h x).ge)

/-- `guardOp natType (embed nat.testOn)` equals `NatGuard.natGuard`. -/
theorem guardOp_nat_testOn_eq_natGuard :
    guardOp natType (embed Testable.nat.testOn) = embed natGuard := by
  apply ext_app; intro a
  apply pure_eq; intro x
  rw [guardOp_apply, natGuard_apply, app_embed, Testable.testOn_apply]
  rfl

/-- Core order characterization: `H_d a ≤ H_d b` iff `a` and `b` compare at all
canonical elements accepted by `P`. -/
theorem Classifies.guard_le_iff {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) {a b : Completion} :
    app (guardOp T.cast d) a ≤ app (guardOp T.cast d) b ↔
      ∀ x : α, P x → app a (embed (T.encode x)) ≤ app b (embed (T.encode x)) := by
  constructor
  · intro h x hx
    have hh := app_mono h (le_refl (embed (T.encode x)))
    rw [guardOp_apply, guardOp_apply, hd.encode x, ite_eq_left hx,
      testable_cast_encode T x, identity_apply, identity_apply] at hh
    exact hh
  · intro h
    apply pure_le
    intro x
    rw [guardOp_apply, guardOp_apply]
    rcases testable_cases T x with hb | ⟨a₀, hv, hc⟩ | ht
    · rw [hd.bot x hb, bot_apply, bot_apply]
    · rw [hd.valid x a₀ hv hc, hc]
      split
      next hp => rw [identity_apply, identity_apply]; exact h a₀ hp
      next => rw [bot_apply, bot_apply]
    · rw [hd.top x ht, top_apply, top_apply]

theorem Classifies.guard_apply_encode {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) (a : Completion) {x : α} (hx : P x) :
    app (app (guardOp T.cast d) a) (embed (T.encode x)) = app a (embed (T.encode x)) := by
  rw [guardOp_apply, hd.encode x, ite_eq_left hx, testable_cast_encode T x, identity_apply]

/-- A classification is uniquely determined by the predicate it classifies. -/
theorem Classifies.unique {α : Type} {T : Testable α} {P : α → Prop} {d₁ d₂ : Completion}
    (h₁ : Classifies T P d₁) (h₂ : Classifies T P d₂) : d₁ = d₂ := by
  apply pure_eq; intro x
  rcases testable_cases T x with hb | ⟨a, hv, hc⟩ | ht
  · rw [h₁.bot x hb, h₂.bot x hb]
  · rw [h₁.valid x a hv hc, h₂.valid x a hv hc]
  · rw [h₁.top x ht, h₂.top x ht]

/-! ## Algebraic laws of domain restrictions -/

/-- Idempotence: `H_d ∘ H_d = H_d`. -/
theorem Classifies.guard_idem {α : Type} {T : Testable α} {P : α → Prop} {d : Completion}
    (hd : Classifies T P d) :
    comp (guardOp T.cast d) (guardOp T.cast d) = guardOp T.cast d := by
  apply ext_app; intro a
  rw [comp_apply]
  apply pure_eq; intro x
  simp only [guardOp_apply]
  rcases testable_cases T x with hb | ⟨a₀, hv, hc⟩ | ht
  · rw [hd.bot x hb]; simp only [bot_apply]
  · rw [hd.valid x a₀ hv hc, hc]
    split
    next hp => rw [identity_apply, identity_apply, hd.encode a₀, ite_eq_left hp,
        testable_cast_encode T a₀, identity_apply]
    next => rw [bot_apply, bot_apply]
  · rw [hd.top x ht]; simp only [top_apply]

/-- Conjunction via the `S` combinator classifies intersection of predicates. -/
theorem Classifies.and {α : Type} {T : Testable α} {P₁ P₂ : α → Prop} {d₁ d₂ : Completion}
    (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    Classifies T (fun a => P₁ a ∧ P₂ a) (app (app S d₁) d₂) where
  bot x hx := by rw [subs_apply, h₁.bot x hx, h₂.bot x hx, bot_apply]
  valid x a hv hc := by
    rw [subs_apply, h₁.valid x a hv hc, h₂.valid x a hv hc]
    by_cases hp1 : P₁ a <;> by_cases hp2 : P₂ a <;>
      simp [hp1, hp2, identity_apply, bot_apply]
  top x hx := by rw [subs_apply, h₁.top x hx, h₂.top x hx, top_apply]

/-- Composition of guards equals the guard of the `S`-intersection. -/
theorem Classifies.guard_comp_eq_and {α : Type} {T : Testable α} {P₁ P₂ : α → Prop}
    {d₁ d₂ : Completion} (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    comp (guardOp T.cast d₁) (guardOp T.cast d₂) = guardOp T.cast (app (app S d₁) d₂) := by
  apply ext_app; intro a
  rw [comp_apply]
  apply pure_eq; intro x
  rw [guardOp_apply, guardOp_apply, guardOp_apply, subs_apply]
  rcases testable_cases T x with hb | ⟨a₀, hv, hc⟩ | ht
  · rw [h₁.bot x hb, h₂.bot x hb]; simp only [bot_apply]
  · rw [h₁.valid x a₀ hv hc, h₂.valid x a₀ hv hc, hc]
    by_cases hp1 : P₁ a₀
    · rw [ite_eq_left hp1, identity_apply, identity_apply, h₂.encode a₀,
        testable_cast_encode T a₀]
    · rw [ite_eq_right hp1, bot_apply, bot_apply, bot_apply]
  · rw [h₁.top x ht, h₂.top x ht]; simp only [top_apply]

/-- Commutativity of domain guards: `H_{d₁} ∘ H_{d₂} = H_{d₂} ∘ H_{d₁}`. -/
theorem Classifies.guard_comp_comm {α : Type} {T : Testable α} {P₁ P₂ : α → Prop}
    {d₁ d₂ : Completion} (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    comp (guardOp T.cast d₁) (guardOp T.cast d₂) =
      comp (guardOp T.cast d₂) (guardOp T.cast d₁) := by
  rw [h₁.guard_comp_eq_and h₂, h₂.guard_comp_eq_and h₁]
  congr 1
  exact (h₁.and h₂).unique (by
    have h := h₂.and h₁
    simpa only [and_comm] using h)

/-- Join of classifications classifies union of predicates. -/
theorem Classifies.sup {α : Type} {T : Testable α} {P₁ P₂ : α → Prop} {d₁ d₂ : Completion}
    (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    Classifies T (fun a => P₁ a ∨ P₂ a) (d₁ ⊔ d₂) where
  bot x hx := by rw [sup_app, h₁.bot x hx, h₂.bot x hx, sup_idem]
  valid x a hv hc := by
    rw [sup_app, h₁.valid x a hv hc, h₂.valid x a hv hc]
    by_cases hp1 : P₁ a <;> by_cases hp2 : P₂ a <;>
      simp [hp1, hp2, sup_eq_left.mpr (embed_bot_le I), sup_eq_right.mpr (embed_bot_le I)]
  top x hx := by rw [sup_app, h₁.top x hx, h₂.top x hx, sup_idem]

/-- `guardOp` distributes over binary joins of classifications. -/
theorem guardOp_sup (cast : Behavior) (d₁ d₂ : Completion) :
    guardOp cast (d₁ ⊔ d₂) = guardOp cast d₁ ⊔ guardOp cast d₂ := by
  apply ext_app; intro a
  rw [sup_app]
  apply pure_eq; intro x
  rw [guardOp_apply, sup_app, sup_app, sup_app, guardOp_apply, guardOp_apply]

/-- Order on predicates, classifications, and guards coincide. -/
theorem Classifies.le_iff {α : Type} {T : Testable α} {P₁ P₂ : α → Prop} {d₁ d₂ : Completion}
    (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    (∀ a, P₁ a → P₂ a) ↔ d₁ ≤ d₂ := by
  constructor
  · intro h
    apply pure_le; intro x
    rcases testable_cases T x with hb | ⟨a, hv, hc⟩ | ht
    · rw [h₁.bot x hb, h₂.bot x hb]
    · rw [h₁.valid x a hv hc, h₂.valid x a hv hc]
      split
      next hp1 => rw [ite_eq_left (h a hp1)]
      next => exact embed_bot_le _
    · rw [h₁.top x ht, h₂.top x ht]
  · intro h a hp1
    by_contra hp2
    have hh := app_mono h (le_refl (embed (T.encode a)))
    rw [h₁.encode a, h₂.encode a, ite_eq_left hp1, ite_eq_right hp2, embed_le_iff] at hh
    exact id_ne_bot (le_antisymm hh _root_.bot_le)

theorem Classifies.guard_mono_iff {α : Type} {T : Testable α} {P₁ P₂ : α → Prop}
    {d₁ d₂ : Completion} (h₁ : Classifies T P₁ d₁) (h₂ : Classifies T P₂ d₂) :
    guardOp T.cast d₁ ≤ guardOp T.cast d₂ ↔ ∀ a, P₁ a → P₂ a := by
  constructor
  · intro h a hp1
    by_contra hp2
    have hh := app_mono (app_mono h (le_refl (app K I))) (le_refl (embed (T.encode a)))
    rw [guardOp_apply, guardOp_apply, h₁.encode a, h₂.encode a, ite_eq_left hp1,
      ite_eq_right hp2, identity_apply, k_apply, bot_apply, embed_le_iff] at hh
    exact id_ne_bot (le_antisymm hh _root_.bot_le)
  · intro h
    exact app_mono le_rfl ((h₁.le_iff h₂).mp h)

/-- Counterexample showing why valid domain classifications must avoid `TOP` on
canonical inputs for guards to commute: `BOT (TOP x) ≠ TOP (BOT x)`. -/
theorem guard_noncomm_with_top :
    comp (guardOp natType BOT) (guardOp natType TOP) ≠
      comp (guardOp natType TOP) (guardOp natType BOT) := by
  intro h
  have hh := congrArg (fun f => app (app f I) (embed (num 0))) h
  simp only [comp_apply, guardOp_apply, bot_apply, top_apply] at hh
  exact Behavior.bot_ne_top (embedding.injective hh)

/-! ## Extracting classifications and guards from boxed enumerations -/

/-- Guarded equality lookup on a discrete testable base. -/
def domLookup {α : Type} (T : DiscreteTestable α) : Behavior :=
  lam2 (cst T.testOn ⋆ v0 ⋆ (cst T.eq ⋆ v1 ⋆ (cst T.cast ⋆ v0)))

theorem domLookup_apply {α : Type} (T : DiscreteTestable α) (target x : Behavior) :
    ap (ap (domLookup T) target) x = ap (ap T.testOn x) (ap (ap T.eq target) (ap T.cast x)) := by
  unfold domLookup; beta

theorem domLookup_encode {α : Type} (T : DiscreteTestable α) (a b : α) :
    ap (ap (domLookup T) (T.encode a)) (T.encode b) =
      @ite _ (a = b) (Classical.propDecidable _) (Algebra.denote Term.identity) ⊥ := by
  rw [domLookup_apply, testable_testOn_encode T.toTestable b, testable_cast_encode T.toTestable b,
    Behavior.identity_apply, T.eq_encode]

/-- Pure SKJ combinator turning any completed boxed enumeration `A` into a
classification over `T`. -/
def classifyEnum {α : Type} (T : DiscreteTestable α) : Behavior :=
  lam2 (cst T.testOn ⋆ v0 ⋆ (v1 ⋆ (cst (domLookup T) ⋆ (cst T.cast ⋆ v0))))

theorem classifyEnum_apply {α : Type} (T : DiscreteTestable α) (A : Completion) (x : Behavior) :
    app (app (embed (classifyEnum T)) A) (embed x) =
      app (embed (ap T.testOn x)) (app A (embed (ap (domLookup T) (ap T.cast x)))) := by
  approximate_completion
  unfold classifyEnum; beta

/-- The guard `H_A` directly from a completed boxed enumeration `A`. -/
def enumGuard {α : Type} (T : DiscreteTestable α) (A : Completion) : Completion :=
  guardOp T.cast (app (embed (classifyEnum T)) A)

/-- Partial inputs of a testable base, boxed as an enumeration. -/
def domPartials {α : Type} (T : Testable α) : Completion :=
  enumeration fun x => ap T.testOn x = ⊥

/-- Boxed enumeration of `P` together with all partial inputs of `T`. -/
def domStates {α : Type} (T : Testable α) (P : α → Prop) : Completion :=
  domPartials T ⊔ ⨆ a : α, ⨆ (_ : P a), embed (Behavior.box (T.encode a))

theorem domStates_lookup {α : Type} (T : DiscreteTestable α) (P : α → Prop) (a : α) :
    app (domStates T.toTestable P) (embed (ap (domLookup T) (T.encode a))) =
      @ite _ (P a) (Classical.propDecidable _) I BOT := by
  rw [domStates, sup_app, domPartials, enumeration_apply, iSup_app_embed]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine iSup_le fun x => iSup_le fun hx => ?_
    rw [domLookup_apply, hx, Behavior.bot_apply]
    exact embed_bot_le _
  · refine iSup_le fun b => ?_
    rw [iSup_app_embed]
    refine iSup_le fun hb => ?_
    rw [app_embed, Behavior.box_apply, domLookup_encode]
    split
    next heq => subst heq; rw [ite_eq_left hb]
    next => exact embed_bot_le _
  · split
    next ha =>
      apply le_sup_of_le_right
      refine le_iSup_of_le a ?_
      rw [iSup_app_embed]
      refine le_iSup_of_le ha ?_
      rw [app_embed, Behavior.box_apply, domLookup_encode, ite_eq_left rfl]
    next => exact embed_bot_le _

theorem domStates_proper {α : Type} (T : Testable α) (P : α → Prop) :
    ¬ TOP ≤ domStates T P := by
  refine fun h => enumeration_proper (fun _ => True) (h.trans ?_)
  have hb (b : Behavior) : embed (Behavior.box b) ≤ enumeration (fun _ => True) :=
    le_iSup_of_le b (le_iSup_of_le trivial le_rfl)
  exact sup_le (enumeration_le.mpr fun b _ => hb b) (iSup_le fun a => iSup_le fun _ => hb _)

theorem mem_domStates {α : Type} (T : DiscreteTestable α) (P : α → Prop) (a : α) :
    embed (Behavior.box (T.encode a)) ≤ domStates T.toTestable P ↔ P a := by
  refine ⟨fun h => ?_, fun ha => le_sup_of_le_right (le_iSup_of_le a (le_iSup_of_le ha le_rfl))⟩
  by_contra hna
  have hh := app_mono h (le_refl (embed (ap (domLookup T) (T.encode a))))
  rw [domStates_lookup, ite_eq_right hna, app_embed, Behavior.box_apply, domLookup_encode,
    ite_eq_left rfl, embed_le_iff] at hh
  exact id_ne_bot (le_antisymm hh _root_.bot_le)

theorem classifies_domStates {α : Type} (T : DiscreteTestable α) (P : α → Prop) :
    Classifies T.toTestable P (app (embed (classifyEnum T)) (domStates T.toTestable P)) where
  bot x hx := by rw [classifyEnum_apply, hx, bot_apply]
  valid x a hv hc := by
    rw [classifyEnum_apply, hv, hc, identity_apply, domStates_lookup]
  top x hx := by rw [classifyEnum_apply, hx, top_apply]

/-- Bridge from `Reach.states r` (`WellFounded.lean`) to `domStates DiscreteTestable.nat`. -/
theorem reach_states_eq_domStates (r : ℕ → ℕ → Prop) :
    Reach.states r = domStates DiscreteTestable.nat.toTestable (Acc r) := by
  apply le_antisymm
  · refine sup_le (enumeration_le.mpr fun x hx => le_sup_of_le_left
      (le_iSup_of_le x (le_iSup_of_le (show ap Testable.nat.testOn x = ⊥ by
        rwa [Testable.testOn_apply]) le_rfl))) ?_
    refine iSup_le fun n => iSup_le fun hn => le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le hn ?_))
    change embed (Behavior.box (num n)) ≤ embed (Behavior.box (numeral n))
    rw [Reach.numeral_eq]
  · refine sup_le (enumeration_le.mpr fun x hx => le_sup_of_le_left
      (le_iSup_of_le x (le_iSup_of_le (by rw [Testable.testOn_apply] at hx; exact hx) le_rfl))) ?_
    refine iSup_le fun n => iSup_le fun hn => le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le hn ?_))
    change embed (Behavior.box (numeral n)) ≤ embed (Behavior.box (num n))
    rw [Reach.numeral_eq]

/-- For any computable relation `r` on `ℕ`, `classifyEnum` turns
`wellFoundedPart (Reach.transition e)` into the exact classification of `Acc r`. -/
theorem classifies_wellFoundedPart_nat {e : Behavior} {r : ℕ → ℕ → Prop}
    (he : ComputesChild e r) :
    Classifies DiscreteTestable.nat.toTestable (Acc r)
      (app (embed (classifyEnum DiscreteTestable.nat))
        (wellFoundedPart (Reach.transition e))) := by
  rw [Reach.wellFoundedPart_transition he, reach_states_eq_domStates]
  exact classifies_domStates DiscreteTestable.nat (Acc r)

/-- Exact order characterization of `enumGuard` on `wellFoundedPart (Reach.transition e)`. -/
theorem enumGuard_nat_le_iff {e : Behavior} {r : ℕ → ℕ → Prop} (he : ComputesChild e r)
    {a b : Completion} :
    app (enumGuard DiscreteTestable.nat (wellFoundedPart (Reach.transition e))) a ≤
      app (enumGuard DiscreteTestable.nat (wellFoundedPart (Reach.transition e))) b ↔
      ∀ n : ℕ, Acc r n → app a (embed (num n)) ≤ app b (embed (num n)) := by
  rw [enumGuard, (classifies_wellFoundedPart_nat he).guard_le_iff]
  apply forall_congr'; intro n
  change (Acc r n → app a (embed (numeral n)) ≤ app b (embed (numeral n))) ↔ _
  rw [Reach.numeral_eq]

/-! ## Comparison with Representation 2: boxed graph projection -/

def graphRow {α : Type} (T : Testable α) : Behavior :=
  lam2 (cst T.testOn ⋆ v0 ⋆
    (cst (Algebra.denote .pair) ⋆ (cst T.cast ⋆ v0) ⋆ (v1 ⋆ (cst T.cast ⋆ v0))))

/-- Guarded graph projection `G_T A a = ⨆_{x ∈ Acc} PAIR x (a x)`, filtering out
`domPartials` via `T.testOn`. -/
def guardedGraph {α : Type} (T : Testable α) (A a : Completion) : Completion :=
  app A (app (embed (graphRow T)) a)

def graphSelector {α : Type} (T : DiscreteTestable α) : Behavior :=
  lam3 (cst (domLookup T) ⋆ v2 ⋆ v1 ⋆ v0)

def graphToGuardProg {α : Type} (T : DiscreteTestable α) : Behavior :=
  lam2 (cst T.testOn ⋆ v0 ⋆ (v1 ⋆ (cst (graphSelector T) ⋆ (cst T.cast ⋆ v0))))

/-- Retraction mapping a boxed graph back to a function guard. -/
def graphToGuard {α : Type} (T : DiscreteTestable α) (g : Completion) : Completion :=
  app (embed (graphToGuardProg T)) g

private theorem guardedGraph_row_apply {α : Type} (T : Testable α) (a : Completion) (x : Behavior) :
    app (app (embed (graphRow T)) a) (embed x) =
      app (embed (ap T.testOn x)) (pair (embed (ap T.cast x)) (app a (embed (ap T.cast x)))) := by
  unfold pair
  approximate_completion
  unfold graphRow; beta

theorem guardedGraph_domStates {α : Type} (T : Testable α) (P : α → Prop) (a : Completion) :
    guardedGraph T (domStates T P) a =
      ⨆ x : α, ⨆ (_ : P x), pair (embed (T.encode x)) (app a (embed (T.encode x))) := by
  let f := app (embed (graphRow T)) a
  change app (domStates T P) f = _
  rw [domStates, sup_app, domPartials, enumeration, iSup_app_left]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine iSup_le fun x => ?_
    rw [iSup_app_left]
    refine iSup_le fun hx => ?_
    have hbox : app (embed (Behavior.box x)) f = app f (embed x) := by
      approximate_completion; exact Behavior.box_apply _ _
    rw [hbox, guardedGraph_row_apply, hx, bot_apply]
    exact embed_bot_le _
  · rw [iSup_app_left]
    refine iSup_le fun x => ?_
    rw [iSup_app_left]
    refine iSup_le fun hx => ?_
    have hbox : app (embed (Behavior.box (T.encode x))) f = app f (embed (T.encode x)) := by
      approximate_completion; exact Behavior.box_apply _ _
    rw [hbox, guardedGraph_row_apply, testable_testOn_encode T x, testable_cast_encode T x,
      identity_apply]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · refine iSup_le fun x => iSup_le fun hx => ?_
    apply le_sup_of_le_right
    rw [iSup_app_left]
    refine le_iSup_of_le x ?_
    rw [iSup_app_left]
    refine le_iSup_of_le hx ?_
    have hbox : app (embed (Behavior.box (T.encode x))) f = app f (embed (T.encode x)) := by
      approximate_completion; exact Behavior.box_apply _ _
    rw [hbox, guardedGraph_row_apply, testable_testOn_encode T x, testable_cast_encode T x,
      identity_apply]

/-- `graphToGuard` recovers `enumGuard` exactly on every `domStates` graph. -/
theorem graphToGuard_guardedGraph {α : Type} (T : DiscreteTestable α) (P : α → Prop)
    (a : Completion) :
    graphToGuard T (guardedGraph T.toTestable (domStates T.toTestable P) a) =
      app (enumGuard T (domStates T.toTestable P)) a := by
  have hto (g : Completion) (x : Behavior) :
      app (graphToGuard T g) (embed x) =
        app (embed (ap T.testOn x))
          (app g (embed (ap (graphSelector T) (ap T.cast x)))) := by
    unfold graphToGuard; approximate_completion; unfold graphToGuardProg; beta
  have hsel (target u : Behavior) (v : Completion) :
      app (pair (embed u) v) (embed (ap (graphSelector T) target)) =
        app (embed (ap (ap (domLookup T) target) u)) v := by
    unfold pair; approximate_completion
    have hp (x y z : Behavior) :
        ap (ap (ap (Algebra.denote Term.pair) x) y) z = ap (ap z x) y := Behavior.pair_apply x y z
    rw [hp]; unfold graphSelector; beta
  apply pure_eq; intro x
  rw [hto, guardedGraph_domStates, enumGuard, guardOp_apply, classifyEnum_apply]
  rcases testable_cases T.toTestable x with hb | ⟨a₀, hv, hc⟩ | ht
  · rw [hb, bot_apply, bot_apply, bot_apply]
  · rw [hv, hc, identity_apply, identity_apply, domStates_lookup, iSup_app_embed]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun b => ?_
      rw [iSup_app_embed]
      refine iSup_le fun hb => ?_
      rw [hsel, domLookup_encode]
      split
      next heq => subst heq; rw [identity_apply, ite_eq_left hb, identity_apply]
      next => rw [bot_apply]; exact embed_bot_le _
    · split
      next ha0 =>
        rw [identity_apply]
        refine le_iSup_of_le a₀ ?_
        rw [iSup_app_embed]
        refine le_iSup_of_le ha0 ?_
        rw [hsel, domLookup_encode, ite_eq_left rfl, identity_apply]
      next => rw [bot_apply]; exact embed_bot_le _
  · rw [ht, top_apply, top_apply, top_apply]

/-- Guarded graph order coincides with function-guard order. -/
theorem guardedGraph_le_iff {α : Type} (T : DiscreteTestable α) (P : α → Prop)
    {a b : Completion} :
    guardedGraph T.toTestable (domStates T.toTestable P) a ≤
      guardedGraph T.toTestable (domStates T.toTestable P) b ↔
      app (enumGuard T (domStates T.toTestable P)) a ≤
        app (enumGuard T (domStates T.toTestable P)) b := by
  constructor
  · intro h
    rw [← graphToGuard_guardedGraph T P a, ← graphToGuard_guardedGraph T P b]
    exact app_mono le_rfl h
  · intro h
    rw [enumGuard, (classifies_domStates T P).guard_le_iff] at h
    rw [guardedGraph_domStates, guardedGraph_domStates]
    exact iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le x (le_iSup_of_le hx (app_mono le_rfl (h x hx)))

/-- Unguarded graph projection `A (S PAIR a)` fails to reflect `Acc`-order when
`Acc` is empty, because `domPartials` retains `box ⊥`. -/
theorem unguarded_graph_partials_counterexample :
    let A := domStates DiscreteTestable.nat.toTestable (fun _ => False)
    ¬ app A (app (app S PAIR) (app K I)) ≤ app A (app (app S PAIR) BOT) := by
  intro A h
  have hbot_valid : ap Testable.nat.testOn ⊥ = ⊥ := by
    rw [Testable.testOn_apply]
    have h0 : ap natType ⊥ = ⊥ := (natType_fixed_iff ⊥).mpr (.inr (.inl rfl))
    rw [show Testable.nat.cast = natType from rfl, h0]
    exact natTest_bot
  have hbot : embed (Behavior.box ⊥) ≤ A :=
    le_sup_of_le_left (le_iSup_of_le ⊥ (le_iSup_of_le hbot_valid le_rfl))
  have h1 := app_mono (app_mono hbot (le_refl (app (app S PAIR) (app K I)))) (le_refl F)
  have h2 := app_mono h (le_refl F)
  have hbox (f : Completion) : app (embed (Behavior.box ⊥)) f = app f BOT := by
    approximate_completion; exact Behavior.box_apply _ _
  have hbox_all :
      app A (app (app S PAIR) BOT) ≤ ⨆ b : Behavior, pair (embed b) BOT := by
    rw [show A = domPartials Testable.nat ⊔ ⨆ n : ℕ, ⨆ (_ : False), embed (Behavior.box (numeral n))
      from rfl, sup_app]
    refine sup_le ?_ ?_
    · rw [domPartials, enumeration, iSup_app_left]
      refine iSup_le fun b => ?_
      rw [iSup_app_left]
      refine iSup_le fun _ => ?_
      have hb : app (embed (Behavior.box b)) (app (app S PAIR) BOT) =
          app (app (app S PAIR) BOT) (embed b) := by
        approximate_completion; exact Behavior.box_apply _ _
      rw [hb, subs_apply, bot_apply]
      exact le_iSup (fun b : Behavior => pair (embed b) BOT) b
    · rw [iSup_app_left]
      exact iSup_le fun _ => by rw [iSup_app_left]; exact iSup_le fun hf => hf.elim
  have hL : app (app (embed (Behavior.box ⊥)) (app (app S PAIR) (app K I))) F = I := by
    rw [hbox, subs_apply, k_apply]
    change app (pair BOT I) F = I
    unfold pair; approximate_completion
    exact Behavior.pair_false_apply ⊥ (Algebra.denote .identity)
  have hR : app (app A (app (app S PAIR) BOT)) F ≤ BOT := by
    refine (app_mono hbox_all le_rfl).trans ?_
    rw [iSup_app_embed]
    refine iSup_le fun b => ?_
    have hp : app (pair (embed b) BOT) F = BOT := by
      unfold pair; approximate_completion
      exact Behavior.pair_false_apply b ⊥
    rw [hp]
  have hcontr : I ≤ BOT := hL.symm.trans_le (h1.trans (h2.trans hR))
  exact id_ne_bot (le_antisymm ((embed_le_iff _ _).mp hcontr) _root_.bot_le)

/-! ## Acceleration and simulation transport on `enumGuard` -/

/-- Replacing immediate prerequisites `f` by proper ancestors `f ∘ V f` leaves
the induced domain guard unchanged. -/
theorem enumGuard_acceleration {α : Type} (T : DiscreteTestable α) {f : Completion}
    (hf : Additive f) :
    enumGuard T (inductiveSup Set.univ (comp f (app V f))) =
      enumGuard T (inductiveSup Set.univ f) := by
  rw [hf.acceleration]

/-- Antitonicity of `enumGuard` in the prerequisite operator. -/
theorem enumGuard_antitone {α : Type} (T : DiscreteTestable α) {f g : Completion} (h : f ≤ g) :
    enumGuard T (inductiveSup Set.univ g) ≤ enumGuard T (inductiveSup Set.univ f) :=
  app_mono le_rfl (app_mono le_rfl (inductiveSup_antitone h))

/-- Transporting inequalities along an additive simulation `g ∘ h ≤ h ∘ (f ∘ V f)`
that maps canonical boxes by `m`. -/
theorem enumGuard_simulation {α β : Type} (T₁ : DiscreteTestable α) (T₂ : DiscreteTestable β)
    {f g h : Completion} {P₁ : α → Prop} {P₂ : β → Prop} {m : Completion} {φ : α → β}
    (hf : Additive f) (hh : Additive h)
    (hstep : comp g h ≤ comp h (comp f (app V f)))
    (hAf : inductiveSup Set.univ f = domStates T₁.toTestable P₁)
    (hAg : inductiveSup Set.univ g = domStates T₂.toTestable P₂)
    (hm_box : ∀ x : α, app h (embed (Behavior.box (T₁.encode x))) =
      embed (Behavior.box (T₂.encode (φ x))))
    (hm : ∀ x : α, app m (embed (T₁.encode x)) = embed (T₂.encode (φ x)))
    {a b : Completion}
    (hab : app (enumGuard T₂ (inductiveSup Set.univ g)) a ≤
      app (enumGuard T₂ (inductiveSup Set.univ g)) b) :
    app (enumGuard T₁ (inductiveSup Set.univ f)) (comp a m) ≤
      app (enumGuard T₁ (inductiveSup Set.univ f)) (comp b m) := by
  have hsim := hf.simulation_closure hh hstep
  rw [hAf, hAg] at hsim
  rw [hAg, enumGuard, (classifies_domStates T₂ P₂).guard_le_iff] at hab
  rw [hAf, enumGuard, (classifies_domStates T₁ P₁).guard_le_iff]
  intro x hx
  have hmem : embed (Behavior.box (T₂.encode (φ x))) ≤ domStates T₂.toTestable P₂ := by
    rw [← hm_box x]
    exact (app_mono le_rfl ((mem_domStates T₁ P₁ x).mpr hx)).trans hsim
  rw [comp_apply, comp_apply, hm x]
  exact hab (φ x) ((mem_domStates T₂ P₂ (φ x)).mp hmem)

/-! ## Cycle obstruction for `f₁ ⊔ f₂` vs. `H_{f₁} ∘ H_{f₂}` -/

private def isZeroB : Behavior :=
  lam1 (v0 ⋆ cst (Algebra.denote .k) ⋆ (cst (Algebra.denote .k) ⋆ cst Behavior.falseSelector))

private def isOneB : Behavior :=
  lam1 (v0 ⋆ cst Behavior.falseSelector ⋆ cst isZeroB)

private theorem isZeroB_num (n : ℕ) :
    ap isZeroB (num n) = if n = 0 then Algebra.denote .k else Behavior.falseSelector := by
  have h (x : Behavior) :
      ap isZeroB x = ap (ap x (Algebra.denote .k)) (ap (Algebra.denote .k) Behavior.falseSelector) := by
    unfold isZeroB; beta
  cases n with
  | zero => rw [h, num, Behavior.k_apply]; rfl
  | succ n => rw [h, num, Behavior.inr_apply, Behavior.k_apply]; simp

private theorem isOneB_num (n : ℕ) :
    ap isOneB (num n) = if n = 1 then Algebra.denote .k else Behavior.falseSelector := by
  have h (x : Behavior) : ap isOneB x = ap (ap x Behavior.falseSelector) isZeroB := by
    unfold isOneB; beta
  cases n with
  | zero => rw [h, num, Behavior.k_apply]; rfl
  | succ n =>
    rw [h, num, Behavior.inr_apply, isZeroB_num]
    cases n with
    | zero => rfl
    | succ n => simp

private def rel01 (i n : ℕ) : Prop := i = 0 ∧ n = 1
private def rel10 (i n : ℕ) : Prop := i = 1 ∧ n = 0

private def edge01 : Behavior :=
  lam2 (cst isOneB ⋆ v1 ⋆ (cst isZeroB ⋆ v0) ⋆ cst Behavior.falseSelector)

private def edge10 : Behavior :=
  lam2 (cst isZeroB ⋆ v1 ⋆ (cst isOneB ⋆ v0) ⋆ cst Behavior.falseSelector)

private theorem computesChild_01 : ComputesChild edge01 rel01 := by
  intro n i
  have h : ap (ap edge01 (num n)) (num i) =
      ap (ap (ap isOneB (num n)) (ap isZeroB (num i))) Behavior.falseSelector := by
    unfold edge01; beta
  rw [h, isOneB_num, isZeroB_num]
  by_cases hn : n = 1 <;> by_cases hi : i = 0
  · rw [ite_eq_left hn, ite_eq_left hi, Behavior.k_apply, ite_eq_left ⟨hi, hn⟩]
  · rw [ite_eq_left hn, ite_eq_right hi, Behavior.k_apply, ite_eq_right (fun hc => hi hc.1)]
  · rw [ite_eq_right hn, Behavior.falseSelector_apply, ite_eq_right (fun hc => hn hc.2)]
  · rw [ite_eq_right hn, Behavior.falseSelector_apply, ite_eq_right (fun hc => hn hc.2)]

private theorem computesChild_10 : ComputesChild edge10 rel10 := by
  intro n i
  have h : ap (ap edge10 (num n)) (num i) =
      ap (ap (ap isZeroB (num n)) (ap isOneB (num i))) Behavior.falseSelector := by
    unfold edge10; beta
  rw [h, isZeroB_num, isOneB_num]
  by_cases hn : n = 0 <;> by_cases hi : i = 1
  · rw [ite_eq_left hn, ite_eq_left hi, Behavior.k_apply, ite_eq_left ⟨hi, hn⟩]
  · rw [ite_eq_left hn, ite_eq_right hi, Behavior.k_apply, ite_eq_right (fun hc => hi hc.1)]
  · rw [ite_eq_right hn, Behavior.falseSelector_apply, ite_eq_right (fun hc => hn hc.2)]
  · rw [ite_eq_right hn, Behavior.falseSelector_apply, ite_eq_right (fun hc => hn hc.2)]

private theorem wf_rel01 : WellFounded rel01 := by
  constructor; intro n
  constructor; intro i hi
  rcases hi with ⟨rfl, _⟩
  constructor; intro j hj
  rcases hj with ⟨_, h⟩
  omega

private theorem wf_rel10 : WellFounded rel10 := by
  constructor; intro n
  constructor; intro i hi
  rcases hi with ⟨rfl, _⟩
  constructor; intro j hj
  rcases hj with ⟨_, h⟩
  omega

private theorem not_acc_union_0 : ¬ Acc (fun i n => rel01 i n ∨ rel10 i n) 0 := by
  have h : ∀ n, Acc (fun i n => rel01 i n ∨ rel10 i n) n → n ≠ 0 ∧ n ≠ 1 := by
    intro n ha
    induction ha with
    | intro x _ ih =>
      constructor
      · rintro rfl; exact (ih 1 (.inr ⟨rfl, rfl⟩)).2 rfl
      · rintro rfl; exact (ih 0 (.inl ⟨rfl, rfl⟩)).1 rfl
  exact fun ha => (h 0 ha).1 rfl

/-- Two well-founded additive prerequisite operators whose union forms a 2-cycle:
`A_{f₁ ⊔ f₂} < A_{f₁} ⊓ A_{f₂}` and `H_{f₁ ⊔ f₂} < H_{f₁} ∘ H_{f₂}`. -/
theorem cycle_union_counterexample :
    ∃ f₁ f₂ : Completion, Additive f₁ ∧ Additive f₂ ∧
      inductiveSup Set.univ (f₁ ⊔ f₂) <
        inductiveSup Set.univ f₁ ⊓ inductiveSup Set.univ f₂ ∧
      enumGuard DiscreteTestable.nat (inductiveSup Set.univ (f₁ ⊔ f₂)) <
        comp (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₁))
          (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₂)) := by
  let e12 := lam2 (cst edge01 ⋆ v1 ⋆ v0 ⋆ cst (Algebra.denote .k) ⋆ (cst edge10 ⋆ v1 ⋆ v0))
  have he12 : ComputesChild e12 (fun i n => rel01 i n ∨ rel10 i n) := by
    intro n i
    have h : ap (ap e12 (num n)) (num i) =
        ap (ap (ap (ap edge01 (num n)) (num i)) (Algebra.denote .k))
          (ap (ap edge10 (num n)) (num i)) := by
      unfold e12; beta
    rw [h, computesChild_01, computesChild_10]
    by_cases h1 : rel01 i n
    · rw [ite_eq_left h1, Behavior.k_apply, ite_eq_left (.inl h1)]
    · by_cases h2 : rel10 i n
      · rw [ite_eq_right h1, Behavior.falseSelector_apply, ite_eq_left h2, ite_eq_left (.inr h2)]
      · rw [ite_eq_right h1, Behavior.falseSelector_apply, ite_eq_right h2,
          ite_eq_right (fun hc => hc.elim h1 h2)]
  let f₁ := embed (bind (Reach.transition edge01))
  let f₂ := embed (bind (Reach.transition edge10))
  have hf1 : Additive f₁ := bind_additive _
  have hf2 : Additive f₂ := bind_additive _
  have hA1 : inductiveSup Set.univ f₁ = domStates DiscreteTestable.nat.toTestable (fun _ => True) := by
    change wellFoundedPart (Reach.transition edge01) = _
    rw [Reach.wellFoundedPart_transition computesChild_01, reach_states_eq_domStates]
    congr 1; funext n; exact propext ⟨fun _ => trivial, fun _ => wf_rel01.apply n⟩
  have hA2 : inductiveSup Set.univ f₂ = domStates DiscreteTestable.nat.toTestable (fun _ => True) := by
    change wellFoundedPart (Reach.transition edge10) = _
    rw [Reach.wellFoundedPart_transition computesChild_10, reach_states_eq_domStates]
    congr 1; funext n; exact propext ⟨fun _ => trivial, fun _ => wf_rel10.apply n⟩
  have hU_le : inductiveSup Set.univ (f₁ ⊔ f₂) ≤ wellFoundedPart (Reach.transition e12) := by
    rw [Reach.wellFoundedPart_transition he12]
    apply sInf_le
    intro y _ hy
    rw [sup_app, sup_le_iff] at hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    have hb1 : embed (ap (bind (Reach.transition edge01)) b.val) ≤
        Reach.states (fun i n => rel01 i n ∨ rel10 i n) :=
      (embed_app_le le_rfl b.property).trans hy.1
    have hb2 : embed (ap (bind (Reach.transition edge10)) b.val) ≤
        Reach.states (fun i n => rel01 i n ∨ rel10 i n) :=
      (embed_app_le le_rfl b.property).trans hy.2
    rw [bind_apply] at hb1 hb2
    refine ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans (boox_le ?_ ?_)
    · intro ht
      rw [ht, Behavior.top_apply] at hb1
      exact Reach.states_proper _ hb1
    · intro x hx
      have ht1 : embed (ap (Reach.transition edge01) x) ≤
          Reach.states (fun i n => rel01 i n ∨ rel10 i n) :=
        ((embed_le_iff _ _).mpr (by
          have := Behavior.app_mono hx (le_refl (Reach.transition edge01))
          rwa [Behavior.box_apply] at this)).trans hb1
      have ht2 : embed (ap (Reach.transition edge10) x) ≤
          Reach.states (fun i n => rel01 i n ∨ rel10 i n) :=
        ((embed_le_iff _ _).mpr (by
          have := Behavior.app_mono hx (le_refl (Reach.transition edge10))
          rwa [Behavior.box_apply] at this)).trans hb2
      rw [Reach.transition_apply] at ht1 ht2
      rcases Reach.cases_code x with hp | ⟨n, hv, hn⟩ | ht
      · exact le_sup_of_le_left (le_iSup_of_le x (le_iSup_of_le hp le_rfl))
      · have hh1 : embed (ap (Reach.transition edge01) (num n)) ≤
            Reach.states (fun i n => rel01 i n ∨ rel10 i n) := by
          rw [Reach.transition_apply, Reach.valid_num, Reach.code_num, ← hv, ← hn]; exact ht1
        have hh2 : embed (ap (Reach.transition edge10) (num n)) ≤
            Reach.states (fun i n => rel01 i n ∨ rel10 i n) := by
          rw [Reach.transition_apply, Reach.valid_num, Reach.code_num, ← hv, ← hn]; exact ht2
        have ha : Acc (fun i n => rel01 i n ∨ rel10 i n) n := Acc.intro n fun i hi => by
          rcases hi with h1 | h2
          · exact (Reach.mem_states i).mp ((Reach.transition_le computesChild_01 n _).mp hh1 i h1)
          · exact (Reach.mem_states i).mp ((Reach.transition_le computesChild_10 n _).mp hh2 i h2)
        exact ((embed_le_iff _ _).mpr (Behavior.app_mono le_rfl
          ((natType_isClosure.extensive x).trans_eq hn))).trans ((Reach.mem_states n).mpr ha)
      · rw [ht, Behavior.top_apply] at ht1
        exact (Reach.states_proper _ ht1).elim
  have hleA : inductiveSup Set.univ (f₁ ⊔ f₂) ≤ inductiveSup Set.univ f₁ ⊓ inductiveSup Set.univ f₂ :=
    le_inf (inductiveSup_antitone le_sup_left) (inductiveSup_antitone le_sup_right)
  have hneA : inductiveSup Set.univ (f₁ ⊔ f₂) ≠ inductiveSup Set.univ f₁ ⊓ inductiveSup Set.univ f₂ := by
    intro heq
    have h0 : embed (Behavior.box (num 0)) ≤ inductiveSup Set.univ f₁ ⊓ inductiveSup Set.univ f₂ := by
      rw [hA1, hA2, inf_idem]
      have hm := (mem_domStates DiscreteTestable.nat (fun _ => True) 0).mpr trivial
      simpa only [DiscreteTestable.nat, Testable.nat, Reach.numeral_eq] using hm
    rw [← heq] at h0
    have h0' := h0.trans hU_le
    rw [Reach.wellFoundedPart_transition he12] at h0'
    exact not_acc_union_0 ((Reach.mem_states 0).mp h0')
  have hcompH :
      comp (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₁))
        (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₂)) =
        enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₁) := by
    rw [hA1, hA2]
    unfold enumGuard
    exact (classifies_domStates DiscreteTestable.nat (fun _ => True)).guard_idem
  have hleH : enumGuard DiscreteTestable.nat (inductiveSup Set.univ (f₁ ⊔ f₂)) ≤
      comp (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₁))
        (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₂)) := by
    rw [hcompH]
    exact enumGuard_antitone _ le_sup_left
  have hneH : enumGuard DiscreteTestable.nat (inductiveSup Set.univ (f₁ ⊔ f₂)) ≠
      comp (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₁))
        (enumGuard DiscreteTestable.nat (inductiveSup Set.univ f₂)) := by
    intro heq
    have h0 := congrArg (fun g => app (app g (app K I)) (embed (num 0))) heq
    rw [hcompH, hA1] at h0
    have hR : app (app (enumGuard DiscreteTestable.nat
        (domStates DiscreteTestable.nat.toTestable (fun _ => True))) (app K I)) (embed (num 0)) = I := by
      unfold enumGuard
      have hg := (classifies_domStates DiscreteTestable.nat (fun _ => True)).guard_apply_encode
        (app K I) (x := 0) trivial
      change app (app (guardOp natType (app (embed (classifyEnum DiscreteTestable.nat))
        (domStates DiscreteTestable.nat.toTestable (fun _ => True)))) (app K I))
        (embed (numeral 0)) = app (app K I) (embed (numeral 0)) at hg
      rw [Reach.numeral_eq, k_apply] at hg
      exact hg
    rw [hR] at h0
    have hL : app (app (enumGuard DiscreteTestable.nat (inductiveSup Set.univ (f₁ ⊔ f₂)))
        (app K I)) (embed (num 0)) ≤ BOT := by
      refine (app_mono (app_mono (app_mono le_rfl (app_mono le_rfl hU_le)) le_rfl) le_rfl).trans ?_
      rw [Reach.wellFoundedPart_transition he12, reach_states_eq_domStates]
      change app (app (guardOp DiscreteTestable.nat.cast
        (app (embed (classifyEnum DiscreteTestable.nat))
          (domStates DiscreteTestable.nat.toTestable (Acc fun i n => rel01 i n ∨ rel10 i n))))
        (app K I)) (embed (num 0)) ≤ BOT
      rw [guardOp_apply, classifyEnum_apply]
      have h0eq : num 0 = DiscreteTestable.nat.encode 0 := (Reach.numeral_eq 0).symm
      rw [h0eq, testable_testOn_encode DiscreteTestable.nat.toTestable 0,
        testable_cast_encode DiscreteTestable.nat.toTestable 0, identity_apply,
        domStates_lookup, ite_eq_right not_acc_union_0, bot_apply]
    rw [h0] at hL
    exact id_ne_bot (le_antisymm ((embed_le_iff _ _).mp hL) _root_.bot_le)
  exact ⟨f₁, f₂, hf1, hf2, lt_of_le_of_ne hleA hneA, lt_of_le_of_ne hleH hneH⟩

/-! ## No-go theorems for extensional well-foundedness combinators -/

namespace NoGo

/-- Pure cell returning `v` at `(num i, num j)` and `⊥` at other numeral pairs. -/
private def cellVal (i j : ℕ) (v : Behavior) : Behavior :=
  lam2 (cst (domLookup DiscreteTestable.nat) ⋆ cst (num i) ⋆ v1 ⋆
    (cst (domLookup DiscreteTestable.nat) ⋆ cst (num j) ⋆ v0 ⋆ cst v))

private theorem cellVal_apply (i j : ℕ) (v x y : Behavior) :
    ap (ap (cellVal i j v) x) y =
      ap (ap (ap (domLookup DiscreteTestable.nat) (num i)) x)
        (ap (ap (ap (domLookup DiscreteTestable.nat) (num j)) y) v) := by
  unfold cellVal; beta

private theorem cellVal_num (i j a b : ℕ) (v : Behavior) :
    ap (ap (cellVal i j v) (num a)) (num b) =
      if i = a ∧ j = b then v else ⊥ := by
  rw [cellVal_apply, ← Reach.numeral_eq i, ← Reach.numeral_eq a, ← Reach.numeral_eq j,
    ← Reach.numeral_eq b]
  have h1 := domLookup_encode DiscreteTestable.nat i a
  have h2 := domLookup_encode DiscreteTestable.nat j b
  change ap (ap (domLookup DiscreteTestable.nat) (numeral i)) (numeral a) = _ at h1
  change ap (ap (domLookup DiscreteTestable.nat) (numeral j)) (numeral b) = _ at h2
  rw [h1, h2]
  by_cases hi : i = a
  · by_cases hj : j = b
    · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, Behavior.identity_apply,
        Behavior.identity_apply]
    · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right (fun hc => hj hc.2),
        Behavior.bot_apply, Behavior.identity_apply]
  · rw [ite_eq_right hi, Behavior.bot_apply, ite_eq_right (fun hc => hi hc.1)]

/-- A completed extensional relation in semiboolean `{BOT, I}` encoding. -/
def RepresentsSemi (R : ℕ → ℕ → Prop) (r : Completion) : Prop :=
  ∀ i j : ℕ, app (app r (embed (num i))) (embed (num j)) =
    @ite _ (R i j) (Classical.propDecidable _) I BOT

/-- A completed extensional relation in total Boolean `{K, F}` encoding. -/
def RepresentsBool (R : ℕ → ℕ → Prop) (r : Completion) : Prop :=
  ∀ i j : ℕ, app (app r (embed (num i))) (embed (num j)) =
    @ite _ (R i j) (Classical.propDecidable _) K F

private def finiteChain : ℕ → Behavior
  | 0 => ⊥
  | n + 1 => finiteChain n ⊔ cellVal (n + 1) n (Algebra.denote .identity)

private theorem finiteChain_mono : Monotone finiteChain := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact le_sup_left

private theorem finiteChain_num (n i j : ℕ) :
    ap (ap (finiteChain n) (num i)) (num j) =
      if i = j + 1 ∧ j < n then Algebra.denote .identity else ⊥ := by
  induction n with
  | zero => simp [finiteChain, Behavior.bot_apply]
  | succ n ih =>
    rw [finiteChain, Behavior.sup_app, Behavior.sup_app, ih, cellVal_num]
    by_cases h1 : i = j + 1 ∧ j < n
    · have h2 : i = j + 1 ∧ j < n + 1 := ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
      have h3 : ¬ (n + 1 = i ∧ n = j) := by omega
      rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h2, sup_bot_eq]
    · by_cases h3 : n + 1 = i ∧ n = j
      · have h2 : i = j + 1 ∧ j < n + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h3, ite_eq_left h2, bot_sup_eq]
      · have h2 : ¬ (i = j + 1 ∧ j < n + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, sup_idem]

private theorem wf_finiteChain (n : ℕ) : WellFounded (fun i j : ℕ => i = j + 1 ∧ j < n) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun j => n - j)) ?_ (InvImage.wf _ wellFounded_lt)
  intro i j ⟨hi, hj⟩
  change n - i < n - j
  omega

private theorem not_wf_infChain : ¬ WellFounded (fun i j : ℕ => i = j + 1) := by
  intro hw
  have h : ∀ n, Acc (fun i j : ℕ => i = j + 1) n → False := by
    intro n ha
    induction ha with
    | intro x _ ih => exact ih (x + 1) rfl
  exact h 0 (hw.apply 0)

/-- No combinator in `Completion` separates well-founded from ill-founded
extensional relations in semiboolean `WF` polarity (violates monotonicity). -/
theorem no_semi_wf :
    ¬ ∃ W : Completion, ∀ (R : ℕ → ℕ → Prop) (r : Completion),
      RepresentsSemi R r →
      (WellFounded R → app W r = I) ∧ (¬ WellFounded R → app W r = BOT) := by
  rintro ⟨W, hW⟩
  have hEmpty : RepresentsSemi (fun _ _ => False) BOT := by
    intro i j; simp [bot_apply]
  have hLoop : RepresentsSemi (fun i j => i = 0 ∧ j = 0)
      (embed (cellVal 0 0 (Algebra.denote .identity))) := by
    intro i j
    rw [app_embed, app_embed, cellVal_num]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (0 = i ∧ 0 = j) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp [h, h']
  have hwfE : WellFounded (fun _ _ : ℕ => False) :=
    ⟨fun n => ⟨n, fun _ h => h.elim⟩⟩
  have hnwfL : ¬ WellFounded (fun i j : ℕ => i = 0 ∧ j = 0) := by
    intro hw
    have h : ∀ n, Acc (fun i j : ℕ => i = 0 ∧ j = 0) n → n ≠ 0 := by
      intro n ha; induction ha with | intro x _ ih => rintro rfl; exact ih 0 ⟨rfl, rfl⟩ rfl
    exact h 0 (hw.apply 0) rfl
  have h1 := (hW _ _ hEmpty).1 hwfE
  have h2 := (hW _ _ hLoop).2 hnwfL
  have hle : I ≤ BOT :=
    h1.symm.trans_le ((app_mono (le_refl W) (embed_bot_le _)).trans_eq h2)
  exact id_ne_bot (le_antisymm ((embed_le_iff _ _).mp hle) _root_.bot_le)

/-- No combinator in `Completion` separates ill-founded from well-founded
extensional relations in semiboolean `NWF` polarity (violates Scott continuity). -/
theorem no_semi_nwf :
    ¬ ∃ W : Completion, ∀ (R : ℕ → ℕ → Prop) (r : Completion),
      RepresentsSemi R r →
      (¬ WellFounded R → app W r = I) ∧ (WellFounded R → app W r = BOT) := by
  rintro ⟨W, hW⟩
  let rInf : Completion := ⨆ n : ℕ, embed (finiteChain n)
  have hFin (n : ℕ) : RepresentsSemi (fun i j => i = j + 1 ∧ j < n) (embed (finiteChain n)) := by
    intro i j
    rw [app_embed, app_embed, finiteChain_num]
    by_cases h : i = j + 1 ∧ j < n <;> simp [h]
  have hInf : RepresentsSemi (fun i j => i = j + 1) rInf := by
    intro i j
    rw [show rInf = ⨆ n, embed (finiteChain n) from rfl, iSup_app_embed, iSup_app_embed]
    by_cases h : i = j + 1
    · rw [ite_eq_left h]
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · rw [app_embed, app_embed, finiteChain_num]
        split <;> [exact le_rfl; exact embed_bot_le _]
      · refine le_iSup_of_le (j + 1) ?_
        rw [app_embed, app_embed, finiteChain_num, ite_eq_left ⟨h, Nat.lt_succ_self j⟩]
    · rw [ite_eq_right h]
      refine le_antisymm (iSup_le fun n => ?_) (embed_bot_le _)
      rw [app_embed, app_embed, finiteChain_num, ite_eq_right (fun hc => h hc.1)]
  have hcont : app W rInf = ⨆ n : ℕ, app W (embed (finiteChain n)) := by
    have h0 : app (⨆ w : Below W, embed w.val) (⨆ n : ℕ, embed (finiteChain n)) =
        ⨆ w : Below W, ⨆ n : ℕ, embed (ap w.val (finiteChain n)) :=
      app_iSup_embed _ _ (below_directed W) finiteChain_mono.directed_le
    rw [iSup_embed_below W] at h0
    rw [show rInf = ⨆ n : ℕ, embed (finiteChain n) from rfl, h0, iSup_comm]
    refine iSup_congr fun n => ?_
    rw [app_left]
  have h1 := (hW _ _ hInf).1 not_wf_infChain
  have h2 (n : ℕ) := (hW _ _ (hFin n)).2 (wf_finiteChain n)
  rw [hcont] at h1
  have hle : I ≤ BOT := by
    rw [← h1]
    exact iSup_le fun n => (h2 n).le
  exact id_ne_bot (le_antisymm ((embed_le_iff _ _).mp hle) _root_.bot_le)

private def falseRow (i : ℕ) : ℕ → Behavior
  | 0 => ⊥
  | m + 1 => falseRow i m ⊔ cellVal i m Behavior.falseSelector

private theorem falseRow_num (i m a b : ℕ) :
    ap (ap (falseRow i m) (num a)) (num b) =
      if a = i ∧ b < m then Behavior.falseSelector else ⊥ := by
  induction m with
  | zero => simp [falseRow, Behavior.bot_apply]
  | succ m ih =>
    rw [falseRow, Behavior.sup_app, Behavior.sup_app, ih, cellVal_num]
    by_cases h1 : a = i ∧ b < m
    · have h2 : a = i ∧ b < m + 1 := ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
      have h3 : ¬ (i = a ∧ m = b) := by omega
      rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h2, sup_bot_eq]
    · by_cases h3 : i = a ∧ m = b
      · have h2 : a = i ∧ b < m + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h3, ite_eq_left h2, bot_sup_eq]
      · have h2 : ¬ (a = i ∧ b < m + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, sup_idem]

private def falseCol (j : ℕ) : ℕ → Behavior
  | 0 => ⊥
  | m + 1 => falseCol j m ⊔ cellVal m j Behavior.falseSelector

private theorem falseCol_num (j m a b : ℕ) :
    ap (ap (falseCol j m) (num a)) (num b) =
      if a < m ∧ b = j then Behavior.falseSelector else ⊥ := by
  induction m with
  | zero => simp [falseCol, Behavior.bot_apply]
  | succ m ih =>
    rw [falseCol, Behavior.sup_app, Behavior.sup_app, ih, cellVal_num]
    by_cases h1 : a < m ∧ b = j
    · have h2 : a < m + 1 ∧ b = j := ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
      have h3 : ¬ (m = a ∧ j = b) := by omega
      rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h2, sup_bot_eq]
    · by_cases h3 : m = a ∧ j = b
      · have h2 : a < m + 1 ∧ b = j := by omega
        rw [ite_eq_right h1, ite_eq_left h3, ite_eq_left h2, bot_sup_eq]
      · have h2 : ¬ (a < m + 1 ∧ b = j) := by omega
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, sup_idem]

private def falseGrid : ℕ → Behavior
  | 0 => ⊥
  | n + 1 => falseGrid n ⊔ falseRow n (n + 1) ⊔ falseCol n n

private theorem falseGrid_mono : Monotone falseGrid := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact le_sup_left.trans le_sup_left

private theorem falseGrid_num (n a b : ℕ) :
    ap (ap (falseGrid n) (num a)) (num b) =
      if a < n ∧ b < n then Behavior.falseSelector else ⊥ := by
  induction n with
  | zero => simp [falseGrid, Behavior.bot_apply]
  | succ n ih =>
    rw [falseGrid, Behavior.sup_app, Behavior.sup_app, Behavior.sup_app, Behavior.sup_app,
      ih, falseRow_num, falseCol_num]
    by_cases h : a < n + 1 ∧ b < n + 1
    · rw [ite_eq_left h]
      by_cases h1 : a < n ∧ b < n
      · rw [ite_eq_left h1]
        have h2 : ¬ (a = n ∧ b < n + 1) := by omega
        have h3 : ¬ (a < n ∧ b = n) := by omega
        rw [ite_eq_right h2, ite_eq_right h3, sup_bot_eq, sup_bot_eq]
      · by_cases h2 : a = n ∧ b < n + 1
        · rw [ite_eq_right h1, ite_eq_left h2]
          have h3 : ¬ (a < n ∧ b = n) := by omega
          rw [ite_eq_right h3, bot_sup_eq, sup_bot_eq]
        · have h3 : a < n ∧ b = n := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, sup_idem, bot_sup_eq]
    · have h1 : ¬ (a < n ∧ b < n) := by omega
      have h2 : ¬ (a = n ∧ b < n + 1) := by omega
      have h3 : ¬ (a < n ∧ b = n) := by omega
      rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, sup_idem, sup_idem]

private theorem falseRow_le (i m : ℕ) {r : Completion}
    (h : ∀ j, j < m → embed (cellVal i j Behavior.falseSelector) ≤ r) :
    embed (falseRow i m) ≤ r := by
  induction m with
  | zero => exact embed_bot_le _
  | succ m ih =>
    rw [falseRow, embed_sup]
    exact sup_le (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h m (Nat.lt_succ_self m))

private theorem falseCol_le (j m : ℕ) {r : Completion}
    (h : ∀ i, i < m → embed (cellVal i j Behavior.falseSelector) ≤ r) :
    embed (falseCol j m) ≤ r := by
  induction m with
  | zero => exact embed_bot_le _
  | succ m ih =>
    rw [falseCol, embed_sup]
    exact sup_le (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h m (Nat.lt_succ_self m))

private theorem falseGrid_le (n : ℕ) {r : Completion}
    (h : ∀ i j, i < n → j < n → embed (cellVal i j Behavior.falseSelector) ≤ r) :
    embed (falseGrid n) ≤ r := by
  induction n with
  | zero => exact embed_bot_le _
  | succ n ih =>
    rw [falseGrid, embed_sup, embed_sup]
    exact sup_le (sup_le (ih fun i j hi hj => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
      (falseRow_le n (n + 1) fun j hj => h n j (Nat.lt_succ_self n) hj))
      (falseCol_le n n fun i hi => h i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n))

private theorem not_k_le_f : ¬ K ≤ F := by
  intro h
  have hh := app_mono (app_mono h (le_refl TOP)) (le_refl BOT)
  rw [k_apply] at hh
  have hf : app (app F TOP) BOT = BOT := by
    approximate_completion; exact Behavior.falseSelector_apply _ _
  rw [hf] at hh
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) hh))

private theorem not_f_le_k : ¬ F ≤ K := by
  intro h
  have hh := app_mono (app_mono h (le_refl BOT)) (le_refl TOP)
  rw [k_apply] at hh
  have hf : app (app F BOT) TOP = TOP := by
    approximate_completion; exact Behavior.falseSelector_apply _ _
  rw [hf] at hh
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) hh))

/-- Neither total Boolean `WF` nor `NWF` is realizable in `Completion` (both
violate Scott continuity via finite partial approximations `falseGrid n`). -/
theorem no_bool_wf_or_nwf (pos neg : Completion) (hne : ¬ pos ≤ neg) :
    ¬ ∃ W : Completion, ∀ (R : ℕ → ℕ → Prop) (r : Completion),
      RepresentsBool R r →
      (WellFounded R → app W r = pos) ∧ (¬ WellFounded R → app W r = neg) := by
  rintro ⟨W, hW⟩
  let rEmpty : Completion := ⨆ n : ℕ, embed (falseGrid n)
  have hEmpty : RepresentsBool (fun _ _ => False) rEmpty := by
    intro i j
    rw [show rEmpty = ⨆ n, embed (falseGrid n) from rfl, iSup_app_embed, iSup_app_embed,
      ite_eq_right id]
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · rw [app_embed, app_embed, falseGrid_num]
      split <;> [exact le_rfl; exact embed_bot_le _]
    · refine le_iSup_of_le (max i j + 1) ?_
      rw [app_embed, app_embed, falseGrid_num, ite_eq_left ⟨by omega, by omega⟩]
  have hwfE : WellFounded (fun _ _ : ℕ => False) := ⟨fun n => ⟨n, fun _ h => h.elim⟩⟩
  have hExt (n : ℕ) : ∃ rL : Completion, embed (falseGrid n) ≤ rL ∧
      RepresentsBool (fun i j => i = n ∧ j = n) rL := by
    refine ⟨⨆ i : ℕ, ⨆ j : ℕ, embed (cellVal i j
      (if i = n ∧ j = n then Algebra.denote .k else Behavior.falseSelector)), ?_, ?_⟩
    · refine falseGrid_le n fun i j hi hj => ?_
      have hne' : ¬ (i = n ∧ j = n) := by omega
      refine le_iSup_of_le i (le_iSup_of_le j ?_)
      rw [ite_eq_right hne']
    · intro i j
      rw [iSup_app_embed, iSup_app_embed]
      by_cases h : i = n ∧ j = n
      · rw [ite_eq_left h]
        refine le_antisymm (iSup_le fun a => ?_) ?_
        · rw [iSup_app_embed, iSup_app_embed]
          refine iSup_le fun b => ?_
          rw [app_embed, app_embed, cellVal_num]
          split
          next hab => rcases hab with ⟨rfl, rfl⟩; rw [ite_eq_left h]
          next => exact embed_bot_le _
        · refine le_iSup_of_le i ?_
          rw [iSup_app_embed, iSup_app_embed]
          refine le_iSup_of_le j ?_
          rw [app_embed, app_embed, cellVal_num, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right h]
        refine le_antisymm (iSup_le fun a => ?_) ?_
        · rw [iSup_app_embed, iSup_app_embed]
          refine iSup_le fun b => ?_
          rw [app_embed, app_embed, cellVal_num]
          split
          next hab => rcases hab with ⟨rfl, rfl⟩; rw [ite_eq_right h]
          next => exact embed_bot_le _
        · refine le_iSup_of_le i ?_
          rw [iSup_app_embed, iSup_app_embed]
          refine le_iSup_of_le j ?_
          rw [app_embed, app_embed, cellVal_num, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h]
  have hnwf (n : ℕ) : ¬ WellFounded (fun i j : ℕ => i = n ∧ j = n) := by
    intro hw
    have h : ∀ k, Acc (fun i j : ℕ => i = n ∧ j = n) k → k ≠ n := by
      intro k ha
      induction ha with
      | intro x _ ih =>
        intro hx
        subst hx
        exact ih x ⟨rfl, rfl⟩ rfl
    exact h n (hw.apply n) rfl
  have hcont : app W rEmpty = ⨆ n : ℕ, app W (embed (falseGrid n)) := by
    have h0 : app (⨆ w : Below W, embed w.val) (⨆ n : ℕ, embed (falseGrid n)) =
        ⨆ w : Below W, ⨆ n : ℕ, embed (ap w.val (falseGrid n)) :=
      app_iSup_embed _ _ (below_directed W) falseGrid_mono.directed_le
    rw [iSup_embed_below W] at h0
    rw [show rEmpty = ⨆ n : ℕ, embed (falseGrid n) from rfl, h0, iSup_comm]
    refine iSup_congr fun n => ?_
    rw [app_left]
  have h1 := (hW _ _ hEmpty).1 hwfE
  rw [hcont] at h1
  apply hne
  rw [← h1]
  refine iSup_le fun n => ?_
  obtain ⟨rL, hle, hrep⟩ := hExt n
  exact (app_mono le_rfl hle).trans_eq ((hW _ _ hrep).2 (hnwf n))

theorem no_bool_wf :
    ¬ ∃ W : Completion, ∀ (R : ℕ → ℕ → Prop) (r : Completion),
      RepresentsBool R r →
      (WellFounded R → app W r = K) ∧ (¬ WellFounded R → app W r = F) :=
  no_bool_wf_or_nwf K F not_k_le_f

theorem no_bool_nwf :
    ¬ ∃ W : Completion, ∀ (R : ℕ → ℕ → Prop) (r : Completion),
      RepresentsBool R r →
      (WellFounded R → app W r = F) ∧ (¬ WellFounded R → app W r = K) :=
  no_bool_wf_or_nwf F K not_f_le_k

end NoGo

end Hstar.Observation.Completion
