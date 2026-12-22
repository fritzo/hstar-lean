module

public import Hstar.EGraph.Atlas
import Hstar.Constants
import Mathlib.Data.Fintype.BigOperators

/-!
# Canonical ground Knuth–Bendix distillation for finite extensional E-graphs

Formalizes a simple, directly implementable **cost-blind extensional
canonicalization** algorithm for a finite sound congruence-closed E-graph over
`Term` (`S`, `K`, `J`, `app`):

1. **Decidable simplification order (`termCmp`, `termLt`, `termLt_wf`):**
   Weight-lexicographic order `(termWeight t, left, right)` on `Term` that is
   total, well-founded, subterm-increasing (`termLt_app_left`,
   `termLt_app_right`), and strictly monotone in both arguments of `app`
   (`termLt_app_mono_left`, `termLt_app_mono_right`).
2. **Executable minimum-representative extraction (`extractMin`):**
   `m` bottom-up relaxation passes over the E-nodes of an `m`-class E-graph
   compute the exact global `termLt`-minimal representative `rep c` for every
   reachable class `c : Fin m` (`extractMin_exact`), and the chosen
   representatives are automatically subterm-closed (`extractMin_subterm_closed`).
3. **Zero-critical-pair distilled table (`distillRules`, `distillLookup`):**
   Emitting one binary rewrite `app ta tb → tc` per non-canonical E-node
   `(.app a b, c)` yields a sound (`distillRules_sound`), functional
   (`distillRules_functional`), strictly `termLt`-decreasing, and interreduced
   ground rewrite system: every LHS child and every RHS is irreducible
   (`distillRules_interreduced`), so there are **zero critical pairs**.
4. **One-pass bottom-up completeness and full confluence:**
   - Single-pass bottom-up canonicalization (`canonBottomUp`) maps every term
     represented in class `c` to `rep c` (`canonBottomUp_eq_extractMin`), is
     globally sound (`canonBottomUp_sound`), and is globally idempotent on all
     terms (`canonBottomUp_idem`).
   - Arbitrary-order contextual rewriting (`RewriteStep`) is strongly
     normalizing (`distill_terminates`), confluent (`distill_confluent`), and
     has unique normal form `canonBottomUp (distillLookup G) t`
     (`distill_unique_nf`).
5. **Conflict-free sequential one-pass loading (`loadRulesSeq_distill_eq`):**
   Installing the distilled rules one by one into a strict single-value
   hash-cons constructor table (in any order) succeeds with zero key collisions
   and zero rule mutations, reproducing `distillLookup G` identically.
6. **Exponential DAG compression (`egraph_dag_compression`):**
   An explicit sound congruence-closed E-graph with `n + 4` classes and `n + 5`
   E-nodes represents at least `2^(n + 1)` syntactically distinct terms in one
   class, all collapsed to a single representative in one bottom-up pass.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)

/-! ### 1. Decidable weight-lexicographic simplification order on `Term` -/

/-- Leaf weight of a `Term` (strictly additive on `app`). -/
def termWeight : Term → Nat
  | .s | .k | .j => 1
  | .app f x => termWeight f + termWeight x

theorem termWeight_pos (t : Term) : 1 ≤ termWeight t := by
  induction t with
  | s | k | j => exact le_rfl
  | app _ _ ihf _ => simp only [termWeight]; omega

theorem termWeight_app_left_lt (f x : Term) : termWeight f < termWeight (.app f x) := by
  have hx := termWeight_pos x
  simp only [termWeight]; omega

theorem termWeight_app_right_lt (f x : Term) : termWeight x < termWeight (.app f x) := by
  have hf := termWeight_pos f
  simp only [termWeight]; omega

/-- Recursive weight-lexicographic comparison on `Term`. -/
def termCmp (t₁ t₂ : Term) : Ordering :=
  match compare (termWeight t₁) (termWeight t₂) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
    match t₁, t₂ with
    | .s, .s => .eq
    | .s, _ => .lt
    | _, .s => .gt
    | .k, .k => .eq
    | .k, _ => .lt
    | _, .k => .gt
    | .j, .j => .eq
    | .j, _ => .lt
    | _, .j => .gt
    | .app f₁ x₁, .app f₂ x₂ =>
      match termCmp f₁ f₂ with
      | .eq => termCmp x₁ x₂
      | o => o

/-- Strict weight-lexicographic order on `Term`. -/
def termLt (t₁ t₂ : Term) : Prop :=
  termCmp t₁ t₂ = .lt

/-- Non-strict weight-lexicographic order on `Term`. -/
def termLe (t₁ t₂ : Term) : Prop :=
  termLt t₁ t₂ ∨ t₁ = t₂

instance : DecidableRel termLt := fun a b => inferInstanceAs (Decidable (termCmp a b = .lt))
instance : DecidableRel termLe := fun a b => inferInstanceAs (Decidable (termLt a b ∨ a = b))

private theorem compare_nat_lt_iff {a b : Nat} : compare a b = .lt ↔ a < b := by
  change compareOfLessAndEq a b = .lt ↔ a < b
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; exact ⟨fun h => (by cases h), fun h => (h1 h).elim⟩
    · rw [ite_eq_right h2]; exact ⟨fun h => (by cases h), fun h => (h1 h).elim⟩

private theorem compare_nat_eq_iff {a b : Nat} : compare a b = .eq ↔ a = b := by
  change compareOfLessAndEq a b = .eq ↔ a = b
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · rw [ite_eq_left h1]; exact ⟨fun h => (by cases h), fun h => by omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [ite_eq_right h2]; exact ⟨fun h => (by cases h), fun h => (h2 h).elim⟩

private theorem compare_nat_gt_iff {a b : Nat} : compare a b = .gt ↔ b < a := by
  change compareOfLessAndEq a b = .gt ↔ b < a
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · rw [ite_eq_left h1]; exact ⟨fun h => (by cases h), fun h => by omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; exact ⟨fun h => (by cases h), fun h => by omega⟩
    · rw [ite_eq_right h2]; exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem termCmp_app_of_weight_eq {f₁ x₁ f₂ x₂ : Term}
    (hw : termWeight (.app f₁ x₁) = termWeight (.app f₂ x₂)) :
    termCmp (.app f₁ x₁) (.app f₂ x₂) =
      match termCmp f₁ f₂ with
      | .eq => termCmp x₁ x₂
      | o => o := by
  conv_lhs => unfold termCmp
  rw [compare_nat_eq_iff.mpr hw]
  rfl

private theorem termWeight_leaf_lt_app (u f x : Term) (hu : termWeight u = 1) :
    termWeight u < termWeight (.app f x) := by
  have hf := termWeight_pos f
  have hx := termWeight_pos x
  simp only [termWeight]; omega

private theorem termCmp_lt_of_weight_lt {t₁ t₂ : Term} (h : termWeight t₁ < termWeight t₂) :
    termCmp t₁ t₂ = .lt := by
  unfold termCmp
  rw [compare_nat_lt_iff.mpr h]

private theorem termCmp_gt_of_weight_gt {t₁ t₂ : Term} (h : termWeight t₂ < termWeight t₁) :
    termCmp t₁ t₂ = .gt := by
  unfold termCmp
  rw [compare_nat_gt_iff.mpr h]

theorem termCmp_refl (t : Term) : termCmp t t = .eq := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    rw [termCmp_app_of_weight_eq rfl, ihf, ihx]

theorem termCmp_eq_iff (t₁ t₂ : Term) : termCmp t₁ t₂ = .eq ↔ t₁ = t₂ := by
  constructor
  · intro h
    induction t₁ generalizing t₂ with
    | s =>
      cases t₂ with
      | s => rfl
      | k | j => cases h
      | app f x =>
        rw [termCmp_lt_of_weight_lt (termWeight_leaf_lt_app .s f x rfl)] at h; cases h
    | k =>
      cases t₂ with
      | k => rfl
      | s | j => cases h
      | app f x =>
        rw [termCmp_lt_of_weight_lt (termWeight_leaf_lt_app .k f x rfl)] at h; cases h
    | j =>
      cases t₂ with
      | j => rfl
      | s | k => cases h
      | app f x =>
        rw [termCmp_lt_of_weight_lt (termWeight_leaf_lt_app .j f x rfl)] at h; cases h
    | app f₁ x₁ ihf ihx =>
      cases t₂ with
      | s => rw [termCmp_gt_of_weight_gt (termWeight_leaf_lt_app .s f₁ x₁ rfl)] at h; cases h
      | k => rw [termCmp_gt_of_weight_gt (termWeight_leaf_lt_app .k f₁ x₁ rfl)] at h; cases h
      | j => rw [termCmp_gt_of_weight_gt (termWeight_leaf_lt_app .j f₁ x₁ rfl)] at h; cases h
      | app f₂ x₂ =>
        rcases Nat.lt_trichotomy (termWeight (.app f₁ x₁)) (termWeight (.app f₂ x₂)) with
          hlt | heq | hgt
        · rw [termCmp_lt_of_weight_lt hlt] at h; cases h
        · rw [termCmp_app_of_weight_eq heq] at h
          cases hf : termCmp f₁ f₂ with
          | lt => rw [hf] at h; cases h
          | gt => rw [hf] at h; cases h
          | eq =>
            rw [hf] at h
            exact congrArg₂ Term.app (ihf f₂ hf) (ihx x₂ h)
        · rw [termCmp_gt_of_weight_gt hgt] at h; cases h
  · rintro rfl
    exact termCmp_refl t₁

theorem termCmp_swap (t₁ t₂ : Term) : (termCmp t₁ t₂).swap = termCmp t₂ t₁ := by
  induction t₁ generalizing t₂ with
  | s =>
    cases t₂ with
    | s | k | j => rfl
    | app f x =>
      have hlt := termWeight_leaf_lt_app .s f x rfl
      rw [termCmp_lt_of_weight_lt hlt, termCmp_gt_of_weight_gt hlt]; rfl
  | k =>
    cases t₂ with
    | s | k | j => rfl
    | app f x =>
      have hlt := termWeight_leaf_lt_app .k f x rfl
      rw [termCmp_lt_of_weight_lt hlt, termCmp_gt_of_weight_gt hlt]; rfl
  | j =>
    cases t₂ with
    | s | k | j => rfl
    | app f x =>
      have hlt := termWeight_leaf_lt_app .j f x rfl
      rw [termCmp_lt_of_weight_lt hlt, termCmp_gt_of_weight_gt hlt]; rfl
  | app f₁ x₁ ihf ihx =>
    cases t₂ with
    | s =>
      have hlt := termWeight_leaf_lt_app .s f₁ x₁ rfl
      rw [termCmp_gt_of_weight_gt hlt, termCmp_lt_of_weight_lt hlt]; rfl
    | k =>
      have hlt := termWeight_leaf_lt_app .k f₁ x₁ rfl
      rw [termCmp_gt_of_weight_gt hlt, termCmp_lt_of_weight_lt hlt]; rfl
    | j =>
      have hlt := termWeight_leaf_lt_app .j f₁ x₁ rfl
      rw [termCmp_gt_of_weight_gt hlt, termCmp_lt_of_weight_lt hlt]; rfl
    | app f₂ x₂ =>
      rcases Nat.lt_trichotomy (termWeight (.app f₁ x₁)) (termWeight (.app f₂ x₂)) with
        hlt | heq | hgt
      · rw [termCmp_lt_of_weight_lt hlt, termCmp_gt_of_weight_gt hlt]; rfl
      · rw [termCmp_app_of_weight_eq heq, termCmp_app_of_weight_eq heq.symm]
        have hf := ihf f₂
        cases hcmp : termCmp f₁ f₂ with
        | lt => rw [hcmp] at hf; rw [← hf]; rfl
        | gt => rw [hcmp] at hf; rw [← hf]; rfl
        | eq => rw [hcmp] at hf; rw [← hf]; exact ihx x₂
      · rw [termCmp_gt_of_weight_gt hgt, termCmp_lt_of_weight_lt hgt]; rfl

theorem termLt_irrefl (t : Term) : ¬ termLt t t := by
  unfold termLt; rw [termCmp_refl]; decide

theorem termLt_asymm {t₁ t₂ : Term} (h : termLt t₁ t₂) : ¬ termLt t₂ t₁ := by
  intro h'
  have hswap := termCmp_swap t₁ t₂
  rw [h] at hswap
  unfold termLt at h'
  rw [h'] at hswap
  cases hswap

theorem termLt_total (t₁ t₂ : Term) : termLt t₁ t₂ ∨ t₁ = t₂ ∨ termLt t₂ t₁ := by
  cases h : termCmp t₁ t₂ with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl ((termCmp_eq_iff t₁ t₂).mp h))
  | gt =>
    have hswap := termCmp_swap t₁ t₂
    rw [h] at hswap
    exact Or.inr (Or.inr hswap.symm)

theorem termWeight_le_of_termLt {t₁ t₂ : Term} (h : termLt t₁ t₂) :
    termWeight t₁ ≤ termWeight t₂ := by
  by_contra hgt
  have hlt : termWeight t₂ < termWeight t₁ := by omega
  have hc := termCmp_gt_of_weight_gt hlt
  unfold termLt at h
  rw [hc] at h
  cases h

theorem termLt_of_weight_lt {t₁ t₂ : Term} (h : termWeight t₁ < termWeight t₂) :
    termLt t₁ t₂ :=
  termCmp_lt_of_weight_lt h

theorem termLt_app_left (f x : Term) : termLt f (.app f x) :=
  termLt_of_weight_lt (termWeight_app_left_lt f x)

theorem termLt_app_right (f x : Term) : termLt x (.app f x) :=
  termLt_of_weight_lt (termWeight_app_right_lt f x)

theorem termLt_trans {t₁ t₂ t₃ : Term} (h₁ : termLt t₁ t₂) (h₂ : termLt t₂ t₃) :
    termLt t₁ t₃ := by
  induction t₁ generalizing t₂ t₃ with
  | s =>
    cases t₃ with
    | app f₃ x₃ => exact termLt_of_weight_lt (termWeight_leaf_lt_app .s f₃ x₃ rfl)
    | s =>
      have hw₂ := termWeight_le_of_termLt h₂
      cases t₂ with
      | app f₂ x₂ => have := termWeight_leaf_lt_app .s f₂ x₂ rfl; omega
      | s | k | j => cases h₂
    | k => rfl
    | j => rfl
  | k =>
    cases t₃ with
    | app f₃ x₃ => exact termLt_of_weight_lt (termWeight_leaf_lt_app .k f₃ x₃ rfl)
    | s =>
      have hw₂ := termWeight_le_of_termLt h₂
      cases t₂ with
      | app f₂ x₂ => have := termWeight_leaf_lt_app .s f₂ x₂ rfl; omega
      | s | k | j => cases h₂
    | k =>
      have hw₂ := termWeight_le_of_termLt h₂
      cases t₂ with
      | app f₂ x₂ => have := termWeight_leaf_lt_app .k f₂ x₂ rfl; omega
      | s => cases h₁
      | k => cases h₁
      | j => cases h₂
    | j => rfl
  | j =>
    cases t₃ with
    | app f₃ x₃ => exact termLt_of_weight_lt (termWeight_leaf_lt_app .j f₃ x₃ rfl)
    | s | k | j =>
      have hw₂ := termWeight_le_of_termLt h₂
      cases t₂ with
      | app f₂ x₂ =>
        have hf := termWeight_pos f₂; have hx := termWeight_pos x₂
        simp only [termWeight] at hw₂; omega
      | s | k | j => cases h₁
  | app f₁ x₁ ihf ihx =>
    have hw₁ := termWeight_le_of_termLt h₁
    have hw₂ := termWeight_le_of_termLt h₂
    by_cases hlt : termWeight (.app f₁ x₁) < termWeight t₃
    · exact termLt_of_weight_lt hlt
    · have hw12 : termWeight (.app f₁ x₁) = termWeight t₂ := by omega
      have hw23 : termWeight t₂ = termWeight t₃ := by omega
      have hw13 : termWeight (.app f₁ x₁) = termWeight t₃ := by omega
      cases t₂ with
      | s | k | j =>
        have hf := termWeight_pos f₁; have hx := termWeight_pos x₁
        simp [termWeight] at hw12; omega
      | app f₂ x₂ =>
        cases t₃ with
        | s | k | j =>
          have hf := termWeight_pos f₁; have hx := termWeight_pos x₁
          simp [termWeight] at hw13; omega
        | app f₃ x₃ =>
          unfold termLt at h₁ h₂ ⊢
          rw [termCmp_app_of_weight_eq hw12] at h₁
          rw [termCmp_app_of_weight_eq hw23] at h₂
          rw [termCmp_app_of_weight_eq hw13]
          cases hf₁ : termCmp f₁ f₂ with
          | gt => rw [hf₁] at h₁; cases h₁
          | eq =>
            have hfeq₁ := (termCmp_eq_iff f₁ f₂).mp hf₁
            subst hfeq₁
            rw [hf₁] at h₁
            cases hf₂ : termCmp f₁ f₃ with
            | gt => rw [hf₂] at h₂; cases h₂
            | lt => rfl
            | eq =>
              rw [hf₂] at h₂
              exact ihx h₁ h₂
          | lt =>
            cases hf₂ : termCmp f₂ f₃ with
            | gt => rw [hf₂] at h₂; cases h₂
            | eq =>
              have hfeq₂ := (termCmp_eq_iff f₂ f₃).mp hf₂
              subst hfeq₂
              rw [hf₁]
            | lt =>
              have hf13 : termCmp f₁ f₃ = .lt := ihf hf₁ hf₂
              rw [hf13]

theorem termLt_app_mono_left {f₁ f₂ : Term} (h : termLt f₁ f₂) (x : Term) :
    termLt (.app f₁ x) (.app f₂ x) := by
  have hw := termWeight_le_of_termLt h
  by_cases hlt : termWeight f₁ < termWeight f₂
  · exact termLt_of_weight_lt (by simp [termWeight]; omega)
  · have heq : termWeight (.app f₁ x) = termWeight (.app f₂ x) := by simp [termWeight]; omega
    unfold termLt
    rw [termCmp_app_of_weight_eq heq, h]

theorem termLt_app_mono_right (f : Term) {x₁ x₂ : Term} (h : termLt x₁ x₂) :
    termLt (.app f x₁) (.app f x₂) := by
  have hw := termWeight_le_of_termLt h
  by_cases hlt : termWeight x₁ < termWeight x₂
  · exact termLt_of_weight_lt (by simp [termWeight]; omega)
  · have heq : termWeight (.app f x₁) = termWeight (.app f x₂) := by simp [termWeight]; omega
    unfold termLt
    rw [termCmp_app_of_weight_eq heq, termCmp_refl, h]

theorem termLe_refl (t : Term) : termLe t t := Or.inr rfl

theorem termLe_trans {a b c : Term} (h₁ : termLe a b) (h₂ : termLe b c) : termLe a c := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (termLt_trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

theorem termLe_antisymm {a b : Term} (h₁ : termLe a b) (h₂ : termLe b a) : a = b := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact (termLt_asymm h₁ h₂).elim
    · rfl
  · rfl

theorem termLt_of_termLt_of_termLe {a b c : Term} (h₁ : termLt a b) (h₂ : termLe b c) :
    termLt a c := by
  rcases h₂ with h₂ | rfl
  · exact termLt_trans h₁ h₂
  · exact h₁

theorem termLt_of_termLe_of_termLt {a b c : Term} (h₁ : termLe a b) (h₂ : termLt b c) :
    termLt a c := by
  rcases h₁ with h₁ | rfl
  · exact termLt_trans h₁ h₂
  · exact h₂

theorem termLe_app_mono {f₁ f₂ x₁ x₂ : Term} (hf : termLe f₁ f₂) (hx : termLe x₁ x₂) :
    termLe (.app f₁ x₁) (.app f₂ x₂) := by
  rcases hf with hf | rfl
  · rcases hx with hx | rfl
    · exact Or.inl (termLt_trans (termLt_app_mono_left hf x₁) (termLt_app_mono_right f₂ hx))
    · exact Or.inl (termLt_app_mono_left hf x₁)
  · rcases hx with hx | rfl
    · exact Or.inl (termLt_app_mono_right f₁ hx)
    · exact termLe_refl _

private theorem acc_termLt_s : Acc termLt Term.s := by
  refine Acc.intro Term.s fun u hu => ?_
  have hwu := termWeight_le_of_termLt hu
  cases u with
  | s | k | j => cases hu
  | app f x => have := termWeight_leaf_lt_app .s f x rfl; omega

private theorem acc_termLt_k : Acc termLt Term.k := by
  refine Acc.intro Term.k fun u hu => ?_
  have hwu := termWeight_le_of_termLt hu
  cases u with
  | s => exact acc_termLt_s
  | k | j => cases hu
  | app f x => have := termWeight_leaf_lt_app .k f x rfl; omega

private theorem acc_termLt_j : Acc termLt Term.j := by
  refine Acc.intro Term.j fun u hu => ?_
  have hwu := termWeight_le_of_termLt hu
  cases u with
  | s => exact acc_termLt_s
  | k => exact acc_termLt_k
  | j => cases hu
  | app f x => have := termWeight_leaf_lt_app .j f x rfl; omega

/-- `termLt` is well-founded on `Term`. -/
theorem termLt_wf : WellFounded termLt := by
  have hweight : ∀ n : Nat, ∀ t : Term, termWeight t = n → Acc termLt t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ht
      cases t with
      | s => exact acc_termLt_s
      | k => exact acc_termLt_k
      | j => exact acc_termLt_j
      | app f x =>
        have hacc_pair : ∀ f' : Term, Acc termLt f' →
            ∀ x' : Term, Acc termLt x' →
            termWeight (.app f' x') = n → Acc termLt (.app f' x') := by
          intro f' haccf
          induction haccf with
          | intro f' _ ihf' =>
            intro x' haccx
            induction haccx with
            | intro x' _ ihx' =>
              intro hwn
              refine Acc.intro (Term.app f' x') fun u hu => ?_
              have hwu := termWeight_le_of_termLt hu
              by_cases hlt : termWeight u < n
              · exact ih (termWeight u) hlt u rfl
              · have hwueq : termWeight u = n := by omega
                cases u with
                | s | k | j =>
                  have hfpos := termWeight_pos f'
                  have hxpos := termWeight_pos x'
                  simp [termWeight] at hwn hwueq; omega
                | app fu xu =>
                  have hfu_lt : termWeight fu < n := by
                    have := termWeight_app_left_lt fu xu; omega
                  have hxu_lt : termWeight xu < n := by
                    have := termWeight_app_right_lt fu xu; omega
                  have hcmp : termCmp (.app fu xu) (.app f' x') = .lt := hu
                  rw [termCmp_app_of_weight_eq (hwueq.trans hwn.symm)] at hcmp
                  cases hcf : termCmp fu f' with
                  | lt => exact ihf' fu hcf xu (ih _ hxu_lt xu rfl) hwueq
                  | eq =>
                    have hfeq := (termCmp_eq_iff fu f').mp hcf
                    subst hfeq
                    rw [hcf] at hcmp
                    exact ihx' xu hcmp hwueq
                  | gt => rw [hcf] at hcmp; cases hcmp
        have hflt : termWeight f < n := by
          have := termWeight_app_left_lt f x; omega
        have hxlt : termWeight x < n := by
          have := termWeight_app_right_lt f x; omega
        exact hacc_pair f (ih _ hflt f rfl) x (ih _ hxlt x rfl) ht
  exact ⟨fun t => hweight (termWeight t) t rfl⟩

/-- Return the `termLt`-smaller of two terms. -/
def termMin (a b : Term) : Term :=
  if termCmp a b = .lt then a else b

theorem termMin_le_left (a b : Term) : termLe (termMin a b) a := by
  unfold termMin
  split
  · exact termLe_refl a
  · rename_i h
    rcases termLt_total a b with hlt | rfl | hgt
    · exact (h hlt).elim
    · exact termLe_refl a
    · exact Or.inl hgt

theorem termMin_le_right (a b : Term) : termLe (termMin a b) b := by
  unfold termMin
  split
  · rename_i h; exact Or.inl h
  · exact termLe_refl b

/-- Update an optional best term with a candidate term. -/
def optMin (cur : Option Term) (cand : Term) : Option Term :=
  match cur with
  | none => some cand
  | some t => some (termMin t cand)

/-! ### 2. Pairwise distinctness of `S`, `K`, `J` in `H*` -/

theorem denoteTerm_k_ne_j : denoteTerm .k ≠ denoteTerm .j := by
  intro h
  exact not_denoteTerm_j_le_k h.symm.le

private theorem behav_app_s (f g x : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) f) g) x =
      Behavior.app (Behavior.app f x) (Behavior.app g x) :=
  CombinatoryAlgebra.app_s f g x

private theorem behav_app_k (x y : Behavior) :
    Behavior.app (Behavior.app (denoteTerm .k) x) y = x :=
  CombinatoryAlgebra.app_k x y

theorem denoteTerm_s_ne_j : denoteTerm .s ≠ denoteTerm .j := by
  intro h
  have h1 : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ⊥) Top.top) ⊥ =
      Behavior.app (Behavior.app (Behavior.app (denoteTerm .j) ⊥) Top.top) ⊥ :=
    congrArg (fun f => Behavior.app (Behavior.app (Behavior.app f ⊥) Top.top) ⊥) h
  have hs : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ⊥) Top.top) ⊥ = ⊥ := by
    rw [behav_app_s, Behavior.bot_apply, Behavior.bot_apply]
  have hj : Behavior.app (Behavior.app (Behavior.app (denoteTerm .j) ⊥) Top.top) ⊥ = Top.top := by
    have hsup : Behavior.app (Behavior.app (denoteTerm .j) ⊥) Top.top = (⊥ : Behavior) ⊔ Top.top :=
      rfl
    rw [hsup, bot_sup_eq, Behavior.top_apply]
  rw [hs, hj] at h1
  exact Behavior.bot_ne_top h1

theorem denoteTerm_s_ne_k : denoteTerm .s ≠ denoteTerm .k := by
  intro h
  let ki : Behavior :=
    Behavior.app (denoteTerm .k)
      (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k))
  let kt : Behavior := Behavior.app (denoteTerm .k) Top.top
  have h1 : Behavior.app (Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ki) kt) ⊥) ⊥ =
      Behavior.app (Behavior.app (Behavior.app (Behavior.app (denoteTerm .k) ki) kt) ⊥) ⊥ :=
    congrArg (fun f => Behavior.app (Behavior.app (Behavior.app (Behavior.app f ki) kt) ⊥) ⊥) h
  have hs : Behavior.app (Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ki) kt) ⊥) ⊥ =
      Top.top := by
    rw [behav_app_s]
    dsimp only [ki, kt]
    rw [behav_app_k, behav_app_k, behav_app_s, behav_app_k, Behavior.top_apply]
  have hk : Behavior.app (Behavior.app (Behavior.app (Behavior.app (denoteTerm .k) ki) kt) ⊥) ⊥ =
      ⊥ := by
    rw [behav_app_k]
    dsimp only [ki]
    rw [behav_app_k, behav_app_s, behav_app_k]
  rw [hs, hk] at h1
  exact Behavior.bot_ne_top h1.symm

/-! ### 3. Finite sound congruence-closed E-graph -/

/-- An E-node over `m` E-classes. -/
inductive ENode (m : Nat) where
  | s
  | k
  | j
  | app (lhs rhs : Fin m)
  deriving DecidableEq

/-- Semantic denotation of an E-node under a class interpretation `interp`. -/
def ENode.denote {m : Nat} (interp : Fin m → Behavior) : ENode m → Behavior
  | .s => denoteTerm .s
  | .k => denoteTerm .k
  | .j => denoteTerm .j
  | .app a b => Behavior.app (interp a) (interp b)

/-- A finite sound, congruence-closed E-graph over `m` E-classes. -/
structure FiniteEGraph (m : Nat) where
  edges : List (ENode m × Fin m)
  interp : Fin m → Behavior
  sound : ∀ e c, (e, c) ∈ edges → e.denote interp = interp c
  congruenceClosed : ∀ e c₁ c₂, (e, c₁) ∈ edges → (e, c₂) ∈ edges → c₁ = c₂

/-- Term `t` is represented in class `c` of E-graph `G`. -/
inductive Represents {m : Nat} (G : FiniteEGraph m) : Term → Fin m → Prop where
  | s {c} : (.s, c) ∈ G.edges → Represents G .s c
  | k {c} : (.k, c) ∈ G.edges → Represents G .k c
  | j {c} : (.j, c) ∈ G.edges → Represents G .j c
  | app {f x : Term} {cf cx c : Fin m} :
      Represents G f cf → Represents G x cx →
      (.app cf cx, c) ∈ G.edges → Represents G (.app f x) c

theorem Represents.sound {m : Nat} {G : FiniteEGraph m} {t : Term} {c : Fin m}
    (h : Represents G t c) : denoteTerm t = G.interp c := by
  induction h with
  | s he => exact G.sound .s _ he
  | k he => exact G.sound .k _ he
  | j he => exact G.sound .j _ he
  | app _ _ he ihf ihx =>
    change Behavior.app (denoteTerm _) (denoteTerm _) = _
    rw [ihf, ihx]
    exact G.sound (.app _ _) _ he

theorem Represents.unique {m : Nat} {G : FiniteEGraph m} {t : Term} {c₁ c₂ : Fin m}
    (h₁ : Represents G t c₁) (h₂ : Represents G t c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | s he₁ =>
    cases h₂ with | s he₂ => exact G.congruenceClosed .s _ _ he₁ he₂
  | k he₁ =>
    cases h₂ with | k he₂ => exact G.congruenceClosed .k _ _ he₁ he₂
  | j he₁ =>
    cases h₂ with | j he₂ => exact G.congruenceClosed .j _ _ he₁ he₂
  | app _ _ he₁ ihf ihx =>
    cases h₂ with
    | app hf₂ hx₂ he₂ =>
      obtain rfl := ihf hf₂
      obtain rfl := ihx hx₂
      exact G.congruenceClosed (.app _ _) _ _ he₁ he₂

/-- In any sound `H*` E-graph, the nullary generators `.s`, `.k`, `.j` are
always globally `termLt`-minimal in their own E-classes. -/
theorem Represents.const_minimal {m : Nat} {G : FiniteEGraph m} {u t : Term} {c : Fin m}
    (hu_const : u = .s ∨ u = .k ∨ u = .j)
    (hu : Represents G u c) (ht : Represents G t c) : termLe u t := by
  have hden : denoteTerm u = denoteTerm t := hu.sound.trans ht.sound.symm
  cases t with
  | app f x =>
    have hw : termWeight u < termWeight (.app f x) := by
      rcases hu_const with rfl | rfl | rfl <;> exact termWeight_leaf_lt_app _ f x rfl
    exact Or.inl (termLt_of_weight_lt hw)
  | s =>
    rcases hu_const with rfl | rfl | rfl
    · exact termLe_refl .s
    · exact (denoteTerm_s_ne_k hden.symm).elim
    · exact (denoteTerm_s_ne_j hden.symm).elim
  | k =>
    rcases hu_const with rfl | rfl | rfl
    · exact (denoteTerm_s_ne_k hden).elim
    · exact termLe_refl .k
    · exact (denoteTerm_k_ne_j hden.symm).elim
  | j =>
    rcases hu_const with rfl | rfl | rfl
    · exact (denoteTerm_s_ne_j hden).elim
    · exact (denoteTerm_k_ne_j hden).elim
    · exact termLe_refl .j

/-! ### 4. Executable minimum-representative extraction (`extractMin`) -/

/-- Candidate term produced by an E-node from a current representative table. -/
def candOfENode {m : Nat} (best : Fin m → Option Term) : ENode m → Option Term
  | .s => some .s
  | .k => some .k
  | .j => some .j
  | .app a b =>
    match best a, best b with
    | some ta, some tb => some (.app ta tb)
    | _, _ => none

/-- Relax a single E-graph edge `(e, c)` into the table `best`. -/
def relaxEdge {m : Nat} (best : Fin m → Option Term) (e : ENode m) (c : Fin m) :
    Fin m → Option Term :=
  match candOfENode best e with
  | none => best
  | some cand => fun x => if x = c then optMin (best c) cand else best x

/-- One bottom-up Bellman–Ford relaxation pass over all E-nodes. -/
def relaxStep {m : Nat} (edges : List (ENode m × Fin m)) (best : Fin m → Option Term) :
    Fin m → Option Term :=
  edges.foldl (fun b ec => relaxEdge b ec.1 ec.2) best

/-- Executable minimum-representative extractor: `m` relaxation passes over all
E-nodes compute the exact global `termLt`-minimal representative for every
reachable E-class. -/
def extractMin {m : Nat} (G : FiniteEGraph m) : Fin m → Option Term :=
  Nat.repeat (relaxStep G.edges) m (fun _ => none)

private theorem relaxEdge_represents {m : Nat} {G : FiniteEGraph m}
    {best : Fin m → Option Term}
    (hbest : ∀ c t, best c = some t → Represents G t c)
    {e : ENode m} {c : Fin m} (he : (e, c) ∈ G.edges) :
    ∀ c' t, relaxEdge best e c c' = some t → Represents G t c' := by
  intro c' t ht
  unfold relaxEdge at ht
  cases hcand : candOfENode best e with
  | none =>
    rw [hcand] at ht
    exact hbest c' t ht
  | some cand =>
    rw [hcand] at ht
    have hrep_cand : Represents G cand c := by
      cases e with
      | s => cases hcand; exact .s he
      | k => cases hcand; exact .k he
      | j => cases hcand; exact .j he
      | app a b =>
        unfold candOfENode at hcand
        cases ha : best a with
        | none => simp [ha] at hcand
        | some ta =>
          cases hb : best b with
          | none => simp [ha, hb] at hcand
          | some tb =>
            simp only [ha, hb, Option.some.injEq] at hcand
            subst hcand
            exact .app (hbest a ta ha) (hbest b tb hb) he
    by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true] at ht
      cases hbc : best c' with
      | none =>
        simp only [hbc, optMin, Option.some.injEq] at ht
        subst ht; exact hrep_cand
      | some cur =>
        simp only [hbc, optMin, Option.some.injEq] at ht
        subst ht
        unfold termMin
        split
        · exact hbest c' cur hbc
        · exact hrep_cand
    · simp only [hcc, ite_false] at ht
      exact hbest c' t ht

private theorem relaxEdge_le {m : Nat} (best : Fin m → Option Term)
    (e : ENode m) (c c' : Fin m) {u : Term} (hu : best c' = some u) :
    ∃ v, relaxEdge best e c c' = some v ∧ termLe v u := by
  unfold relaxEdge
  cases hcand : candOfENode best e with
  | none => exact ⟨u, hu, termLe_refl u⟩
  | some cand =>
    dsimp only
    by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true, hu, optMin]
      exact ⟨termMin u cand, rfl, termMin_le_left u cand⟩
    · simp only [hcc, ite_false]
      exact ⟨u, hu, termLe_refl u⟩

private theorem relaxEdge_hit {m : Nat} (best : Fin m → Option Term)
    (e : ENode m) (c : Fin m) {cand : Term} (hcand : candOfENode best e = some cand) :
    ∃ v, relaxEdge best e c c = some v ∧ termLe v cand := by
  unfold relaxEdge
  rw [hcand]
  simp only [ite_true]
  cases hbc : best c with
  | none => exact ⟨cand, rfl, termLe_refl cand⟩
  | some cur => exact ⟨termMin cur cand, rfl, termMin_le_right cur cand⟩

private theorem foldl_relaxEdge_represents {m : Nat} {G : FiniteEGraph m}
    (es : List (ENode m × Fin m)) (hes : ∀ p ∈ es, p ∈ G.edges)
    {best : Fin m → Option Term}
    (hbest : ∀ c t, best c = some t → Represents G t c) :
    ∀ c t, es.foldl (fun b ec => relaxEdge b ec.1 ec.2) best c = some t → Represents G t c := by
  induction es generalizing best with
  | nil => exact hbest
  | cons p ps ih =>
    apply ih (fun q hq => hes q (List.mem_cons_of_mem p hq))
    exact relaxEdge_represents hbest (hes p List.mem_cons_self)

private theorem foldl_relaxEdge_le {m : Nat} (es : List (ENode m × Fin m))
    (best : Fin m → Option Term) (c : Fin m) {u : Term} (hu : best c = some u) :
    ∃ v, es.foldl (fun b ec => relaxEdge b ec.1 ec.2) best c = some v ∧ termLe v u := by
  induction es generalizing best u with
  | nil => exact ⟨u, hu, termLe_refl u⟩
  | cons p ps ih =>
    obtain ⟨v₁, hv₁, hle₁⟩ := relaxEdge_le best p.1 p.2 c hu
    obtain ⟨v₂, hv₂, hle₂⟩ := ih (relaxEdge best p.1 p.2) hv₁
    exact ⟨v₂, hv₂, termLe_trans hle₂ hle₁⟩

private theorem foldl_relaxEdge_hit {m : Nat} (es : List (ENode m × Fin m))
    (best : Fin m → Option Term) {e : ENode m} {c : Fin m} (he : (e, c) ∈ es)
    {cand : Term}
    (hcand : ∀ best', (∀ x t, best x = some t → ∃ t', best' x = some t' ∧ termLe t' t) →
      ∃ cand', candOfENode best' e = some cand' ∧ termLe cand' cand) :
    ∃ v, es.foldl (fun b ec => relaxEdge b ec.1 ec.2) best c = some v ∧ termLe v cand := by
  induction es generalizing best with
  | nil => cases he
  | cons p ps ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · obtain ⟨cand', hcand', hle_c⟩ :=
        hcand best (fun _ t ht => ⟨t, ht, termLe_refl t⟩)
      obtain ⟨v₁, hv₁, hle₁⟩ := relaxEdge_hit best e c hcand'
      obtain ⟨v₂, hv₂, hle₂⟩ := foldl_relaxEdge_le ps (relaxEdge best e c) c hv₁
      exact ⟨v₂, hv₂, termLe_trans hle₂ (termLe_trans hle₁ hle_c)⟩
    · refine ih (relaxEdge best p.1 p.2) hmem fun best' hb' => hcand best' fun x t ht => ?_
      obtain ⟨t₁, ht₁, hle₁⟩ := relaxEdge_le best p.1 p.2 x ht
      obtain ⟨t₂, ht₂, hle₂⟩ := hb' x t₁ ht₁
      exact ⟨t₂, ht₂, termLe_trans hle₂ hle₁⟩

/-- Height of a term (leaves have height 1). -/
def termHeight : Term → Nat
  | .s | .k | .j => 1
  | .app f x => max (termHeight f) (termHeight x) + 1

private theorem repeat_relaxStep_represents {m : Nat} (G : FiniteEGraph m) (k : Nat) :
    ∀ c t, Nat.repeat (relaxStep G.edges) k (fun _ => none) c = some t → Represents G t c := by
  induction k with
  | zero => intro _ _ h; cases h
  | succ k ih =>
    exact foldl_relaxEdge_represents G.edges (fun _ h => h) ih

theorem extractMin_represents {m : Nat} (G : FiniteEGraph m) {c : Fin m} {t : Term}
    (h : extractMin G c = some t) : Represents G t c :=
  repeat_relaxStep_represents G m c t h

private theorem repeat_relaxStep_bound {m : Nat} (G : FiniteEGraph m) :
    ∀ k : Nat, ∀ t : Term, ∀ c : Fin m,
      Represents G t c → termHeight t ≤ k →
      ∃ u, Nat.repeat (relaxStep G.edges) k (fun _ => none) c = some u ∧ termLe u t := by
  intro k
  induction k with
  | zero =>
    intro t _ _ hh
    cases t <;> simp [termHeight] at hh
  | succ k ih =>
    intro t c hrep hh
    change ∃ u, relaxStep G.edges (Nat.repeat (relaxStep G.edges) k (fun _ => none)) c = some u ∧
      termLe u t
    cases hrep with
    | s he =>
      exact foldl_relaxEdge_hit G.edges _ he fun _ _ => ⟨.s, rfl, termLe_refl .s⟩
    | k he =>
      exact foldl_relaxEdge_hit G.edges _ he fun _ _ => ⟨.k, rfl, termLe_refl .k⟩
    | j he =>
      exact foldl_relaxEdge_hit G.edges _ he fun _ _ => ⟨.j, rfl, termLe_refl .j⟩
    | @app f x cf cx _ hrf hrx he =>
      simp only [termHeight] at hh
      have hhf : termHeight f ≤ k := by omega
      have hhx : termHeight x ≤ k := by omega
      obtain ⟨uf, huf, hlef⟩ := ih f cf hrf hhf
      obtain ⟨ux, hux, hlex⟩ := ih x cx hrx hhx
      refine foldl_relaxEdge_hit G.edges _ he fun best' hb' => ?_
      obtain ⟨uf', huf', hlef'⟩ := hb' cf uf huf
      obtain ⟨ux', hux', hlex'⟩ := hb' cx ux hux
      refine ⟨.app uf' ux', ?_, termLe_app_mono (termLe_trans hlef' hlef) (termLe_trans hlex' hlex)⟩
      simp [candOfENode, huf', hux']

/-- A `termLt`-minimal representative of class `c` in `G`. -/
private def IsMinRep {m : Nat} (G : FiniteEGraph m) (t : Term) (c : Fin m) : Prop :=
  Represents G t c ∧ ∀ u, Represents G u c → termLe t u

private theorem isMinRep_subterms {m : Nat} {G : FiniteEGraph m} {f x : Term}
    {cf cx c : Fin m}
    (hmin : IsMinRep G (.app f x) c)
    (hf : Represents G f cf) (hx : Represents G x cx) (he : (.app cf cx, c) ∈ G.edges) :
    IsMinRep G f cf ∧ IsMinRep G x cx := by
  constructor
  · refine ⟨hf, fun f' hf' => ?_⟩
    rcases termLt_total f f' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact termLe_refl f
    · have hrep' : Represents G (.app f' x) c := .app hf' hx he
      have hle := hmin.2 (.app f' x) hrep'
      have hlt' : termLt (.app f' x) (.app f x) := termLt_app_mono_left hgt x
      exact (termLt_irrefl _ (termLt_of_termLt_of_termLe hlt' hle)).elim
  · refine ⟨hx, fun x' hx' => ?_⟩
    rcases termLt_total x x' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact termLe_refl x
    · have hrep' : Represents G (.app f x') c := .app hf hx' he
      have hle := hmin.2 (.app f x') hrep'
      have hlt' : termLt (.app f x') (.app f x) := termLt_app_mono_right f hgt
      exact (termLt_irrefl _ (termLt_of_termLt_of_termLe hlt' hle)).elim

/-- A root-to-leaf path of distinct E-classes through a minimal representative
has length equal to `termHeight t`, bounding `termHeight t ≤ m`. -/
private theorem isMinRep_exists_nodup_path {m : Nat} {G : FiniteEGraph m} :
    ∀ (t : Term) (c : Fin m), IsMinRep G t c →
      ∃ L : List (Fin m),
        L.Nodup ∧ L.length = termHeight t ∧
        ∀ d ∈ L, ∃ u : Term, Represents G u d ∧ termLe u t := by
  intro t
  induction t with
  | s | k | j =>
    intro c hmin
    refine ⟨[c], List.nodup_singleton c, rfl, ?_⟩
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨_, hmin.1, termLe_refl _⟩
  | app f x ihf ihx =>
    intro c hmin
    cases hmin.1 with
    | @app _ _ cf cx _ hf hx he =>
      obtain ⟨hminf, hminx⟩ := isMinRep_subterms hmin hf hx he
      by_cases hcmp : termHeight x ≤ termHeight f
      · obtain ⟨L, hnodup, hlen, hsub⟩ := ihf cf hminf
        have hc_not_mem : c ∉ L := by
          intro hmem
          obtain ⟨u, hu, hle_uf⟩ := hsub c hmem
          have hlt_u : termLt u (.app f x) :=
            termLt_of_termLe_of_termLt hle_uf (termLt_app_left f x)
          have hle_min := hmin.2 u hu
          exact termLt_irrefl _ (termLt_of_termLt_of_termLe hlt_u hle_min)
        refine ⟨c :: L, List.nodup_cons.mpr ⟨hc_not_mem, hnodup⟩, ?_, ?_⟩
        · simp [termHeight, hlen, max_eq_left hcmp]
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hmem
          · exact ⟨.app f x, hmin.1, termLe_refl _⟩
          · obtain ⟨u, hu, hle_uf⟩ := hsub d hmem
            exact ⟨u, hu, termLe_trans hle_uf (Or.inl (termLt_app_left f x))⟩
      · have hlt_h : termHeight f ≤ termHeight x := by omega
        obtain ⟨L, hnodup, hlen, hsub⟩ := ihx cx hminx
        have hc_not_mem : c ∉ L := by
          intro hmem
          obtain ⟨u, hu, hle_ux⟩ := hsub c hmem
          have hlt_u : termLt u (.app f x) :=
            termLt_of_termLe_of_termLt hle_ux (termLt_app_right f x)
          have hle_min := hmin.2 u hu
          exact termLt_irrefl _ (termLt_of_termLt_of_termLe hlt_u hle_min)
        refine ⟨c :: L, List.nodup_cons.mpr ⟨hc_not_mem, hnodup⟩, ?_, ?_⟩
        · simp [termHeight, hlen, max_eq_right hlt_h]
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hmem
          · exact ⟨.app f x, hmin.1, termLe_refl _⟩
          · obtain ⟨u, hu, hle_ux⟩ := hsub d hmem
            exact ⟨u, hu, termLe_trans hle_ux (Or.inl (termLt_app_right f x))⟩

private theorem isMinRep_height_le {m : Nat} {G : FiniteEGraph m} {t : Term} {c : Fin m}
    (hmin : IsMinRep G t c) : termHeight t ≤ m := by
  obtain ⟨L, hnodup, hlen, _⟩ := isMinRep_exists_nodup_path t c hmin
  rw [← hlen]
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    _ = m := Fintype.card_fin m

private theorem exists_isMinRep {m : Nat} {G : FiniteEGraph m} {c : Fin m}
    (h : ∃ t, Represents G t c) : ∃ t, IsMinRep G t c := by
  let S : Set Term := {t | Represents G t c}
  have hne : S.Nonempty := h
  refine ⟨termLt_wf.min S hne, termLt_wf.min_mem S hne, fun u hu => ?_⟩
  rcases termLt_total (termLt_wf.min S hne) u with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exact (termLt_wf.not_lt_min S hu hgt).elim

/-- **Exactness of `extractMin`:** for every reachable class `c` of `G`, `m`
bottom-up relaxation passes compute the unique global `termLt`-minimal
representative of `c`. -/
theorem extractMin_exact {m : Nat} (G : FiniteEGraph m) {c : Fin m}
    (hreach : ∃ t, Represents G t c) :
    ∃ r, extractMin G c = some r ∧ Represents G r c ∧ ∀ t, Represents G t c → termLe r t := by
  obtain ⟨r0, hr0_rep, hr0_min⟩ := exists_isMinRep hreach
  have hheight : termHeight r0 ≤ m := isMinRep_height_le ⟨hr0_rep, hr0_min⟩
  obtain ⟨u, hu_eq, hu_le⟩ := repeat_relaxStep_bound G m r0 c hr0_rep hheight
  have hu_rep : Represents G u c := extractMin_represents G hu_eq
  have hr0_le : termLe r0 u := hr0_min u hu_rep
  have heq : u = r0 := termLe_antisymm hu_le hr0_le
  subst heq
  exact ⟨u, hu_eq, hu_rep, hr0_min⟩

theorem extractMin_eq_none_of_unreachable {m : Nat} (G : FiniteEGraph m) {c : Fin m}
    (hun : ∀ t, ¬ Represents G t c) : extractMin G c = none := by
  cases h : extractMin G c with
  | none => rfl
  | some t => exact (hun t (extractMin_represents G h)).elim

theorem extractMin_of_represents {m : Nat} (G : FiniteEGraph m) {t : Term} {c : Fin m}
    (ht : Represents G t c) :
    ∃ r, extractMin G c = some r ∧ Represents G r c ∧ termLe r t ∧
      ∀ u, Represents G u c → termLe r u := by
  obtain ⟨r, hreq, hrrep, hrmin⟩ := extractMin_exact G ⟨t, ht⟩
  exact ⟨r, hreq, hrrep, hrmin t ht, hrmin⟩

/-- **Subterm closure of canonical representatives:** if `rep c = .app f x`,
then `f` and `x` are themselves the exact canonical representatives of their
own E-classes. -/
theorem extractMin_subterm_closed {m : Nat} (G : FiniteEGraph m) {c : Fin m} {f x : Term}
    (h : extractMin G c = some (.app f x)) :
    ∃ cf cx : Fin m,
      (.app cf cx, c) ∈ G.edges ∧
      extractMin G cf = some f ∧
      extractMin G cx = some x := by
  have hrep := extractMin_represents G h
  obtain ⟨r, hreq, hrrep, hrmin⟩ := extractMin_exact G ⟨.app f x, hrep⟩
  rw [h, Option.some.injEq] at hreq
  subst hreq
  cases hrep with
  | @app _ _ cf cx _ hf hx he =>
    obtain ⟨hminf, hminx⟩ := isMinRep_subterms ⟨hrrep, hrmin⟩ hf hx he
    obtain ⟨rf, hrf_eq, hrf_rep, hrf_min⟩ := extractMin_exact G ⟨f, hf⟩
    obtain ⟨rx, hrx_eq, hrx_rep, hrx_min⟩ := extractMin_exact G ⟨x, hx⟩
    have hfeq : rf = f := termLe_antisymm (hrf_min f hf) (hminf.2 rf hrf_rep)
    have hxeq : rx = x := termLe_antisymm (hrx_min x hx) (hminx.2 rx hrx_rep)
    subst hfeq; subst hxeq
    exact ⟨cf, cx, he, hrf_eq, hrx_eq⟩

/-! ### 5. Canonical ground distillation and zero-critical-pair rewriting -/

/-- A binary rewrite rule `app f x → r`. -/
abbrev BinRule := (Term × Term) × Term

/-- Emit the canonical ground rewrite rules for `G`: one rule `app ta tb → tc`
for each binary E-node `(.app a b, c)` whose canonical child application differs
from the canonical representative of `c`. -/
def distillRules {m : Nat} (G : FiniteEGraph m) : List BinRule :=
  let rep := extractMin G
  (G.edges.filterMap fun (e, c) =>
    match e with
    | .app a b =>
      match rep a, rep b, rep c with
      | some ta, some tb, some tc =>
        if Term.app ta tb = tc then none else some ((ta, tb), tc)
      | _, _, _ => none
    | _ => none).dedup

/-- Table lookup backed by a finite list of binary rules. -/
def rulesLookup (rules : List BinRule) (f x : Term) : Option Term :=
  (rules.find? fun r => decide (r.1 = (f, x))).map Prod.snd

/-- Canonical distilled lookup table for E-graph `G`. -/
def distillLookup {m : Nat} (G : FiniteEGraph m) : Term → Term → Option Term :=
  rulesLookup (distillRules G)

theorem mem_distillRules_iff {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term} :
    ((ta, tb), tc) ∈ distillRules G ↔
      ∃ a b c : Fin m,
        (.app a b, c) ∈ G.edges ∧
        extractMin G a = some ta ∧
        extractMin G b = some tb ∧
        extractMin G c = some tc ∧
        Term.app ta tb ≠ tc := by
  unfold distillRules
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, c⟩, he, hmatch⟩
    cases e with
    | s | k | j => simp at hmatch
    | app a b =>
      dsimp only at hmatch
      cases ha : extractMin G a with
      | none => simp [ha] at hmatch
      | some ta' =>
        cases hb : extractMin G b with
        | none => simp [ha, hb] at hmatch
        | some tb' =>
          cases hc : extractMin G c with
          | none => simp [ha, hb, hc] at hmatch
          | some tc' =>
            simp only [ha, hb, hc] at hmatch
            split at hmatch
            · cases hmatch
            · rename_i hne
              simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨⟨rfl, rfl⟩, rfl⟩
              exact ⟨a, b, c, he, ha, hb, hc, hne⟩
  · rintro ⟨a, b, c, he, ha, hb, hc, hne⟩
    refine ⟨(.app a b, c), he, ?_⟩
    simp [ha, hb, hc, hne]

/-- Every distilled rule is semantically sound in `H*` and strictly
`termLt`-decreasing. -/
theorem distillRules_sound {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term}
    (h : ((ta, tb), tc) ∈ distillRules G) :
    denoteTerm (.app ta tb) = denoteTerm tc ∧ termLt tc (.app ta tb) := by
  obtain ⟨a, b, c, he, ha, hb, hc, hne⟩ := (mem_distillRules_iff G).mp h
  have hra := extractMin_represents G ha
  have hrb := extractMin_represents G hb
  have hrapp : Represents G (.app ta tb) c := .app hra hrb he
  obtain ⟨r, hreq, _, hrmin⟩ := extractMin_exact G ⟨.app ta tb, hrapp⟩
  rw [hc, Option.some.injEq] at hreq
  subst hreq
  have hle := hrmin (.app ta tb) hrapp
  have hlt : termLt tc (.app ta tb) := by
    rcases hle with hlt | heq
    · exact hlt
    · exact (hne heq.symm).elim
  exact ⟨hrapp.sound.trans (extractMin_represents G hc).sound.symm, hlt⟩

/-- Distilled rules are functional: each LHS pair `(ta, tb)` maps to at most one
canonical RHS `tc`. -/
theorem distillRules_functional {m : Nat} (G : FiniteEGraph m) {ta tb tc₁ tc₂ : Term}
    (h₁ : ((ta, tb), tc₁) ∈ distillRules G) (h₂ : ((ta, tb), tc₂) ∈ distillRules G) :
    tc₁ = tc₂ := by
  obtain ⟨a₁, b₁, c₁, he₁, ha₁, hb₁, hc₁, _⟩ := (mem_distillRules_iff G).mp h₁
  obtain ⟨a₂, b₂, c₂, he₂, ha₂, hb₂, hc₂, _⟩ := (mem_distillRules_iff G).mp h₂
  have ha_eq : a₁ = a₂ := (extractMin_represents G ha₁).unique (extractMin_represents G ha₂)
  have hb_eq : b₁ = b₂ := (extractMin_represents G hb₁).unique (extractMin_represents G hb₂)
  subst ha_eq; subst hb_eq
  have hc_eq : c₁ = c₂ := G.congruenceClosed (.app a₁ b₁) c₁ c₂ he₁ he₂
  subst hc_eq
  rw [hc₁] at hc₂
  exact Option.some.inj hc₂

theorem rulesLookup_eq_some_of_mem {rules : List BinRule}
    (hfunc : ∀ {f x r₁ r₂}, ((f, x), r₁) ∈ rules → ((f, x), r₂) ∈ rules → r₁ = r₂)
    {f x r : Term} (hmem : ((f, x), r) ∈ rules) :
    rulesLookup rules f x = some r := by
  unfold rulesLookup
  cases hfind : rules.find? (fun q => decide (q.1 = (f, x))) with
  | none =>
    have := List.find?_eq_none.mp hfind ((f, x), r) hmem
    simp at this
  | some q =>
    have hqmem := List.mem_of_find?_eq_some hfind
    have hqdec : decide (q.1 = (f, x)) = true :=
      List.find?_some (p := fun q : BinRule => decide (q.1 = (f, x))) hfind
    have hqeq : q.1 = (f, x) := of_decide_eq_true hqdec
    rcases q with ⟨⟨qf, qx⟩, qr⟩
    simp only [Prod.mk.injEq] at hqeq
    rcases hqeq with ⟨rfl, rfl⟩
    simp only [Option.map_some, Option.some.injEq]
    exact hfunc hqmem hmem

theorem mem_of_rulesLookup_eq_some {rules : List BinRule} {f x r : Term}
    (h : rulesLookup rules f x = some r) : ((f, x), r) ∈ rules := by
  unfold rulesLookup at h
  cases hfind : rules.find? (fun q => decide (q.1 = (f, x))) with
  | none => simp [hfind] at h
  | some q =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    have hqmem := List.mem_of_find?_eq_some hfind
    have hqdec : decide (q.1 = (f, x)) = true :=
      List.find?_some (p := fun q : BinRule => decide (q.1 = (f, x))) hfind
    have hqeq : q.1 = (f, x) := of_decide_eq_true hqdec
    rcases q with ⟨k, qr⟩
    subst h
    change k = (f, x) at hqeq
    subst hqeq
    exact hqmem

theorem distillLookup_eq_some_iff {m : Nat} (G : FiniteEGraph m) {f x r : Term} :
    distillLookup G f x = some r ↔ ((f, x), r) ∈ distillRules G :=
  ⟨mem_of_rulesLookup_eq_some, rulesLookup_eq_some_of_mem (distillRules_functional G)⟩

/-- A term is irreducible under table `tbl` if no subterm matches a rule LHS. -/
inductive Irreducible (tbl : Term → Term → Option Term) : Term → Prop where
  | s : Irreducible tbl .s
  | k : Irreducible tbl .k
  | j : Irreducible tbl .j
  | app {f x : Term} :
      Irreducible tbl f → Irreducible tbl x → tbl f x = none →
      Irreducible tbl (.app f x)

/-- Every canonical representative chosen by `extractMin` is irreducible under
`distillLookup G`. -/
theorem extractMin_irreducible {m : Nat} (G : FiniteEGraph m) :
    ∀ (t : Term) (c : Fin m), extractMin G c = some t → Irreducible (distillLookup G) t := by
  intro t
  induction t with
  | s => intro _ _; exact .s
  | k => intro _ _; exact .k
  | j => intro _ _; exact .j
  | app f x ihf ihx =>
    intro c hc
    obtain ⟨cf, cx, _, hcf, hcx⟩ := extractMin_subterm_closed G hc
    refine .app (ihf cf hcf) (ihx cx hcx) ?_
    cases hlook : distillLookup G f x with
    | none => rfl
    | some r =>
      have hmem := (distillLookup_eq_some_iff G).mp hlook
      obtain ⟨a, b, c', he', ha, hb, hc', hne⟩ := (mem_distillRules_iff G).mp hmem
      have hra := extractMin_represents G ha
      have hrb := extractMin_represents G hb
      have hrc := extractMin_represents G hc
      have hrc' : Represents G (.app f x) c' := .app hra hrb he'
      have hceq : c = c' := hrc.unique hrc'
      subst hceq
      rw [hc] at hc'
      exact (hne (Option.some.inj hc')).elim

/-- **Interreduction (zero critical pairs):** for every distilled rule
`((ta, tb), tc) ∈ distillRules G`, both LHS children `ta, tb` and the RHS `tc`
are completely irreducible under `distillLookup G`. -/
theorem distillRules_interreduced {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term}
    (h : ((ta, tb), tc) ∈ distillRules G) :
    Irreducible (distillLookup G) ta ∧
    Irreducible (distillLookup G) tb ∧
    Irreducible (distillLookup G) tc := by
  obtain ⟨a, b, c, _, ha, hb, hc, _⟩ := (mem_distillRules_iff G).mp h
  exact ⟨extractMin_irreducible G ta a ha,
    extractMin_irreducible G tb b hb,
    extractMin_irreducible G tc c hc⟩

/-! ### 6. Single-pass bottom-up canonicalization and full confluence -/

/-- Single-pass bottom-up hash-cons canonicalizer using constructor table `tbl`. -/
def canonBottomUp (tbl : Term → Term → Option Term) : Term → Term
  | .s => .s
  | .k => .k
  | .j => .j
  | .app f x =>
    (tbl (canonBottomUp tbl f) (canonBottomUp tbl x)).getD
      (.app (canonBottomUp tbl f) (canonBottomUp tbl x))

theorem canonBottomUp_of_irreducible {tbl : Term → Term → Option Term} {t : Term}
    (h : Irreducible tbl t) : canonBottomUp tbl t = t := by
  induction h with
  | s | k | j => rfl
  | app _ _ hnone ihf ihx =>
    simp [canonBottomUp, ihf, ihx, hnone]

/-- **One-pass bottom-up completeness:** for every term `t` represented in
class `c` of `G`, a single bottom-up pass computes the exact `termLt`-minimal
representative `extractMin G c`. -/
theorem canonBottomUp_eq_extractMin {m : Nat} (G : FiniteEGraph m) {t : Term} {c : Fin m}
    (h : Represents G t c) :
    extractMin G c = some (canonBottomUp (distillLookup G) t) := by
  induction h with
  | @s c he =>
    obtain ⟨r, hreq, hrrep, hrmin⟩ := extractMin_exact G ⟨.s, .s he⟩
    have hle : termLe .s r := Represents.const_minimal (Or.inl rfl) (.s he) hrrep
    have heq : r = .s := termLe_antisymm (hrmin .s (.s he)) hle
    subst heq; exact hreq
  | @k c he =>
    obtain ⟨r, hreq, hrrep, hrmin⟩ := extractMin_exact G ⟨.k, .k he⟩
    have hle : termLe .k r := Represents.const_minimal (Or.inr (Or.inl rfl)) (.k he) hrrep
    have heq : r = .k := termLe_antisymm (hrmin .k (.k he)) hle
    subst heq; exact hreq
  | @j c he =>
    obtain ⟨r, hreq, hrrep, hrmin⟩ := extractMin_exact G ⟨.j, .j he⟩
    have hle : termLe .j r := Represents.const_minimal (Or.inr (Or.inr rfl)) (.j he) hrrep
    have heq : r = .j := termLe_antisymm (hrmin .j (.j he)) hle
    subst heq; exact hreq
  | @app f x cf cx c hrf hrx he ihf ihx =>
    let ta := canonBottomUp (distillLookup G) f
    let tb := canonBottomUp (distillLookup G) x
    obtain ⟨tc, htc, _, _⟩ := extractMin_exact G ⟨.app f x, .app hrf hrx he⟩
    change extractMin G c = some ((distillLookup G ta tb).getD (.app ta tb))
    by_cases heq : Term.app ta tb = tc
    · have hnone : distillLookup G ta tb = none := by
        cases hlook : distillLookup G ta tb with
        | none => rfl
        | some r =>
          have hmem := (distillLookup_eq_some_iff G).mp hlook
          obtain ⟨a', b', c', he', ha', hb', hc', hne⟩ := (mem_distillRules_iff G).mp hmem
          have ha_eq : cf = a' :=
            (extractMin_represents G ihf).unique (extractMin_represents G ha')
          have hb_eq : cx = b' :=
            (extractMin_represents G ihx).unique (extractMin_represents G hb')
          subst ha_eq; subst hb_eq
          have hc_eq : c = c' := G.congruenceClosed (.app cf cx) c c' he he'
          subst hc_eq
          rw [htc] at hc'
          have hreq : tc = r := Option.some.inj hc'
          exact (hne (heq.trans hreq)).elim
      rw [hnone, Option.getD_none, heq, htc]
    · have hmem : ((ta, tb), tc) ∈ distillRules G :=
        (mem_distillRules_iff G).mpr ⟨cf, cx, c, he, ihf, ihx, htc, heq⟩
      have hlook : distillLookup G ta tb = some tc := (distillLookup_eq_some_iff G).mpr hmem
      rw [hlook, Option.getD_some, htc]

theorem canonBottomUp_complete_eq {m : Nat} (G : FiniteEGraph m) {t₁ t₂ : Term} {c : Fin m}
    (h₁ : Represents G t₁ c) (h₂ : Represents G t₂ c) :
    canonBottomUp (distillLookup G) t₁ = canonBottomUp (distillLookup G) t₂ := by
  have e₁ := canonBottomUp_eq_extractMin G h₁
  have e₂ := canonBottomUp_eq_extractMin G h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- Global `H*` soundness of `canonBottomUp (distillLookup G)` on every term
(including terms outside `G`). -/
theorem canonBottomUp_sound {m : Nat} (G : FiniteEGraph m) (t : Term) :
    denoteTerm (canonBottomUp (distillLookup G) t) = denoteTerm t := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    rw [canonBottomUp]
    cases hlook : distillLookup G (canonBottomUp (distillLookup G) f)
        (canonBottomUp (distillLookup G) x) with
    | none =>
      rw [Option.getD_none]
      exact congrArg₂ Behavior.app ihf ihx
    | some r =>
      rw [Option.getD_some]
      have hs := (distillRules_sound G ((distillLookup_eq_some_iff G).mp hlook)).1
      exact hs.symm.trans (congrArg₂ Behavior.app ihf ihx)

/-- Output of `canonBottomUp (distillLookup G)` is always irreducible. -/
theorem canonBottomUp_irreducible {m : Nat} (G : FiniteEGraph m) (t : Term) :
    Irreducible (distillLookup G) (canonBottomUp (distillLookup G) t) := by
  induction t with
  | s => exact .s
  | k => exact .k
  | j => exact .j
  | app f x ihf ihx =>
    rw [canonBottomUp]
    cases hlook : distillLookup G (canonBottomUp (distillLookup G) f)
        (canonBottomUp (distillLookup G) x) with
    | none =>
      rw [Option.getD_none]
      exact .app ihf ihx hlook
    | some r =>
      rw [Option.getD_some]
      exact (distillRules_interreduced G ((distillLookup_eq_some_iff G).mp hlook)).2.2

/-- Global idempotence of `canonBottomUp (distillLookup G)` on every `Term`. -/
theorem canonBottomUp_idem {m : Nat} (G : FiniteEGraph m) (t : Term) :
    canonBottomUp (distillLookup G) (canonBottomUp (distillLookup G) t) =
      canonBottomUp (distillLookup G) t :=
  canonBottomUp_of_irreducible (canonBottomUp_irreducible G t)

/-- One-step arbitrary-position contextual rewrite under table `tbl`. -/
inductive RewriteStep (tbl : Term → Term → Option Term) : Term → Term → Prop where
  | root {f x r : Term} : tbl f x = some r → RewriteStep tbl (.app f x) r
  | appL {f f' x : Term} : RewriteStep tbl f f' → RewriteStep tbl (.app f x) (.app f' x)
  | appR {f x x' : Term} : RewriteStep tbl x x' → RewriteStep tbl (.app f x) (.app f x')

/-- Reflexive-transitive closure of `RewriteStep`. -/
abbrev RewriteSteps (tbl : Term → Term → Option Term) : Term → Term → Prop :=
  Relation.ReflTransGen (RewriteStep tbl)

theorem RewriteStep.distill_termLt {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillLookup G) t u) : termLt u t := by
  induction h with
  | root hl =>
    exact (distillRules_sound G ((distillLookup_eq_some_iff G).mp hl)).2
  | appL _ ih => exact termLt_app_mono_left ih _
  | appR _ ih => exact termLt_app_mono_right _ ih

/-- **Strong normalization:** arbitrary-order contextual rewriting under
`distillLookup G` always terminates. -/
theorem distill_terminates {m : Nat} (G : FiniteEGraph m) :
    WellFounded (fun u t => RewriteStep (distillLookup G) t u) :=
  Subrelation.wf (fun h => h.distill_termLt) termLt_wf

private theorem RewriteSteps.appL {tbl : Term → Term → Option Term} {f f' x : Term}
    (h : RewriteSteps tbl f f') : RewriteSteps tbl (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appL hstep)

private theorem RewriteSteps.appR {tbl : Term → Term → Option Term} {f x x' : Term}
    (h : RewriteSteps tbl x x') : RewriteSteps tbl (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appR hstep)

/-- `canonBottomUp tbl t` is always reachable from `t` by valid `RewriteStep`s. -/
theorem rewriteSteps_to_canonBottomUp (tbl : Term → Term → Option Term) (t : Term) :
    RewriteSteps tbl t (canonBottomUp tbl t) := by
  induction t with
  | s | k | j => exact .refl
  | app f x ihf ihx =>
    rw [canonBottomUp]
    have hchildren : RewriteSteps tbl (.app f x)
        (.app (canonBottomUp tbl f) (canonBottomUp tbl x)) :=
      (RewriteSteps.appL ihf).trans (RewriteSteps.appR ihx)
    cases hlook : tbl (canonBottomUp tbl f) (canonBottomUp tbl x) with
    | none => rw [Option.getD_none]; exact hchildren
    | some r =>
      rw [Option.getD_some]
      exact hchildren.tail (.root hlook)

/-- Every single arbitrary-order rewrite step preserves `canonBottomUp (distillLookup G)`. -/
theorem RewriteStep.preserves_canonBottomUp {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillLookup G) t u) :
    canonBottomUp (distillLookup G) u = canonBottomUp (distillLookup G) t := by
  induction h with
  | @root f x r hl =>
    obtain ⟨hf, hx, hr⟩ := distillRules_interreduced G ((distillLookup_eq_some_iff G).mp hl)
    have hcf := canonBottomUp_of_irreducible hf
    have hcx := canonBottomUp_of_irreducible hx
    have hcr := canonBottomUp_of_irreducible hr
    conv_rhs => rw [canonBottomUp]
    rw [hcf, hcx, hl, Option.getD_some, hcr]
  | appL _ ih =>
    simp only [canonBottomUp, ih]
  | appR _ ih =>
    simp only [canonBottomUp, ih]

theorem RewriteSteps.preserves_canonBottomUp {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteSteps (distillLookup G) t u) :
    canonBottomUp (distillLookup G) u = canonBottomUp (distillLookup G) t := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.preserves_canonBottomUp.trans ih

/-- **Full Church–Rosser confluence** of arbitrary-order ground rewriting under
`distillLookup G`. -/
theorem distill_confluent {m : Nat} (G : FiniteEGraph m) {t u₁ u₂ : Term}
    (h₁ : RewriteSteps (distillLookup G) t u₁)
    (h₂ : RewriteSteps (distillLookup G) t u₂) :
    ∃ w, RewriteSteps (distillLookup G) u₁ w ∧ RewriteSteps (distillLookup G) u₂ w := by
  refine ⟨canonBottomUp (distillLookup G) t, ?_, ?_⟩
  · rw [← h₁.preserves_canonBottomUp]
    exact rewriteSteps_to_canonBottomUp _ u₁
  · rw [← h₂.preserves_canonBottomUp]
    exact rewriteSteps_to_canonBottomUp _ u₂

private theorem irreducible_of_no_step {tbl : Term → Term → Option Term} {t : Term}
    (h : ∀ u, ¬ RewriteStep tbl t u) : Irreducible tbl t := by
  induction t with
  | s => exact .s
  | k => exact .k
  | j => exact .j
  | app f x ihf ihx =>
    refine .app (ihf fun f' hf' => h (.app f' x) (.appL hf'))
      (ihx fun x' hx' => h (.app f x') (.appR hx')) ?_
    cases hlook : tbl f x with
    | none => rfl
    | some r => exact (h r (.root hlook)).elim

/-- **Unique normal form:** every terminating arbitrary-order rewrite sequence
from `t` ends at `canonBottomUp (distillLookup G) t`. -/
theorem distill_unique_nf {m : Nat} (G : FiniteEGraph m) {t u : Term}
    (hsteps : RewriteSteps (distillLookup G) t u)
    (hnf : ∀ v, ¬ RewriteStep (distillLookup G) u v) :
    u = canonBottomUp (distillLookup G) t := by
  have hirr := irreducible_of_no_step hnf
  rw [← hsteps.preserves_canonBottomUp, canonBottomUp_of_irreducible hirr]

/-! ### 7. Conflict-free sequential one-pass loading -/

/-- Strict single-value hash-cons table insertion for one rule `((f, x), r)`:
requires that `f`, `x`, and `r` are unchanged by `canonBottomUp tbl` and that
the key `(f, x)` is not yet occupied. -/
def loadRuleStrict (tbl : Term → Term → Option Term) (rule : BinRule) :
    Option (Term → Term → Option Term) :=
  let ((f, x), r) := rule
  if canonBottomUp tbl f = f ∧ canonBottomUp tbl x = x ∧
     canonBottomUp tbl r = r ∧ tbl f x = none then
    some (fun a b => if a = f ∧ b = x then some r else tbl a b)
  else
    none

/-- Sequentially load a list of rules into an initially empty table, failing on
any key collision or rule mutation. -/
def loadRulesSeqFrom (tbl : Term → Term → Option Term) :
    List BinRule → Option (Term → Term → Option Term)
  | [] => some tbl
  | rule :: rest =>
    match loadRuleStrict tbl rule with
    | none => none
    | some tbl' => loadRulesSeqFrom tbl' rest

/-- Sequentially load a list of rules into the empty hash-cons table. -/
def loadRulesSeq (rules : List BinRule) : Option (Term → Term → Option Term) :=
  loadRulesSeqFrom (fun _ _ => none) rules

private theorem irreducible_mono {tbl₁ tbl₂ : Term → Term → Option Term}
    (hsub : ∀ f x, tbl₁ f x ≠ none → tbl₂ f x ≠ none) {t : Term}
    (h : Irreducible tbl₂ t) : Irreducible tbl₁ t := by
  induction h with
  | s => exact .s
  | k => exact .k
  | j => exact .j
  | app _ _ hnone ihf ihx =>
    refine .app ihf ihx ?_
    cases h1 : tbl₁ _ _ with
    | none => rfl
    | some r => exact (hsub _ _ (by rw [h1]; simp) hnone).elim

private theorem loadRulesSeqFrom_interreduced {tbl_full tbl : Term → Term → Option Term}
    (rules : List BinRule)
    (hnodup : (rules.map Prod.fst).Nodup)
    (hsub : ∀ f x r, tbl f x = some r → tbl_full f x = some r)
    (hdisj : ∀ p ∈ rules, tbl p.1.1 p.1.2 = none)
    (hirr : ∀ p ∈ rules, Irreducible tbl_full p.1.1 ∧ Irreducible tbl_full p.1.2 ∧
      Irreducible tbl_full p.2)
    (hfull : ∀ p ∈ rules, tbl_full p.1.1 p.1.2 = some p.2) :
    ∃ tbl', loadRulesSeqFrom tbl rules = some tbl' ∧
      ∀ a b, tbl' a b = (rulesLookup rules a b).or (tbl a b) := by
  induction rules generalizing tbl with
  | nil =>
    refine ⟨tbl, rfl, fun a b => by simp [rulesLookup]⟩
  | cons p rest ih =>
    rcases p with ⟨⟨f, x⟩, r⟩
    have hnodup' : (f, x) ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hnodup
    have hsub_ne : ∀ a b, tbl a b ≠ none → tbl_full a b ≠ none := by
      intro a b hab
      cases h1 : tbl a b with
      | none => exact (hab h1).elim
      | some v => rw [hsub a b v h1]; simp
    obtain ⟨hf_irr, hx_irr, hr_irr⟩ := hirr ((f, x), r) List.mem_cons_self
    have hf_eq : canonBottomUp tbl f = f :=
      canonBottomUp_of_irreducible (irreducible_mono hsub_ne hf_irr)
    have hx_eq : canonBottomUp tbl x = x :=
      canonBottomUp_of_irreducible (irreducible_mono hsub_ne hx_irr)
    have hr_eq : canonBottomUp tbl r = r :=
      canonBottomUp_of_irreducible (irreducible_mono hsub_ne hr_irr)
    have hnone : tbl f x = none := hdisj ((f, x), r) List.mem_cons_self
    let tbl₁ : Term → Term → Option Term :=
      fun a b => if a = f ∧ b = x then some r else tbl a b
    have hload : loadRuleStrict tbl ((f, x), r) = some tbl₁ := by
      unfold loadRuleStrict
      exact ite_eq_left ⟨hf_eq, hx_eq, hr_eq, hnone⟩
    have hsub₁ : ∀ a b v, tbl₁ a b = some v → tbl_full a b = some v := by
      intro a b v hv
      dsimp only [tbl₁] at hv
      by_cases hab : a = f ∧ b = x
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, Option.some.injEq] at hv
        subst hv
        exact hfull ((a, b), r) List.mem_cons_self
      · rw [ite_eq_right hab] at hv
        exact hsub a b v hv
    have hdisj₁ : ∀ q ∈ rest, tbl₁ q.1.1 q.1.2 = none := by
      intro q hq
      dsimp only [tbl₁]
      have hne : ¬ (q.1.1 = f ∧ q.1.2 = x) := by
        rintro ⟨h1, h2⟩
        apply hnodup'.1
        refine List.mem_map.mpr ⟨q, hq, ?_⟩
        exact Prod.ext h1 h2
      rw [ite_eq_right hne]
      exact hdisj q (List.mem_cons_of_mem _ hq)
    obtain ⟨tbl', hseq, hspec⟩ := ih hnodup'.2 hsub₁ hdisj₁
      (fun q hq => hirr q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfull q (List.mem_cons_of_mem _ hq))
    refine ⟨tbl', ?_, fun a b => ?_⟩
    · simp only [loadRulesSeqFrom, hload, hseq]
    · rw [hspec a b]
      unfold rulesLookup
      simp only [List.find?_cons]
      by_cases hab : (f, x) = (a, b)
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        have hnot_rest : rest.find? (fun q => decide (q.1 = (f, x))) = none := by
          rw [List.find?_eq_none]
          intro q hq hdec
          have hqeq : q.1 = (f, x) := of_decide_eq_true hdec
          exact hnodup'.1 (List.mem_map.mpr ⟨q, hq, hqeq⟩)
        simp [hnot_rest, tbl₁]
      · have hne_ab : ¬ (a = f ∧ b = x) := by
          rintro ⟨rfl, rfl⟩; exact hab rfl
        have hdec : decide ((f, x) = (a, b)) = false := decide_eq_false hab
        rw [hdec]
        simp only [Option.or, tbl₁, ite_eq_right hne_ab]

private theorem distillRules_keys_nodup {m : Nat} (G : FiniteEGraph m) :
    ((distillRules G).map Prod.fst).Nodup := by
  have hnodup_all : (distillRules G).Nodup := List.nodup_dedup _
  rw [List.nodup_map_iff_inj_on hnodup_all]
  intro p₁ hp₁ p₂ hp₂ hkey
  rcases p₁ with ⟨⟨f₁, x₁⟩, r₁⟩
  rcases p₂ with ⟨⟨f₂, x₂⟩, r₂⟩
  simp only [Prod.mk.injEq] at hkey
  rcases hkey with ⟨rfl, rfl⟩
  exact congrArg (fun r => ((f₁, x₁), r)) (distillRules_functional G hp₁ hp₂)

/-- **Zero-collision sequential loading:** installing any permutation of
`distillRules G` one by one into a strict single-value hash-cons table succeeds
with zero collisions and zero rule mutations, reproducing `distillLookup G`. -/
theorem loadRulesSeq_distill_eq {m : Nat} (G : FiniteEGraph m)
    (rules : List BinRule) (hperm : rules.Perm (distillRules G)) :
    ∃ tbl, loadRulesSeq rules = some tbl ∧ ∀ a b, tbl a b = distillLookup G a b := by
  have hnodup : (rules.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (distillRules_keys_nodup G)
  have hmem : ∀ p ∈ rules, p ∈ distillRules G := fun p hp => hperm.subset hp
  obtain ⟨tbl, hload, hspec⟩ := loadRulesSeqFrom_interreduced (tbl_full := distillLookup G)
    (tbl := fun _ _ => none) rules hnodup
    (fun _ _ _ h => by cases h)
    (fun _ _ => rfl)
    (fun p hp => distillRules_interreduced G (hmem p hp))
    (fun p hp => (distillLookup_eq_some_iff G).mpr (hmem p hp))
  refine ⟨tbl, hload, fun a b => ?_⟩
  rw [hspec a b, Option.or_none]
  cases hl : rulesLookup rules a b with
  | some r =>
    have hmr : ((a, b), r) ∈ distillRules G := hmem _ (mem_of_rulesLookup_eq_some hl)
    exact ((distillLookup_eq_some_iff G).mpr hmr).symm
  | none =>
    cases hd : distillLookup G a b with
    | none => rfl
    | some r =>
      have hmr : ((a, b), r) ∈ rules := hperm.symm.subset ((distillLookup_eq_some_iff G).mp hd)
      have hfunc : ∀ {f x r₁ r₂}, ((f, x), r₁) ∈ rules → ((f, x), r₂) ∈ rules → r₁ = r₂ :=
        fun h₁ h₂ => distillRules_functional G (hmem _ h₁) (hmem _ h₂)
      have hsome := rulesLookup_eq_some_of_mem hfunc hmr
      rw [hl] at hsome
      cases hsome

/-! ### 8. Exponential DAG compression in a linear-size E-graph -/

def dagSkkTerm : Term := .app (.app .s .k) .k
def dagSksTerm : Term := .app (.app .s .k) .s

private theorem denoteTerm_dagSkk_eq_dagSks : denoteTerm dagSkkTerm = denoteTerm dagSksTerm := by
  apply Behavior.ext
  intro x
  change Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k)) x =
    Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .s)) x
  rw [behav_app_s, behav_app_s, behav_app_k, behav_app_k]

private theorem denoteTerm_dagSkk_apply (x : Behavior) :
    Behavior.app (denoteTerm dagSkkTerm) x = x := by
  change Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k)) x = x
  rw [behav_app_s, behav_app_k]

/-- Spine of `n + 1` choices between `S K K` and `S K S` controlled by a bit
vector `Fin (n + 1) → Bool`. -/
def dagSpineTerm : (n : Nat) → (Fin (n + 1) → Bool) → Term
  | 0, f => if f 0 then dagSkkTerm else dagSksTerm
  | n + 1, f =>
    Term.app (if f 0 then dagSkkTerm else dagSksTerm) (dagSpineTerm n (fun i => f i.succ))

private theorem dagSpineTerm_injective (n : Nat) : Function.Injective (dagSpineTerm n) := by
  induction n with
  | zero =>
    intro f g h
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    unfold dagSpineTerm at h
    cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg, dagSkkTerm, dagSksTerm] at h ⊢
  | succ n ih =>
    intro f g h
    unfold dagSpineTerm at h
    injection h with hhead htail
    have h0 : f 0 = g 0 := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg, dagSkkTerm, dagSksTerm] at hhead ⊢
    have hrest : (fun i : Fin (n + 1) => f i.succ) = (fun i : Fin (n + 1) => g i.succ) :=
      ih htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hrest j) i

def dagChainEdges (n : Nat) : List (ENode (n + 4) × Fin (n + 4)) :=
  let base : List (ENode (n + 4) × Fin (n + 4)) :=
    [ (.s, ⟨0, by omega⟩),
      (.k, ⟨1, by omega⟩),
      (.app ⟨0, by omega⟩ ⟨1, by omega⟩, ⟨2, by omega⟩),
      (.app ⟨2, by omega⟩ ⟨1, by omega⟩, ⟨3, by omega⟩),
      (.app ⟨2, by omega⟩ ⟨0, by omega⟩, ⟨3, by omega⟩) ]
  let spine : List (ENode (n + 4) × Fin (n + 4)) :=
    (List.finRange n).map fun i =>
      (.app ⟨3, by omega⟩ ⟨i.val + 3, by omega⟩, ⟨i.val + 4, by omega⟩)
  base ++ spine

def dagInterp (n : Nat) (c : Fin (n + 4)) : Behavior :=
  match c.val with
  | 0 => denoteTerm .s
  | 1 => denoteTerm .k
  | 2 => Behavior.app (denoteTerm .s) (denoteTerm .k)
  | _ => denoteTerm dagSkkTerm

/-- Explicit linear-size sound congruence-closed E-graph with `n + 4` classes
and `n + 5` E-nodes. -/
def dagEGraph (n : Nat) : FiniteEGraph (n + 4) where
  edges := dagChainEdges n
  interp := dagInterp n
  sound e c hmem := by
    unfold dagChainEdges at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hmem
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, rfl, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · exact denoteTerm_dagSkk_eq_dagSks.symm
    · change Behavior.app (dagInterp n ⟨3, _⟩) (dagInterp n ⟨i.val + 3, _⟩) =
        dagInterp n ⟨i.val + 4, _⟩
      have h1 : dagInterp n ⟨3, by omega⟩ = denoteTerm dagSkkTerm := rfl
      have h2 : dagInterp n ⟨i.val + 3, by omega⟩ = denoteTerm dagSkkTerm := rfl
      have h3 : dagInterp n ⟨i.val + 4, by omega⟩ = denoteTerm dagSkkTerm := rfl
      rw [h1, h2, h3, denoteTerm_dagSkk_apply]
  congruenceClosed e c₁ c₂ h₁ h₂ := by
    unfold dagChainEdges at h₁ h₂
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, rfl, rfl⟩ <;>
    rcases h₂ with (⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩) | ⟨j, he, rfl⟩ <;>
    try rfl
    all_goals
      try (cases he)
      try (injection he with h1 h2; injection h1 with h1'; omega)
      try (injection he with _ h2; have hval := congrArg Fin.val h2; dsimp only at hval; apply Fin.ext; dsimp only; omega)

private theorem dagEGraph_represents_spine (n : Nat) :
    ∀ k : Nat, (hk : k ≤ n) → ∀ g : Fin (k + 1) → Bool,
      Represents (dagEGraph n) (dagSpineTerm k g) ⟨k + 3, by omega⟩ := by
  have hmem_s : (ENode.s, (⟨0, by omega⟩ : Fin (n + 4))) ∈ (dagEGraph n).edges := by
    simp [dagEGraph, dagChainEdges]
  have hmem_k : (ENode.k, (⟨1, by omega⟩ : Fin (n + 4))) ∈ (dagEGraph n).edges := by
    simp [dagEGraph, dagChainEdges]
  have hmem_sk : (ENode.app ⟨0, by omega⟩ ⟨1, by omega⟩, (⟨2, by omega⟩ : Fin (n + 4))) ∈
      (dagEGraph n).edges := by
    simp [dagEGraph, dagChainEdges]
  have hmem_skk : (ENode.app ⟨2, by omega⟩ ⟨1, by omega⟩, (⟨3, by omega⟩ : Fin (n + 4))) ∈
      (dagEGraph n).edges := by
    simp [dagEGraph, dagChainEdges]
  have hmem_sks : (ENode.app ⟨2, by omega⟩ ⟨0, by omega⟩, (⟨3, by omega⟩ : Fin (n + 4))) ∈
      (dagEGraph n).edges := by
    simp [dagEGraph, dagChainEdges]
  have hrep_skk : Represents (dagEGraph n) dagSkkTerm ⟨3, by omega⟩ :=
    .app (.app (.s hmem_s) (.k hmem_k) hmem_sk) (.k hmem_k) hmem_skk
  have hrep_sks : Represents (dagEGraph n) dagSksTerm ⟨3, by omega⟩ :=
    .app (.app (.s hmem_s) (.k hmem_k) hmem_sk) (.s hmem_s) hmem_sks
  intro k
  induction k with
  | zero =>
    intro _ g
    unfold dagSpineTerm
    split <;> assumption
  | succ k ih =>
    intro hk g
    unfold dagSpineTerm
    have hhead : Represents (dagEGraph n)
        (if g 0 = true then dagSkkTerm else dagSksTerm) ⟨3, by omega⟩ := by
      split <;> assumption
    have htail := ih (by omega) (fun i => g i.succ)
    have hedge : (ENode.app ⟨3, by omega⟩ ⟨k + 3, by omega⟩,
        (⟨k + 4, by omega⟩ : Fin (n + 4))) ∈ (dagEGraph n).edges := by
      unfold dagEGraph dagChainEdges
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨⟨k, by omega⟩, rfl⟩
    exact .app hhead htail hedge

/-- **Exponential DAG compression:** `dagEGraph n` has `n + 4` classes and
`n + 5` E-nodes, yet represents a `Finset` of `2^(n + 1)` syntactically distinct
terms in its top E-class, all mapped to a single canonical representative in one
bottom-up pass of `canonBottomUp (distillLookup (dagEGraph n))`. -/
theorem egraph_dag_compression (n : Nat) :
    (dagEGraph n).edges.length = n + 5 ∧
    ∃ S : Finset Term, S.card = 2 ^ (n + 1) ∧
      (∀ t ∈ S, Represents (dagEGraph n) t ⟨n + 3, by omega⟩) ∧
      ∃ r : Term, ∀ t ∈ S, canonBottomUp (distillLookup (dagEGraph n)) t = r := by
  have hlen : (dagEGraph n).edges.length = n + 5 := by
    simp [dagEGraph, dagChainEdges]
  let S : Finset Term := Finset.univ.image (dagSpineTerm n)
  have hcard : S.card = 2 ^ (n + 1) := by
    rw [Finset.card_image_of_injective _ (dagSpineTerm_injective n), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hrep : ∀ t ∈ S, Represents (dagEGraph n) t ⟨n + 3, by omega⟩ := by
    intro t ht
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
    exact dagEGraph_represents_spine n n le_rfl f
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.two_pow_pos (n + 1))
  obtain ⟨t₀, ht₀⟩ := hne
  refine ⟨hlen, S, hcard, hrep, canonBottomUp (distillLookup (dagEGraph n)) t₀, fun t ht => ?_⟩
  exact canonBottomUp_complete_eq (dagEGraph n) (hrep t ht) (hrep t₀ ht₀)

end Hstar.EGraph
