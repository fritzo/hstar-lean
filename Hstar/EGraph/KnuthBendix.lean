module

public import Hstar.EGraph.Distill
import Hstar.Solvability
import Mathlib.Data.Fintype.BigOperators

/-!
# Knuth–Bendix rewriting combined with a finite extensional E-graph

Provides a lightweight, reusable setup combining a strictly `termLt`-decreasing
schematic rewrite system `R : SchematicSystem` with the ground distilled
rewrite table `distillLookup G` of a finite sound congruence-closed E-graph `G`:

1. **`SchematicSystem`:** A sound, strictly `termLt`-decreasing,
   congruence-closed rewrite relation on `Term`, instantiated concretely by
   `kSchematic` (`K x y → x` under arbitrary contexts).
2. **`EGraphSaturated G R`:** Saturation hypothesis stating that `R`-reducts
   of terms represented in class `c` remain represented in class `c`.
3. **`KBStep R G` and `KBSteps R G`:** The combined rewrite relation
   `R ∪ distillLookup G` and its reflexive-transitive closure.
4. **Basic lemmas:**
   - Soundness (`KBStep.sound`, `KBSteps.sound`), congruence (`KBStep.appL`,
     `KBStep.appR`), strict `termLt`-decrease (`KBStep.termLt`), and strong
     normalization (`kb_terminates`).
   - `R`-irreducibility of canonical E-graph representatives and distilled
     rules under saturation (`extractMin_R_irreducible`,
     `distillRules_R_irreducible`), ruling out all proper-subterm overlaps
     between `R` and `distillRules G`.
   - Joinability of root overlaps (`kb_root_overlap_joinable`): any `R`-step
     from a distilled LHS `app f x` reduces in `KBSteps R G` to the distilled
     RHS `tc`.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)

/-! ### 1. Strictly `termLt`-decreasing schematic rewrite systems -/

/-- A schematic rewrite relation on `Term` that is sound in `H*`, strictly
decreasing under the simplification order `termLt`, and closed under
application contexts. -/
structure SchematicSystem where
  step : Term → Term → Prop
  sound : ∀ {t u : Term}, step t u → denoteTerm t = denoteTerm u
  decreasing : ∀ {t u : Term}, step t u → termLt u t
  appL : ∀ {f f' x : Term}, step f f' → step (.app f x) (.app f' x)
  appR : ∀ {f x x' : Term}, step x x' → step (.app f x) (.app f x')

/-- Contextual `K`-reduction `app (app K x) y → x`. -/
inductive KRuleStep : Term → Term → Prop where
  | root (x y : Term) : KRuleStep (.app (.app .k x) y) x
  | appL {f f' x : Term} : KRuleStep f f' → KRuleStep (.app f x) (.app f' x)
  | appR {f x x' : Term} : KRuleStep x x' → KRuleStep (.app f x) (.app f x')

/-- Concrete schematic system for contextual `K x y → x` rewriting. -/
def kSchematic : SchematicSystem where
  step := KRuleStep
  sound h := by
    induction h with
    | root x y => exact CombinatoryAlgebra.app_k (denoteTerm x) (denoteTerm y)
    | appL _ ih => exact congrArg (fun f => Behavior.app f (denoteTerm _)) ih
    | appR _ ih => exact congrArg (Behavior.app (denoteTerm _)) ih
  decreasing h := by
    induction h with
    | root x y =>
      exact termLt_trans (termLt_app_right .k x) (termLt_app_left (.app .k x) y)
    | appL _ ih => exact termLt_app_mono_left ih _
    | appR _ ih => exact termLt_app_mono_right _ ih
  appL := KRuleStep.appL
  appR := KRuleStep.appR

/-! ### 2. Saturation and the combined `R ∪ D` rewrite relation -/

/-- A finite E-graph `G` is saturated under `R` if every `R`-reduct of a
represented term stays represented in the same E-class. -/
def EGraphSaturated {m : Nat} (G : FiniteEGraph m) (R : SchematicSystem) : Prop :=
  ∀ {t u : Term} {c : Fin m}, Represents G t c → R.step t u → Represents G u c

/-- One step of the combined Knuth–Bendix + E-graph rewrite system
`R ∪ distillLookup G`. -/
def KBStep (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) (t u : Term) : Prop :=
  R.step t u ∨ RewriteStep (distillLookup G) t u

/-- Reflexive-transitive closure of `KBStep R G`. -/
abbrev KBSteps (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) : Term → Term → Prop :=
  Relation.ReflTransGen (KBStep R G)

theorem KBStep.of_R {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : R.step t u) : KBStep R G t u :=
  Or.inl h

theorem KBStep.of_distill {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillLookup G) t u) : KBStep R G t u :=
  Or.inr h

theorem KBSteps.of_distill {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteSteps (distillLookup G) t u) : KBSteps R G t u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.of_distill hstep)

theorem KBStep.appL {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBStep R G f f') : KBStep R G (.app f x) (.app f' x) :=
  h.elim (fun hr => Or.inl (R.appL hr)) (fun hd => Or.inr (.appL hd))

theorem KBStep.appR {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBStep R G x x') : KBStep R G (.app f x) (.app f x') :=
  h.elim (fun hr => Or.inl (R.appR hr)) (fun hd => Or.inr (.appR hd))

theorem KBSteps.appL {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBSteps R G f f') : KBSteps R G (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.appL

theorem KBSteps.appR {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBSteps R G x x') : KBSteps R G (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.appR

/-! ### 3. Soundness, termination, and overlap lemmas -/

private theorem RewriteStep.distill_sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillLookup G) t u) : denoteTerm t = denoteTerm u := by
  induction h with
  | root hl => exact (distillRules_sound G ((distillLookup_eq_some_iff G).mp hl)).1
  | appL _ ih => exact congrArg (fun f => Behavior.app f (denoteTerm _)) ih
  | appR _ ih => exact congrArg (Behavior.app (denoteTerm _)) ih

/-- Every `KBStep` preserves contextual `H*` denotation. -/
theorem KBStep.sound {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBStep R G t u) : denoteTerm t = denoteTerm u :=
  h.elim R.sound RewriteStep.distill_sound

theorem KBSteps.sound {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBSteps R G t u) : denoteTerm t = denoteTerm u := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.sound

/-- Every `KBStep` strictly decreases `termLt`. -/
theorem KBStep.termLt {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBStep R G t u) : termLt u t :=
  h.elim R.decreasing RewriteStep.distill_termLt

/-- **Strong normalization** of the combined system `R ∪ distillLookup G`. -/
theorem kb_terminates (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) :
    WellFounded (fun u t => KBStep R G t u) :=
  Subrelation.wf (fun h => h.termLt) termLt_wf

/-- Under saturation, every canonical E-class representative `extractMin G c`
is `R`-irreducible. -/
theorem extractMin_R_irreducible {m : Nat} {G : FiniteEGraph m} {R : SchematicSystem}
    (hsat : EGraphSaturated G R) {c : Fin m} {r : Term}
    (hr : extractMin G c = some r) : ∀ u, ¬ R.step r u := by
  intro u hstep
  have hrep_r : Represents G r c := extractMin_represents G hr
  have hrep_u : Represents G u c := hsat hrep_r hstep
  obtain ⟨r', hr', _, hrmin⟩ := extractMin_exact G ⟨r, hrep_r⟩
  rw [hr, Option.some.injEq] at hr'
  subst hr'
  exact termLt_irrefl u (termLt_of_termLt_of_termLe (R.decreasing hstep) (hrmin u hrep_u))

/-- **No proper-subterm overlaps:** under saturation, both LHS children and the
RHS of every distilled rule in `distillRules G` are `R`-irreducible. -/
theorem distillRules_R_irreducible {m : Nat} {G : FiniteEGraph m} {R : SchematicSystem}
    (hsat : EGraphSaturated G R) {ta tb tc : Term}
    (h : ((ta, tb), tc) ∈ distillRules G) :
    (∀ u, ¬ R.step ta u) ∧ (∀ u, ¬ R.step tb u) ∧ (∀ u, ¬ R.step tc u) := by
  obtain ⟨a, b, c, _, ha, hb, hc, _⟩ := (mem_distillRules_iff G).mp h
  exact ⟨extractMin_R_irreducible hsat ha,
    extractMin_R_irreducible hsat hb,
    extractMin_R_irreducible hsat hc⟩

/-- **Root-overlap joinability:** under saturation, if a distilled rule
`app f x → tc` overlaps at the root with an `R`-step `app f x → u`, then `u`
reduces in `KBSteps R G` directly to `tc`. -/
theorem kb_root_overlap_joinable {m : Nat} {G : FiniteEGraph m} {R : SchematicSystem}
    (hsat : EGraphSaturated G R) {f x tc u : Term}
    (hd : distillLookup G f x = some tc)
    (hr : R.step (.app f x) u) :
    KBSteps R G u tc := by
  have hmem := (distillLookup_eq_some_iff G).mp hd
  obtain ⟨a, b, c, he, ha, hb, hc, _⟩ := (mem_distillRules_iff G).mp hmem
  have hrep_app : Represents G (.app f x) c :=
    .app (extractMin_represents G ha) (extractMin_represents G hb) he
  have hrep_u : Represents G u c := hsat hrep_app hr
  have hcan := canonBottomUp_eq_extractMin G hrep_u
  rw [hc, Option.some.injEq] at hcan
  rw [hcan]
  exact KBSteps.of_distill (rewriteSteps_to_canonBottomUp (distillLookup G) u)

/-! ### 4. Newman's lemma and `K`-head-free distilled confluence (`distillNoK`) -/

/-- General Newman's lemma: any strongly normalizing, locally confluent
relation is confluent. -/
theorem newman_confluent {α : Type*} {r : α → α → Prop}
    (hwf : WellFounded (fun u t => r t u))
    (hloc : ∀ t u₁ u₂, r t u₁ → r t u₂ →
      ∃ w, Relation.ReflTransGen r u₁ w ∧ Relation.ReflTransGen r u₂ w) :
    ∀ t u₁ u₂, Relation.ReflTransGen r t u₁ → Relation.ReflTransGen r t u₂ →
      ∃ w, Relation.ReflTransGen r u₁ w ∧ Relation.ReflTransGen r u₂ w := by
  intro t
  refine hwf.induction (C := fun t => ∀ u₁ u₂, Relation.ReflTransGen r t u₁ →
    Relation.ReflTransGen r t u₂ →
    ∃ w, Relation.ReflTransGen r u₁ w ∧ Relation.ReflTransGen r u₂ w) t ?_
  intro t ih u₁ u₂ h₁ h₂
  rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨a₁, ha₁, h₁'⟩
  · exact ⟨u₂, h₂, .refl⟩
  · rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨a₂, ha₂, h₂'⟩
    · exact ⟨u₁, .refl, h₁⟩
    · obtain ⟨b, hb₁, hb₂⟩ := hloc t a₁ a₂ ha₁ ha₂
      obtain ⟨c₁, hc₁, hbc₁⟩ := ih a₁ ha₁ u₁ b h₁' hb₁
      obtain ⟨w, hcw, hu₂w⟩ := ih a₂ ha₂ c₁ u₂ (hb₂.trans hbc₁) h₂'
      exact ⟨w, hc₁.trans hcw, hu₂w⟩

/-- Every element reaches an irreducible normal form under a strongly
normalizing relation. -/
theorem exists_nf_of_wf {α : Type*} {r : α → α → Prop}
    (hwf : WellFounded (fun u t => r t u)) (t : α) :
    ∃ u, Relation.ReflTransGen r t u ∧ ∀ v, ¬ r u v := by
  refine hwf.induction (C := fun t => ∃ u, Relation.ReflTransGen r t u ∧ ∀ v, ¬ r u v) t ?_
  intro t ih
  by_cases h : ∃ u, r t u
  · obtain ⟨u, hu⟩ := h
    obtain ⟨nf, hsteps, hnf⟩ := ih u hu
    exact ⟨nf, Relation.ReflTransGen.head hu hsteps, hnf⟩
  · push Not at h
    exact ⟨t, .refl, h⟩

/-- Under confluence, normal forms are unique. -/
theorem unique_nf_of_confluent {α : Type*} {r : α → α → Prop}
    (hconf : ∀ t u₁ u₂, Relation.ReflTransGen r t u₁ → Relation.ReflTransGen r t u₂ →
      ∃ w, Relation.ReflTransGen r u₁ w ∧ Relation.ReflTransGen r u₂ w)
    {t u₁ u₂ : α} (h₁ : Relation.ReflTransGen r t u₁) (h₂ : Relation.ReflTransGen r t u₂)
    (hnf₁ : ∀ v, ¬ r u₁ v) (hnf₂ : ∀ v, ¬ r u₂ v) : u₁ = u₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := hconf t u₁ u₂ h₁ h₂
  have e₁ : u₁ = w := by
    rcases Relation.ReflTransGen.cases_head hw₁ with rfl | ⟨a, ha, _⟩
    · rfl
    · exact (hnf₁ a ha).elim
  have e₂ : u₂ = w := by
    rcases Relation.ReflTransGen.cases_head hw₂ with rfl | ⟨a, ha, _⟩
    · rfl
    · exact (hnf₂ a ha).elim
  exact e₁.trans e₂.symm

/-- `KRuleStep` is locally confluent (it has zero critical pairs). -/
theorem kRuleStep_locally_confluent :
    ∀ t u₁ u₂, KRuleStep t u₁ → KRuleStep t u₂ →
      ∃ w, Relation.ReflTransGen KRuleStep u₁ w ∧ Relation.ReflTransGen KRuleStep u₂ w := by
  intro t u₁ u₂ h₁
  induction h₁ generalizing u₂ with
  | root x y =>
    intro h₂
    cases h₂ with
    | root => exact ⟨x, .refl, .refl⟩
    | appL hf =>
      cases hf with
      | appL hk => cases hk
      | appR hx =>
        rename_i x'
        exact ⟨x', .single hx, .single (.root x' y)⟩
    | appR hy =>
      rename_i y'
      exact ⟨x, .refl, .single (.root x y')⟩
  | @appL f f' x hf₁ ih =>
    intro h₂
    cases h₂ with
    | root =>
      cases hf₁ with
      | appL hk => cases hk
      | appR hx =>
        rename_i x'
        exact ⟨x', .single (.root x' x), .single hx⟩
    | appL hf₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hf₂
      have hL : ∀ {a b : Term}, Relation.ReflTransGen KRuleStep a b →
          Relation.ReflTransGen KRuleStep (.app a x) (.app b x) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hs ihs => exact ihs.tail (.appL hs)
      exact ⟨.app w x, hL hw₁, hL hw₂⟩
    | appR hx₂ =>
      rename_i x'
      exact ⟨.app f' x', .single (.appR hx₂), .single (.appL hf₁)⟩
  | @appR f x x' hx₁ ih =>
    intro h₂
    cases h₂ with
    | root =>
      exact ⟨u₂, .single (.root u₂ x'), .refl⟩
    | appL hf₂ =>
      rename_i f'
      exact ⟨.app f' x', .single (.appL hf₂), .single (.appR hx₁)⟩
    | appR hx₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hx₂
      have hR : ∀ {a b : Term}, Relation.ReflTransGen KRuleStep a b →
          Relation.ReflTransGen KRuleStep (.app f a) (.app f b) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hs ihs => exact ihs.tail (.appR hs)
      exact ⟨.app f w, hR hw₁, hR hw₂⟩

/-- Distilled rules excluding `K`-headed LHS pairs `((.k, a), c)`.
Dropping `K`-headed ground rules eliminates all ground-inside-`KRuleStep`
critical pairs while preserving termination and interreduction. -/
def distillNoKRules {m : Nat} (G : FiniteEGraph m) : List BinRule :=
  (distillRules G).filter fun r => decide (r.1.1 ≠ .k)

/-- Lookup table for `distillNoKRules G`. -/
def distillNoKLookup {m : Nat} (G : FiniteEGraph m) : Term → Term → Option Term :=
  rulesLookup (distillNoKRules G)

theorem mem_distillNoKRules_iff {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term} :
    ((ta, tb), tc) ∈ distillNoKRules G ↔ ((ta, tb), tc) ∈ distillRules G ∧ ta ≠ .k := by
  simp [distillNoKRules]

theorem distillNoKLookup_eq_some_iff {m : Nat} (G : FiniteEGraph m) {f x r : Term} :
    distillNoKLookup G f x = some r ↔ distillLookup G f x = some r ∧ f ≠ .k := by
  unfold distillNoKLookup
  rw [distillLookup_eq_some_iff]
  constructor
  · intro h
    exact (mem_distillNoKRules_iff G).mp (mem_of_rulesLookup_eq_some h)
  · rintro ⟨hmem, hne⟩
    refine rulesLookup_eq_some_of_mem (fun h₁ h₂ =>
      distillRules_functional G ((mem_distillNoKRules_iff G).mp h₁).1
        ((mem_distillNoKRules_iff G).mp h₂).1) ?_
    exact (mem_distillNoKRules_iff G).mpr ⟨hmem, hne⟩

theorem distillNoKLookup_k_eq_none {m : Nat} (G : FiniteEGraph m) (a : Term) :
    distillNoKLookup G .k a = none := by
  cases h : distillNoKLookup G .k a with
  | none => rfl
  | some r => exact (((distillNoKLookup_eq_some_iff G).mp h).2 rfl).elim

theorem distillNoKLookup_eq_distillLookup_of_noKHead {m : Nat} (G : FiniteEGraph m)
    (hnoK : ∀ a, distillLookup G .k a = none) (f x : Term) :
    distillNoKLookup G f x = distillLookup G f x := by
  cases h : distillLookup G f x with
  | none =>
    cases h' : distillNoKLookup G f x with
    | none => rfl
    | some r =>
      have := ((distillNoKLookup_eq_some_iff G).mp h').1
      rw [h] at this; cases this
  | some r =>
    have hne : f ≠ .k := by
      intro hf; subst hf; rw [hnoK x] at h; cases h
    exact (distillNoKLookup_eq_some_iff G).mpr ⟨h, hne⟩

/-- Combined rewrite system `KRuleStep ∪ distillNoKLookup G`. -/
def KBNoKStep {m : Nat} (G : FiniteEGraph m) (t u : Term) : Prop :=
  KRuleStep t u ∨ RewriteStep (distillNoKLookup G) t u

/-- Reflexive-transitive closure of `KBNoKStep G`. -/
abbrev KBNoKSteps {m : Nat} (G : FiniteEGraph m) : Term → Term → Prop :=
  Relation.ReflTransGen (KBNoKStep G)

private theorem RewriteStep.of_distillNoK {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillNoKLookup G) t u) : RewriteStep (distillLookup G) t u := by
  induction h with
  | root hl => exact .root ((distillNoKLookup_eq_some_iff G).mp hl).1
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem KBNoKStep.toKBStep {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBNoKStep G t u) : KBStep kSchematic G t u :=
  h.elim Or.inl (fun hd => Or.inr hd.of_distillNoK)

theorem KBNoKStep.sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBNoKStep G t u) : denoteTerm t = denoteTerm u :=
  h.toKBStep.sound

theorem KBNoKSteps.sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBNoKSteps G t u) : denoteTerm t = denoteTerm u := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.sound

theorem kbNoK_terminates {m : Nat} (G : FiniteEGraph m) :
    WellFounded (fun u t => KBNoKStep G t u) :=
  Subrelation.wf (fun h => h.toKBStep.termLt) termLt_wf

private theorem KBNoKSteps.of_kRule {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : Relation.ReflTransGen KRuleStep t u) : KBNoKSteps G t u := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inl hs)

private theorem KBNoKStep.appL {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBNoKStep G f f') : KBNoKStep G (.app f x) (.app f' x) :=
  h.elim (fun hr => Or.inl (.appL hr)) (fun hd => Or.inr (.appL hd))

private theorem KBNoKStep.appR {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBNoKStep G x x') : KBNoKStep G (.app f x) (.app f x') :=
  h.elim (fun hr => Or.inl (.appR hr)) (fun hd => Or.inr (.appR hd))

private theorem KBNoKSteps.appL {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBNoKSteps G f f') : KBNoKSteps G (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.appL

private theorem KBNoKSteps.appR {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBNoKSteps G x x') : KBNoKSteps G (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.appR

private theorem no_distill_step_of_irreducible {tbl : Term → Term → Option Term} {t : Term}
    (hirr : Irreducible tbl t) : ∀ u, ¬ RewriteStep tbl t u := by
  intro u hstep
  induction hstep with
  | root hl =>
    cases hirr with
    | app _ _ hnone => rw [hnone] at hl; cases hl
  | appL _ ih =>
    cases hirr with
    | app hf _ _ => exact ih hf
  | appR _ ih =>
    cases hirr with
    | app _ hx _ => exact ih hx

private theorem distillNoK_locally_confluent {m : Nat} (G : FiniteEGraph m) :
    ∀ t u₁ u₂, RewriteStep (distillNoKLookup G) t u₁ → RewriteStep (distillNoKLookup G) t u₂ →
      ∃ w, Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) u₁ w ∧
        Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) u₂ w := by
  intro t u₁ u₂ h₁
  induction h₁ generalizing u₂ with
  | @root f x r hl₁ =>
    intro h₂
    have hmem := (distillLookup_eq_some_iff G).mp ((distillNoKLookup_eq_some_iff G).mp hl₁).1
    obtain ⟨hf_irr, hx_irr, _⟩ := distillRules_interreduced G hmem
    cases h₂ with
    | root hl₂ =>
      rw [hl₁] at hl₂
      exact ⟨r, .refl, Option.some.inj hl₂ ▸ .refl⟩
    | appL hf =>
      exact (no_distill_step_of_irreducible hf_irr _ hf.of_distillNoK).elim
    | appR hx =>
      exact (no_distill_step_of_irreducible hx_irr _ hx.of_distillNoK).elim
  | @appL f f' x hf₁ ih =>
    intro h₂
    cases h₂ with
    | root hl₂ =>
      have hmem := (distillLookup_eq_some_iff G).mp ((distillNoKLookup_eq_some_iff G).mp hl₂).1
      exact (no_distill_step_of_irreducible (distillRules_interreduced G hmem).1 _
        hf₁.of_distillNoK).elim
    | appL hf₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hf₂
      have hL : ∀ {a b : Term}, Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) a b →
          Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) (.app a x) (.app b x) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hs ihs => exact ihs.tail (.appL hs)
      exact ⟨.app w x, hL hw₁, hL hw₂⟩
    | appR hx₂ =>
      rename_i x'
      exact ⟨.app f' x', .single (.appR hx₂), .single (.appL hf₁)⟩
  | @appR f x x' hx₁ ih =>
    intro h₂
    cases h₂ with
    | root hl₂ =>
      have hmem := (distillLookup_eq_some_iff G).mp ((distillNoKLookup_eq_some_iff G).mp hl₂).1
      exact (no_distill_step_of_irreducible (distillRules_interreduced G hmem).2.1 _
        hx₁.of_distillNoK).elim
    | appL hf₂ =>
      rename_i f'
      exact ⟨.app f' x', .single (.appL hf₂), .single (.appR hx₁)⟩
    | appR hx₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hx₂
      have hR : ∀ {a b : Term}, Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) a b →
          Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) (.app f a) (.app f b) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hs ihs => exact ihs.tail (.appR hs)
      exact ⟨.app f w, hR hw₁, hR hw₂⟩

private theorem KBNoKSteps.of_distillNoK {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : Relation.ReflTransGen (RewriteStep (distillNoKLookup G)) t u) : KBNoKSteps G t u := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inr hs)

/-- Key root-overlap lemma for `distillNoKLookup`: if a distilled rule
`app (app K a) x → tc` overlaps at the root with `KRuleStep.root`, then `a = tc`
literally (no `K`-headed ground rules are needed to join them). -/
private theorem kbNoK_root_overlap_eq {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {a x tc : Term}
    (hd : distillLookup G (.app .k a) x = some tc) : a = tc := by
  have hmem := (distillLookup_eq_some_iff G).mp hd
  obtain ⟨cf, cx, c, he, hcf, hcx, hc, _⟩ := (mem_distillRules_iff G).mp hmem
  have hrep_app : Represents G (.app (.app .k a) x) c :=
    .app (extractMin_represents G hcf) (extractMin_represents G hcx) he
  have hrep_a : Represents G a c := hsat hrep_app (.root a x)
  have hcan := canonBottomUp_eq_extractMin G hrep_a
  have hf_irr : Irreducible (distillLookup G) (.app .k a) :=
    (distillRules_interreduced G hmem).1
  have ha_irr : Irreducible (distillLookup G) a := by
    cases hf_irr with
    | app _ ha _ => exact ha
  rw [canonBottomUp_of_irreducible ha_irr, hc, Option.some.injEq] at hcan
  exact hcan.symm

private theorem kbNoK_cross_joinable {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) :
    ∀ t u₁ u₂, KRuleStep t u₁ → RewriteStep (distillNoKLookup G) t u₂ →
      ∃ w, KBNoKSteps G u₁ w ∧ KBNoKSteps G u₂ w := by
  intro t u₁ u₂ hr
  induction hr generalizing u₂ with
  | root a x =>
    intro hd
    cases hd with
    | root hl =>
      have heq := kbNoK_root_overlap_eq hsat ((distillNoKLookup_eq_some_iff G).mp hl).1
      exact ⟨u₂, heq ▸ .refl, .refl⟩
    | appL hdf =>
      cases hdf with
      | root hlk => exact (by rw [distillNoKLookup_k_eq_none] at hlk; cases hlk)
      | appL hdk => cases hdk
      | appR hda =>
        rename_i a'
        exact ⟨a', .single (Or.inr hda), .single (Or.inl (.root a' x))⟩
    | appR hdx =>
      rename_i x'
      exact ⟨a, .refl, .single (Or.inl (.root a x'))⟩
  | @appL f f' x hrf ih =>
    intro hd
    cases hd with
    | root hl =>
      have hmem := (distillLookup_eq_some_iff G).mp ((distillNoKLookup_eq_some_iff G).mp hl).1
      exact ((distillRules_R_irreducible hsat hmem).1 f' hrf).elim
    | appL hdf =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdf
      exact ⟨.app w x, KBNoKSteps.appL hw₁, KBNoKSteps.appL hw₂⟩
    | appR hdx =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (.appR hdx)), .single (Or.inl (.appL hrf))⟩
  | @appR f x x' hrx ih =>
    intro hd
    cases hd with
    | root hl =>
      have hmem := (distillLookup_eq_some_iff G).mp ((distillNoKLookup_eq_some_iff G).mp hl).1
      exact ((distillRules_R_irreducible hsat hmem).2.1 x' hrx).elim
    | appL hdf =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (.appL hdf)), .single (Or.inl (.appR hrx))⟩
    | appR hdx =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdx
      exact ⟨.app f w, KBNoKSteps.appR hw₁, KBNoKSteps.appR hw₂⟩

/-- **Full Church–Rosser confluence** of `KBNoKStep G` (`kSchematic ∪ distillNoKLookup G`)
for every `kSchematic`-saturated finite E-graph `G`. -/
theorem kbNoK_confluent {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) :
    ∀ t u₁ u₂, KBNoKSteps G t u₁ → KBNoKSteps G t u₂ →
      ∃ w, KBNoKSteps G u₁ w ∧ KBNoKSteps G u₂ w := by
  refine newman_confluent (kbNoK_terminates G) fun t u₁ u₂ h₁ h₂ => ?_
  rcases h₁ with hr₁ | hd₁
  · rcases h₂ with hr₂ | hd₂
    · obtain ⟨w, hw₁, hw₂⟩ := kRuleStep_locally_confluent t u₁ u₂ hr₁ hr₂
      exact ⟨w, KBNoKSteps.of_kRule hw₁, KBNoKSteps.of_kRule hw₂⟩
    · exact kbNoK_cross_joinable hsat t u₁ u₂ hr₁ hd₂
  · rcases h₂ with hr₂ | hd₂
    · obtain ⟨w, hw₂, hw₁⟩ := kbNoK_cross_joinable hsat t u₂ u₁ hr₂ hd₁
      exact ⟨w, hw₁, hw₂⟩
    · obtain ⟨w, hw₁, hw₂⟩ := distillNoK_locally_confluent G t u₁ u₂ hd₁ hd₂
      exact ⟨w, KBNoKSteps.of_distillNoK hw₁, KBNoKSteps.of_distillNoK hw₂⟩

/-- **Unique normal form** under `KBNoKStep G` for every `kSchematic`-saturated `G`. -/
theorem kbNoK_unique_nf {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {t u₁ u₂ : Term}
    (h₁ : KBNoKSteps G t u₁) (h₂ : KBNoKSteps G t u₂)
    (hnf₁ : ∀ v, ¬ KBNoKStep G u₁ v) (hnf₂ : ∀ v, ¬ KBNoKStep G u₂ v) : u₁ = u₂ :=
  unique_nf_of_confluent (kbNoK_confluent hsat) h₁ h₂ hnf₁ hnf₂

/-- **Confluence of full `KBStep kSchematic G`** whenever `G` has no `K`-headed
distilled rules (`∀ a, distillLookup G .k a = none`). -/
theorem kb_kSchematic_confluent_of_noKHead {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic)
    (hnoK : ∀ a, distillLookup G .k a = none) :
    ∀ t u₁ u₂, KBSteps kSchematic G t u₁ → KBSteps kSchematic G t u₂ →
      ∃ w, KBSteps kSchematic G u₁ w ∧ KBSteps kSchematic G u₂ w := by
  have htbl : distillNoKLookup G = distillLookup G := by
    funext f x
    exact distillNoKLookup_eq_distillLookup_of_noKHead G hnoK f x
  have hstep : KBNoKStep G = KBStep kSchematic G := by
    funext t u
    simp only [KBNoKStep, KBStep, kSchematic, htbl]
  intro t u₁ u₂ h₁ h₂
  unfold KBSteps at h₁ h₂ ⊢
  rw [← hstep] at h₁ h₂ ⊢
  exact kbNoK_confluent hsat t u₁ u₂ h₁ h₂

/-! ### 5. Unconditional class-count bound for `KBStep`-irreducible terms in `G` -/

/-- A term is `KBStep R G`-irreducible if no combined rewrite step applies. -/
def KBIrreducible (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) (t : Term) : Prop :=
  ∀ u, ¬ KBStep R G t u

/-- Every `KBStep R G`-irreducible term represented in class `c` of `G` equals
`extractMin G c` (requires no confluence or saturation hypothesis). -/
theorem eq_extractMin_of_kbIrreducible_represents {R : SchematicSystem} {m : Nat}
    {G : FiniteEGraph m} {t : Term} {c : Fin m}
    (hirr : KBIrreducible R G t) (hrep : Represents G t c) :
    extractMin G c = some t := by
  have hdist_nf : ∀ v, ¬ RewriteStep (distillLookup G) t v := fun v hv => hirr v (Or.inr hv)
  have hcan : t = canonBottomUp (distillLookup G) t :=
    distill_unique_nf G .refl hdist_nf
  rw [hcan]
  exact canonBottomUp_eq_extractMin G hrep

/-- Any finite set of `KBStep R G`-irreducible terms all represented in `G` has
cardinality at most `m` (the number of E-classes of `G`). -/
theorem kbIrreducible_represented_card_le {R : SchematicSystem} {m : Nat}
    (G : FiniteEGraph m) (S : Finset Term)
    (hirr : ∀ t ∈ S, KBIrreducible R G t)
    (hrep : ∀ t ∈ S, ∃ c : Fin m, Represents G t c) :
    S.card ≤ m := by
  classical
  let f : {t // t ∈ S} → Fin m := fun x => Classical.choose (hrep x.1 x.2)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx : Represents G x.1 (f x) := Classical.choose_spec (hrep x.1 x.2)
    have hy : Represents G y.1 (f y) := Classical.choose_spec (hrep y.1 y.2)
    have ex := eq_extractMin_of_kbIrreducible_represents (hirr x.1 x.2) hx
    have ey := eq_extractMin_of_kbIrreducible_represents (hirr y.1 y.2) hy
    rw [hxy] at ex
    rw [ex, Option.some.injEq] at ey
    exact Subtype.ext ey
  calc
    S.card = S.attach.card := S.card_attach.symm
    _ = (S.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := by simp

/-! ### 6. Counterexample: `EGraphSaturated G kSchematic` alone does not imply confluence -/

private theorem denoteTerm_sk_eq_k_skk :
    denoteTerm (.app .s .k) = denoteTerm (.app .k (.app (.app .s .k) .k)) := by
  apply Observation.Behavior.ext
  intro x
  apply Observation.Behavior.ext
  intro y
  change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
    (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) x) y =
    CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.k : Behavior)
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) CombinatoryAlgebra.k)) x) y
  rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k, CombinatoryAlgebra.app_k,
    CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]

/-- 5-class sound congruence-closed E-graph containing `S K = K (S K K)`. -/
def nonConfluentCounterexampleGraph : FiniteEGraph 5 where
  edges := [(.s, 0), (.k, 1), (.j, 2), (.app 0 1, 3), (.app 3 1, 4), (.app 1 4, 3)]
  interp
    | 0 => denoteTerm .s
    | 1 => denoteTerm .k
    | 2 => denoteTerm .j
    | 3 => denoteTerm (.app .s .k)
    | 4 => denoteTerm (.app (.app .s .k) .k)
  sound := by
    intro e c hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact denoteTerm_sk_eq_k_skk.symm
  congruenceClosed := by
    intro e c₁ c₂ h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | cases h

private theorem counterexample_rep_0 {t : Term}
    (h : Represents nonConfluentCounterexampleGraph t 0) : t = .s := by
  cases h with
  | s _ => rfl
  | k he | j he | app _ _ he => simp [nonConfluentCounterexampleGraph] at he

private theorem counterexample_rep_1 {t : Term}
    (h : Represents nonConfluentCounterexampleGraph t 1) : t = .k := by
  cases h with
  | k _ => rfl
  | s he | j he | app _ _ he => simp [nonConfluentCounterexampleGraph] at he

private theorem counterexample_rep_k_app_3 {a : Term}
    (h : Represents nonConfluentCounterexampleGraph (.app .k a) 3) :
    Represents nonConfluentCounterexampleGraph a 4 := by
  cases h with
  | @app _ _ cf cx _ hf hx he =>
    simp only [nonConfluentCounterexampleGraph, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, ENode.app.injEq, reduceCtorEq, false_and, false_or] at he
    rcases he with ⟨⟨hcf, _⟩, _⟩ | ⟨_, h43⟩ | ⟨⟨_, hcx⟩, _⟩
    · subst hcf; exact (by cases counterexample_rep_0 hf)
    · exact (by cases h43)
    · subst hcx; exact hx

/-- The 5-class counterexample E-graph is saturated under `kSchematic`. -/
theorem nonConfluentCounterexampleGraph_saturated :
    EGraphSaturated nonConfluentCounterexampleGraph kSchematic := by
  intro t u c hrep hstep
  induction hstep generalizing c with
  | root a x =>
    cases hrep with
    | @app _ _ cf cx _ hf hx he =>
      simp only [nonConfluentCounterexampleGraph, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, ENode.app.injEq, reduceCtorEq, false_and, false_or] at he
      rcases he with ⟨⟨hcf, _⟩, _⟩ | ⟨⟨hcf, _⟩, hc⟩ | ⟨⟨hcf, _⟩, _⟩
      · subst hcf; exact (by cases counterexample_rep_0 hf)
      · subst hcf; subst hc; exact counterexample_rep_k_app_3 hf
      · subst hcf; exact (by cases counterexample_rep_1 hf)
  | appL _ ih =>
    cases hrep with
    | app hf hx he => exact .app (ih hf) hx he
  | appR _ ih =>
    cases hrep with
    | app hf hx he => exact .app hf (ih hx) he

/-- **Confluence counterexample:** `EGraphSaturated G kSchematic` alone does NOT
imply confluence of `KBStep kSchematic G`. The term `K (S K K) J` reduces in
one step to two distinct `KBStep kSchematic G`-normal forms `S K K` and `(S K) J`. -/
theorem kb_kSchematic_not_confluent :
    ∃ (m : Nat) (G : FiniteEGraph m),
      EGraphSaturated G kSchematic ∧
      ∃ t u₁ u₂ : Term,
        u₁ ≠ u₂ ∧
        KBStep kSchematic G t u₁ ∧
        KBStep kSchematic G t u₂ ∧
        KBIrreducible kSchematic G u₁ ∧
        KBIrreducible kSchematic G u₂ := by
  let G := nonConfluentCounterexampleGraph
  let sk : Term := .app .s .k
  let skk : Term := .app sk .k
  let skj : Term := .app sk .j
  let t : Term := .app (.app .k skk) .j
  have hdist : distillLookup G .k skk = some sk := by decide
  have hsk_none : distillLookup G .s .k = none := by decide
  have hskk_none : distillLookup G sk .k = none := by decide
  have hskj_none : distillLookup G sk .j = none := by decide
  have hskk_irr : KBIrreducible kSchematic G skk := by
    intro v hv
    rcases hv with hr | hd
    · change KRuleStep (.app (.app .s .k) .k) v at hr
      cases hr with
      | appL hr =>
        cases hr with
        | appL hr => cases hr
        | appR hr => cases hr
      | appR hr => cases hr
    · change RewriteStep (distillLookup G) (.app (.app .s .k) .k) v at hd
      cases hd with
      | root hl => rw [hskk_none] at hl; cases hl
      | appL hd =>
        cases hd with
        | root hl => rw [hsk_none] at hl; cases hl
        | appL hd => cases hd
        | appR hd => cases hd
      | appR hd => cases hd
  have hskj_irr : KBIrreducible kSchematic G skj := by
    intro v hv
    rcases hv with hr | hd
    · change KRuleStep (.app (.app .s .k) .j) v at hr
      cases hr with
      | appL hr =>
        cases hr with
        | appL hr => cases hr
        | appR hr => cases hr
      | appR hr => cases hr
    · change RewriteStep (distillLookup G) (.app (.app .s .k) .j) v at hd
      cases hd with
      | root hl => rw [hskj_none] at hl; cases hl
      | appL hd =>
        cases hd with
        | root hl => rw [hsk_none] at hl; cases hl
        | appL hd => cases hd
        | appR hd => cases hd
      | appR hd => cases hd
  refine ⟨5, G, nonConfluentCounterexampleGraph_saturated, t, skk, skj,
    by decide, Or.inl (.root skk .j), Or.inr (.appL (.root hdist)), hskk_irr, hskj_irr⟩

end Hstar.EGraph
