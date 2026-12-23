module

public import Hstar.EGraph.Distill
import Hstar.Solvability
import Mathlib.Data.Fintype.Card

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
5. **Confluence boundary, induced unary completion, and pruning:**
   - `kb_kSchematic_not_confluent`: counterexample showing `EGraphSaturated G kSchematic`
     alone does not imply confluence when `K`-headed ground rules exist.
   - `kbNoK_confluent`: confluence after dropping `K`-headed ground rules.
   - `inducedUnaryRules`, `KBCompletedStep`, `KBPrunedStep`: completing
     orientable `K`-headed overlaps (`termLt a (.app c .s)`) with induced unary
     rules `app c y → a`, proving exact one-step equivalence when pruning all
     root-covered ground rules (`kbPrunedStep_iff_kbCompletedStep`), and full
     Church–Rosser confluence under `KCancellative G` (`kbCompleted_confluent`,
     `kbPruned_confluent`).
6. **Budgeted `termLt`-prefix extraction (`prefixSubgraph`):**
   - Truncating `G` to any `termLt`-downward-closed prefix `termLe r B`
     preserves exact representatives (`extractMin_prefixSubgraph_eq`),
     `kSchematic`-saturation (`prefixSubgraph_kSchematic_saturated`),
     `K`-cancellativity (`prefixSubgraph_kCancellative`), bottom-up
     canonicalization agreement (`canonBottomUp_prefixSubgraph_eq`), and full
     pruned confluence (`kbPruned_prefixSubgraph_confluent`).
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

/-! ### 7. Induced unary completion and ground-rule pruning -/

/-- `Term.s` is the global `termLe`-minimum among all `Term`s. -/
theorem termLe_s (t : Term) : termLe .s t := by
  cases t with
  | s => exact Or.inr rfl
  | k => exact Or.inl rfl
  | j => exact Or.inl rfl
  | app f x =>
    left
    have hlt : termWeight .s < termWeight (.app f x) := by
      have hf := termWeight_pos f
      have hx := termWeight_pos x
      simp only [termWeight]; omega
    exact termLt_of_weight_lt hlt

/-- A unary rule `app c y → a` is uniformly `termLt`-decreasing for all `y`
if and only if `termLt a (.app c .s)`. -/
theorem forall_termLt_app_iff (a c : Term) :
    (∀ y : Term, termLt a (.app c y)) ↔ termLt a (.app c .s) := by
  constructor
  · intro h; exact h .s
  · intro h y
    rcases termLe_s y with hlt | rfl
    · exact termLt_trans h (termLt_app_mono_right c hlt)
    · exact h

/-- Left-cancellativity of `K` in `G`: if `K a₁` and `K a₂` represent the same
E-class, then `a₁` and `a₂` represent a common E-class. (Sound in `H*` because
`K` is injective.) -/
def KCancellative {m : Nat} (G : FiniteEGraph m) : Prop :=
  ∀ {a₁ a₂ : Term} {c : Fin m},
    Represents G (.app .k a₁) c → Represents G (.app .k a₂) c →
      ∃ ca : Fin m, Represents G a₁ ca ∧ Represents G a₂ ca

/-- Orientable induced unary rules `(c, a)` (standing for `app c y → a`)
derived from `K`-headed distilled rules `((.k, a), c)` where
`termLt a (.app c .s)`. -/
def inducedUnaryRules {m : Nat} (G : FiniteEGraph m) : List (Term × Term) :=
  (distillRules G).filterMap fun r =>
    if r.1.1 = .k ∧ termLt r.1.2 (.app r.2 .s) then some (r.2, r.1.2) else none

/-- Lookup table for `inducedUnaryRules G`. -/
def inducedUnaryLookup {m : Nat} (G : FiniteEGraph m) (c : Term) : Option Term :=
  ((inducedUnaryRules G).find? fun r => r.1 == c).map Prod.snd

theorem mem_inducedUnaryRules_iff {m : Nat} (G : FiniteEGraph m) {c a : Term} :
    (c, a) ∈ inducedUnaryRules G ↔
      ((.k, a), c) ∈ distillRules G ∧ termLt a (.app c .s) := by
  unfold inducedUnaryRules
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨f, x⟩, r⟩, hmem, hif⟩
    by_cases hcond : f = .k ∧ termLt x (.app r .s)
    · rw [ite_eq_left hcond] at hif
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      rcases hif with ⟨rfl, rfl⟩
      exact ⟨hcond.1 ▸ hmem, hcond.2⟩
    · rw [ite_eq_right hcond] at hif; cases hif
  · rintro ⟨hmem, hlt⟩
    refine ⟨((.k, a), c), hmem, ?_⟩
    simp [hlt]

theorem inducedUnaryRules_functional {m : Nat} {G : FiniteEGraph m}
    (hkan : KCancellative G) {c a₁ a₂ : Term}
    (h₁ : (c, a₁) ∈ inducedUnaryRules G) (h₂ : (c, a₂) ∈ inducedUnaryRules G) :
    a₁ = a₂ := by
  have hm₁ := ((mem_inducedUnaryRules_iff G).mp h₁).1
  have hm₂ := ((mem_inducedUnaryRules_iff G).mp h₂).1
  obtain ⟨k₁, ca₁, cc₁, he₁, hk₁, ha₁, hc₁, _⟩ := (mem_distillRules_iff G).mp hm₁
  obtain ⟨k₂, ca₂, cc₂, he₂, hk₂, ha₂, hc₂, _⟩ := (mem_distillRules_iff G).mp hm₂
  have hrep_c₁ : Represents G c cc₁ := extractMin_represents G hc₁
  have hrep_c₂ : Represents G c cc₂ := extractMin_represents G hc₂
  have hcc : cc₁ = cc₂ := Represents.unique hrep_c₁ hrep_c₂
  subst hcc
  have hrep_ka₁ : Represents G (.app .k a₁) cc₁ :=
    .app (extractMin_represents G hk₁) (extractMin_represents G ha₁) he₁
  have hrep_ka₂ : Represents G (.app .k a₂) cc₁ :=
    .app (extractMin_represents G hk₂) (extractMin_represents G ha₂) he₂
  obtain ⟨ca, hca₁, hca₂⟩ := hkan hrep_ka₁ hrep_ka₂
  have eq₁ : ca₁ = ca := Represents.unique (extractMin_represents G ha₁) hca₁
  have eq₂ : ca₂ = ca := Represents.unique (extractMin_represents G ha₂) hca₂
  subst eq₁; subst eq₂
  rw [ha₁] at ha₂
  exact Option.some.inj ha₂

theorem mem_of_inducedUnaryLookup_eq_some {m : Nat} {G : FiniteEGraph m} {c a : Term}
    (h : inducedUnaryLookup G c = some a) : (c, a) ∈ inducedUnaryRules G := by
  unfold inducedUnaryLookup at h
  cases hf : (inducedUnaryRules G).find? (fun r => r.1 == c) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hp1 : p.1 = c := beq_iff_eq.mp hpred
    rcases p with ⟨p1, p2⟩
    simp only at hp1 h
    subst hp1; subst h
    exact hmem

theorem inducedUnaryLookup_eq_some_iff {m : Nat} {G : FiniteEGraph m}
    (hkan : KCancellative G) {c a : Term} :
    inducedUnaryLookup G c = some a ↔
      ((.k, a), c) ∈ distillRules G ∧ termLt a (.app c .s) := by
  rw [← mem_inducedUnaryRules_iff G]
  constructor
  · exact mem_of_inducedUnaryLookup_eq_some
  · intro hmem
    unfold inducedUnaryLookup
    cases hf : (inducedUnaryRules G).find? (fun r => r.1 == c) with
    | none =>
      have hnot := (List.find?_eq_none.mp hf) (c, a) hmem
      simp at hnot
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_pred := List.find?_some hf
      have hp_eq : p.1 = c := beq_iff_eq.mp hp_pred
      rcases p with ⟨p1, p2⟩
      simp only at hp_eq
      subst hp_eq
      have h2 : p2 = a := inducedUnaryRules_functional hkan hp_mem hmem
      simp [h2]

/-- Contextual rewriting by the induced unary rules `app c y → a`. -/
inductive InducedUnaryStep {m : Nat} (G : FiniteEGraph m) : Term → Term → Prop where
  | root {c a : Term} (y : Term) :
      inducedUnaryLookup G c = some a → InducedUnaryStep G (.app c y) a
  | appL {f f' x : Term} :
      InducedUnaryStep G f f' → InducedUnaryStep G (.app f x) (.app f' x)
  | appR {f x x' : Term} :
      InducedUnaryStep G x x' → InducedUnaryStep G (.app f x) (.app f x')

theorem InducedUnaryStep.sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : InducedUnaryStep G t u) : denoteTerm t = denoteTerm u := by
  induction h with
  | @root c a y hl =>
    have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).1
    have heq : denoteTerm (.app .k a) = denoteTerm c := (distillRules_sound G hmem).1
    change CombinatoryAlgebra.app (denoteTerm c) (denoteTerm y) = denoteTerm a
    rw [← heq]
    exact CombinatoryAlgebra.app_k (denoteTerm a) (denoteTerm y)
  | appL _ ih => exact congrArg (fun f => Behavior.app f (denoteTerm _)) ih
  | appR _ ih => exact congrArg (Behavior.app (denoteTerm _)) ih

theorem InducedUnaryStep.termLt {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : InducedUnaryStep G t u) : termLt u t := by
  induction h with
  | @root c a y hl =>
    have hlt := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).2
    exact (forall_termLt_app_iff a c).mpr hlt y
  | appL _ ih => exact termLt_app_mono_left ih _
  | appR _ ih => exact termLt_app_mono_right _ ih

/-- Under `kSchematic`-saturation, every canonical E-class representative is
`InducedUnaryStep G`-irreducible. -/
theorem extractMin_inducedUnary_irreducible {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {c : Fin m} {r : Term}
    (hr : extractMin G c = some r) : ∀ u, ¬ InducedUnaryStep G r u := by
  intro u hstep
  induction hstep generalizing c with
  | @root f a y hl =>
    have hrep_fy : Represents G (.app f y) c := extractMin_represents G hr
    cases hrep_fy with
    | @app _ _ cf cy _ hf hy he =>
      have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).1
      obtain ⟨ck, ca, cf', he', hck, hca, hcf', _⟩ := (mem_distillRules_iff G).mp hmem
      have hcf_eq : cf' = cf := Represents.unique (extractMin_represents G hcf') hf
      subst hcf_eq
      have hrep_kaf : Represents G (.app .k a) cf' :=
        .app (extractMin_represents G hck) (extractMin_represents G hca) he'
      have hrep_a : Represents G a c := hsat (.app hrep_kaf hy he) (.root a y)
      obtain ⟨r', hr', _, hrmin⟩ := extractMin_exact G ⟨a, hrep_a⟩
      rw [hr, Option.some.injEq] at hr'
      subst hr'
      have hlt := (forall_termLt_app_iff a f).mpr
        ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).2 y
      exact termLt_irrefl a (termLt_of_termLt_of_termLe hlt (hrmin a hrep_a))
  | @appL f f' x hstep' ih =>
    obtain ⟨cf, _, _, hcf, _⟩ := extractMin_subterm_closed G hr
    exact ih hcf
  | @appR f x x' hstep' ih =>
    obtain ⟨_, cx, _, _, hcx⟩ := extractMin_subterm_closed G hr
    exact ih hcx

theorem distillRules_inducedUnary_irreducible {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {ta tb tc : Term}
    (h : ((ta, tb), tc) ∈ distillRules G) :
    (∀ u, ¬ InducedUnaryStep G ta u) ∧
    (∀ u, ¬ InducedUnaryStep G tb u) ∧
    (∀ u, ¬ InducedUnaryStep G tc u) := by
  obtain ⟨a, b, c, _, ha, hb, hc, _⟩ := (mem_distillRules_iff G).mp h
  exact ⟨extractMin_inducedUnary_irreducible hsat ha,
    extractMin_inducedUnary_irreducible hsat hb,
    extractMin_inducedUnary_irreducible hsat hc⟩

/-- Under `KCancellative G`, no induced unary LHS can itself have the form
`app K x` (ruling out root overlaps between `InducedUnaryStep` and `KRuleStep`). -/
theorem inducedUnaryLookup_app_k_eq_none {m : Nat} {G : FiniteEGraph m}
    (hkan : KCancellative G) (x : Term) :
    inducedUnaryLookup G (.app .k x) = none := by
  cases hl : inducedUnaryLookup G (.app .k x) with
  | none => rfl
  | some a =>
    have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).1
    obtain ⟨ck, ca, cc, he, hck, hca, hcc, hne⟩ := (mem_distillRules_iff G).mp hmem
    have hrep_ka : Represents G (.app .k a) cc :=
      .app (extractMin_represents G hck) (extractMin_represents G hca) he
    have hrep_kx : Represents G (.app .k x) cc := extractMin_represents G hcc
    obtain ⟨ca', hca₁, hca₂⟩ := hkan hrep_ka hrep_kx
    obtain ⟨_, cx, _, _, hcx⟩ := extractMin_subterm_closed G hcc
    have e₁ : ca = ca' := Represents.unique (extractMin_represents G hca) hca₁
    have e₂ : cx = ca' := Represents.unique (extractMin_represents G hcx) hca₂
    subst e₁; subst e₂
    rw [hca] at hcx
    have hax : a = x := Option.some.inj hcx
    exact (hne (by rw [hax])).elim

/-- Root-overlap equality between `InducedUnaryStep` and `distillLookup G`:
if `inducedUnaryLookup G f = some a` and `distillLookup G f x = some tc`,
then `a = tc` literally. -/
theorem inducedUnary_root_overlap_eq {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {f x a tc : Term}
    (hu : inducedUnaryLookup G f = some a)
    (hd : distillLookup G f x = some tc) : a = tc := by
  have hmem_u := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hu)).1
  have hmem_d := (distillLookup_eq_some_iff G).mp hd
  obtain ⟨ck, ca, cf₁, he₁, hck, hca, hcf₁, _⟩ := (mem_distillRules_iff G).mp hmem_u
  obtain ⟨cf₂, cx, cc, he₂, hcf₂, hcx, hcc, _⟩ := (mem_distillRules_iff G).mp hmem_d
  have hcf_eq : cf₁ = cf₂ :=
    Represents.unique (extractMin_represents G hcf₁) (extractMin_represents G hcf₂)
  subst hcf_eq
  have hrep_kaf : Represents G (.app .k a) cf₁ :=
    .app (extractMin_represents G hck) (extractMin_represents G hca) he₁
  have hrep_a : Represents G a cc :=
    hsat (.app hrep_kaf (extractMin_represents G hcx) he₂) (.root a x)
  have hcan := canonBottomUp_eq_extractMin G hrep_a
  have ha_irr : Irreducible (distillLookup G) a := (distillRules_interreduced G hmem_u).2.1
  rw [canonBottomUp_of_irreducible ha_irr, hcc, Option.some.injEq] at hcan
  exact hcan.symm

/-- Distilled ground rules retaining all orientable `K`-headed rules (dropping
only unorientable `K`-headed ground rules whose induced unary rule is not
uniformly `termLt`-decreasing). -/
def distillOrientableRules {m : Nat} (G : FiniteEGraph m) : List BinRule :=
  (distillRules G).filter fun r => decide (r.1.1 ≠ .k ∨ termLt r.1.2 (.app r.2 .s))

def distillOrientableLookup {m : Nat} (G : FiniteEGraph m) : Term → Term → Option Term :=
  rulesLookup (distillOrientableRules G)

/-- Whether an application `app f x` is already reducible at the root by
`kSchematic` or `inducedUnaryLookup G`. -/
def isRootCovered {m : Nat} (G : FiniteEGraph m) (f : Term) : Bool :=
  (match f with | .app .k _ => true | _ => false) || (inducedUnaryLookup G f).isSome

/-- Pruned ground rules: `distillOrientableRules G` with all ground entries
already covered at the root by `kSchematic` or `inducedUnaryLookup G` omitted. -/
def distillPrunedRules {m : Nat} (G : FiniteEGraph m) : List BinRule :=
  (distillOrientableRules G).filter fun r => !isRootCovered G r.1.1

def distillPrunedLookup {m : Nat} (G : FiniteEGraph m) : Term → Term → Option Term :=
  rulesLookup (distillPrunedRules G)

theorem mem_distillOrientableRules_iff {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term} :
    ((ta, tb), tc) ∈ distillOrientableRules G ↔
      ((ta, tb), tc) ∈ distillRules G ∧ (ta ≠ .k ∨ termLt tb (.app tc .s)) := by
  simp [distillOrientableRules]

theorem distillOrientableLookup_eq_some_iff {m : Nat} (G : FiniteEGraph m) {f x r : Term} :
    distillOrientableLookup G f x = some r ↔
      distillLookup G f x = some r ∧ (f ≠ .k ∨ termLt x (.app r .s)) := by
  unfold distillOrientableLookup
  rw [distillLookup_eq_some_iff]
  constructor
  · intro h
    exact (mem_distillOrientableRules_iff G).mp (mem_of_rulesLookup_eq_some h)
  · rintro ⟨hmem, hcond⟩
    refine rulesLookup_eq_some_of_mem (fun h₁ h₂ =>
      distillRules_functional G ((mem_distillOrientableRules_iff G).mp h₁).1
        ((mem_distillOrientableRules_iff G).mp h₂).1) ?_
    exact (mem_distillOrientableRules_iff G).mpr ⟨hmem, hcond⟩

theorem mem_distillPrunedRules_iff {m : Nat} (G : FiniteEGraph m) {ta tb tc : Term} :
    ((ta, tb), tc) ∈ distillPrunedRules G ↔
      ((ta, tb), tc) ∈ distillOrientableRules G ∧ isRootCovered G ta = false := by
  simp [distillPrunedRules]

theorem distillPrunedLookup_eq_some_iff {m : Nat} (G : FiniteEGraph m) {f x r : Term} :
    distillPrunedLookup G f x = some r ↔
      distillOrientableLookup G f x = some r ∧ isRootCovered G f = false := by
  unfold distillPrunedLookup
  constructor
  · intro h
    have hmem := (mem_distillPrunedRules_iff G).mp (mem_of_rulesLookup_eq_some h)
    refine ⟨?_, hmem.2⟩
    refine rulesLookup_eq_some_of_mem (fun h₁ h₂ =>
      distillRules_functional G ((mem_distillOrientableRules_iff G).mp h₁).1
        ((mem_distillOrientableRules_iff G).mp h₂).1) hmem.1
  · rintro ⟨hl, hcov⟩
    have hmem := mem_of_rulesLookup_eq_some hl
    refine rulesLookup_eq_some_of_mem (fun h₁ h₂ =>
      distillRules_functional G
        ((mem_distillOrientableRules_iff G).mp ((mem_distillPrunedRules_iff G).mp h₁).1).1
        ((mem_distillOrientableRules_iff G).mp ((mem_distillPrunedRules_iff G).mp h₂).1).1) ?_
    exact (mem_distillPrunedRules_iff G).mpr ⟨hmem, hcov⟩

/-- When every `K`-headed distilled rule is orientable, no `K`-headed ground
rules are dropped at all. -/
theorem distillOrientableRules_eq_distillRules {m : Nat} {G : FiniteEGraph m}
    (hori : ∀ a c, ((.k, a), c) ∈ distillRules G → termLt a (.app c .s)) :
    distillOrientableRules G = distillRules G := by
  unfold distillOrientableRules
  rw [List.filter_eq_self]
  intro ⟨⟨f, a⟩, c⟩ hmem
  by_cases hf : f = .k
  · subst hf; simp [hori a c hmem]
  · simp [hf]

/-- Completed rewrite step: `kSchematic ∪ InducedUnaryStep G ∪ distillOrientableLookup G`. -/
def KBCompletedStep {m : Nat} (G : FiniteEGraph m) (t u : Term) : Prop :=
  KRuleStep t u ∨ InducedUnaryStep G t u ∨ RewriteStep (distillOrientableLookup G) t u

/-- Reflexive-transitive closure of `KBCompletedStep G`. -/
abbrev KBCompletedSteps {m : Nat} (G : FiniteEGraph m) : Term → Term → Prop :=
  Relation.ReflTransGen (KBCompletedStep G)

/-- Pruned completed rewrite step: `kSchematic ∪ InducedUnaryStep G ∪ distillPrunedLookup G`. -/
def KBPrunedStep {m : Nat} (G : FiniteEGraph m) (t u : Term) : Prop :=
  KRuleStep t u ∨ InducedUnaryStep G t u ∨ RewriteStep (distillPrunedLookup G) t u

/-- Reflexive-transitive closure of `KBPrunedStep G`. -/
abbrev KBPrunedSteps {m : Nat} (G : FiniteEGraph m) : Term → Term → Prop :=
  Relation.ReflTransGen (KBPrunedStep G)

private theorem RewriteStep.of_distillOrientable {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillOrientableLookup G) t u) : RewriteStep (distillLookup G) t u := by
  induction h with
  | root hl => exact .root ((distillOrientableLookup_eq_some_iff G).mp hl).1
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

private theorem RewriteStep.of_distillPruned {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : RewriteStep (distillPrunedLookup G) t u) :
    RewriteStep (distillOrientableLookup G) t u := by
  induction h with
  | root hl => exact .root ((distillPrunedLookup_eq_some_iff G).mp hl).1
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem KBCompletedStep.sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBCompletedStep G t u) : denoteTerm t = denoteTerm u := by
  rcases h with hr | hu | hd
  · exact kSchematic.sound hr
  · exact hu.sound
  · exact (KBStep.of_distill (R := kSchematic) hd.of_distillOrientable).sound

theorem KBCompletedSteps.sound {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBCompletedSteps G t u) : denoteTerm t = denoteTerm u := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.sound

theorem KBCompletedStep.termLt {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBCompletedStep G t u) : termLt u t := by
  rcases h with hr | hu | hd
  · exact kSchematic.decreasing hr
  · exact hu.termLt
  · exact RewriteStep.distill_termLt hd.of_distillOrientable

theorem kbCompleted_terminates {m : Nat} (G : FiniteEGraph m) :
    WellFounded (fun u t => KBCompletedStep G t u) :=
  Subrelation.wf (fun h => h.termLt) termLt_wf

private theorem KBCompletedStep.appL {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBCompletedStep G f f') : KBCompletedStep G (.app f x) (.app f' x) := by
  rcases h with hr | hu | hd
  · exact Or.inl (.appL hr)
  · exact Or.inr (Or.inl (.appL hu))
  · exact Or.inr (Or.inr (.appL hd))

private theorem KBCompletedStep.appR {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBCompletedStep G x x') : KBCompletedStep G (.app f x) (.app f x') := by
  rcases h with hr | hu | hd
  · exact Or.inl (.appR hr)
  · exact Or.inr (Or.inl (.appR hu))
  · exact Or.inr (Or.inr (.appR hd))

private theorem KBCompletedSteps.appL {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBCompletedSteps G f f') : KBCompletedSteps G (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.appL

private theorem KBCompletedSteps.appR {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBCompletedSteps G x x') : KBCompletedSteps G (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.appR

private theorem KBCompletedSteps.of_kRule {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : Relation.ReflTransGen KRuleStep t u) : KBCompletedSteps G t u := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inl hs)

private theorem KBCompletedStep.of_pruned {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBPrunedStep G t u) : KBCompletedStep G t u := by
  rcases h with hr | hu | hd
  · exact Or.inl hr
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hd.of_distillPruned)

private theorem KBPrunedStep.appL {m : Nat} {G : FiniteEGraph m} {f f' x : Term}
    (h : KBPrunedStep G f f') : KBPrunedStep G (.app f x) (.app f' x) := by
  rcases h with hr | hu | hd
  · exact Or.inl (.appL hr)
  · exact Or.inr (Or.inl (.appL hu))
  · exact Or.inr (Or.inr (.appL hd))

private theorem KBPrunedStep.appR {m : Nat} {G : FiniteEGraph m} {f x x' : Term}
    (h : KBPrunedStep G x x') : KBPrunedStep G (.app f x) (.app f x') := by
  rcases h with hr | hu | hd
  · exact Or.inl (.appR hr)
  · exact Or.inr (Or.inl (.appR hu))
  · exact Or.inr (Or.inr (.appR hd))

/-- **Exact pruning equivalence:** omitting all ground rules covered at the root
by `kSchematic` or `inducedUnaryLookup G` leaves the one-step rewrite relation
completely unchanged. -/
theorem kbPrunedStep_iff_kbCompletedStep {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (t u : Term) :
    KBPrunedStep G t u ↔ KBCompletedStep G t u := by
  constructor
  · exact KBCompletedStep.of_pruned
  · intro h
    rcases h with hr | hu | hd
    · exact Or.inl hr
    · exact Or.inr (Or.inl hu)
    · induction hd with
      | @root f x r hl =>
        cases hcov : isRootCovered G f with
        | false =>
          exact Or.inr (Or.inr (.root ((distillPrunedLookup_eq_some_iff G).mpr ⟨hl, hcov⟩)))
        | true =>
          unfold isRootCovered at hcov
          rw [Bool.or_eq_true] at hcov
          rcases hcov with hk | hu
          · cases f with
            | s | k | j => simp at hk
            | app f₁ a =>
              cases f₁ with
              | s | j | app _ _ => simp at hk
              | k =>
                have heq := kbNoK_root_overlap_eq hsat
                  ((distillOrientableLookup_eq_some_iff G).mp hl).1
                exact Or.inl (heq ▸ .root a x)
          · cases hlu : inducedUnaryLookup G f with
            | none => rw [hlu] at hu; simp at hu
            | some a =>
              have heq := inducedUnary_root_overlap_eq hsat hlu
                ((distillOrientableLookup_eq_some_iff G).mp hl).1
              exact Or.inr (Or.inl (heq ▸ .root x hlu))
      | appL _ ih => exact ih.appL
      | appR _ ih => exact ih.appR

private theorem inducedUnary_locally_confluent {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) :
    ∀ t u₁ u₂, InducedUnaryStep G t u₁ → InducedUnaryStep G t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  intro t u₁ u₂ h₁
  induction h₁ generalizing u₂ with
  | @root c a y hl₁ =>
    intro h₂
    have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl₁)).1
    cases h₂ with
    | root _ hl₂ =>
      rw [hl₁] at hl₂
      exact ⟨a, .refl, Option.some.inj hl₂ ▸ .refl⟩
    | appL hf =>
      exact ((distillRules_inducedUnary_irreducible hsat hmem).2.2 _ hf).elim
    | appR hy =>
      rename_i y'
      exact ⟨a, .refl, .single (Or.inr (Or.inl (.root y' hl₁)))⟩
  | @appL f f' x hf₁ ih =>
    intro h₂
    cases h₂ with
    | root _ hl₂ =>
      have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl₂)).1
      exact ((distillRules_inducedUnary_irreducible hsat hmem).2.2 _ hf₁).elim
    | appL hf₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hf₂
      exact ⟨.app w x, KBCompletedSteps.appL hw₁, KBCompletedSteps.appL hw₂⟩
    | appR hx₂ =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (Or.inl (.appR hx₂))),
        .single (Or.inr (Or.inl (.appL hf₁)))⟩
  | @appR f x x' hx₁ ih =>
    intro h₂
    cases h₂ with
    | root _ hl₂ =>
      exact ⟨u₂, .single (Or.inr (Or.inl (.root x' hl₂))), .refl⟩
    | appL hf₂ =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (Or.inl (.appL hf₂))),
        .single (Or.inr (Or.inl (.appR hx₁)))⟩
    | appR hx₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hx₂
      exact ⟨.app f w, KBCompletedSteps.appR hw₁, KBCompletedSteps.appR hw₂⟩

private theorem distillOrientable_locally_confluent {m : Nat} (G : FiniteEGraph m) :
    ∀ t u₁ u₂, RewriteStep (distillOrientableLookup G) t u₁ →
      RewriteStep (distillOrientableLookup G) t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  intro t u₁ u₂ h₁
  induction h₁ generalizing u₂ with
  | @root f x r hl₁ =>
    intro h₂
    have hmem := (distillLookup_eq_some_iff G).mp
      ((distillOrientableLookup_eq_some_iff G).mp hl₁).1
    obtain ⟨hf_irr, hx_irr, _⟩ := distillRules_interreduced G hmem
    cases h₂ with
    | root hl₂ =>
      rw [hl₁] at hl₂
      exact ⟨r, .refl, Option.some.inj hl₂ ▸ .refl⟩
    | appL hf =>
      exact (no_distill_step_of_irreducible hf_irr _ hf.of_distillOrientable).elim
    | appR hx =>
      exact (no_distill_step_of_irreducible hx_irr _ hx.of_distillOrientable).elim
  | @appL f f' x hf₁ ih =>
    intro h₂
    cases h₂ with
    | root hl₂ =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hl₂).1
      exact (no_distill_step_of_irreducible (distillRules_interreduced G hmem).1 _
        hf₁.of_distillOrientable).elim
    | appL hf₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hf₂
      exact ⟨.app w x, KBCompletedSteps.appL hw₁, KBCompletedSteps.appL hw₂⟩
    | appR hx₂ =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appR hx₂))),
        .single (Or.inr (Or.inr (.appL hf₁)))⟩
  | @appR f x x' hx₁ ih =>
    intro h₂
    cases h₂ with
    | root hl₂ =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hl₂).1
      exact (no_distill_step_of_irreducible (distillRules_interreduced G hmem).2.1 _
        hx₁.of_distillOrientable).elim
    | appL hf₂ =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appL hf₂))),
        .single (Or.inr (Or.inr (.appR hx₁)))⟩
    | appR hx₂ =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hx₂
      exact ⟨.app f w, KBCompletedSteps.appR hw₁, KBCompletedSteps.appR hw₂⟩

private theorem kRule_vs_inducedUnary_joinable {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G) :
    ∀ t u₁ u₂, KRuleStep t u₁ → InducedUnaryStep G t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  intro t u₁ u₂ hr
  induction hr generalizing u₂ with
  | root a x =>
    intro hu
    cases hu with
    | root _ hl =>
      rw [inducedUnaryLookup_app_k_eq_none hkan a] at hl; cases hl
    | appL huf =>
      cases huf with
      | root _ hlk =>
        rename_i f'
        have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hlk)).1
        have hsound := (distillRules_sound G hmem).1
        have h1 : CombinatoryAlgebra.app (CombinatoryAlgebra.app (denoteTerm (.app .k f'))
            (denoteTerm .s)) (denoteTerm .k) =
            CombinatoryAlgebra.app (CombinatoryAlgebra.app (denoteTerm .k)
            (denoteTerm .s)) (denoteTerm .k) := by rw [hsound]
        have h2 : CombinatoryAlgebra.app (CombinatoryAlgebra.app (denoteTerm (.app .k f'))
            (denoteTerm .j)) (denoteTerm .k) =
            CombinatoryAlgebra.app (CombinatoryAlgebra.app (denoteTerm .k)
            (denoteTerm .j)) (denoteTerm .k) := by rw [hsound]
        change CombinatoryAlgebra.app (CombinatoryAlgebra.app
          (CombinatoryAlgebra.app (CombinatoryAlgebra.k : Behavior) (denoteTerm f'))
          (denoteTerm .s)) (denoteTerm .k) =
          CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.k : Behavior)
          (denoteTerm .s)) (denoteTerm .k) at h1
        change CombinatoryAlgebra.app (CombinatoryAlgebra.app
          (CombinatoryAlgebra.app (CombinatoryAlgebra.k : Behavior) (denoteTerm f'))
          (denoteTerm .j)) (denoteTerm .k) =
          CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.k : Behavior)
          (denoteTerm .j)) (denoteTerm .k) at h2
        rw [CombinatoryAlgebra.app_k, CombinatoryAlgebra.app_k] at h1 h2
        exact (denoteTerm_s_ne_j (h1.symm.trans h2)).elim
      | appL huk => cases huk
      | appR hua =>
        rename_i a'
        exact ⟨a', .single (Or.inr (Or.inl hua)), .single (Or.inl (.root a' x))⟩
    | appR hux =>
      rename_i x'
      exact ⟨a, .refl, .single (Or.inl (.root a x'))⟩
  | @appL f f' x hrf ih =>
    intro hu
    cases hu with
    | root _ hl =>
      have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).1
      exact ((distillRules_R_irreducible hsat hmem).2.2 f' hrf).elim
    | appL huf =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ huf
      exact ⟨.app w x, KBCompletedSteps.appL hw₁, KBCompletedSteps.appL hw₂⟩
    | appR hux =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (Or.inl (.appR hux))),
        .single (Or.inl (.appL hrf))⟩
  | @appR f x x' hrx ih =>
    intro hu
    cases hu with
    | root _ hl =>
      exact ⟨u₂, .single (Or.inr (Or.inl (.root x' hl))), .refl⟩
    | appL huf =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (Or.inl (.appL huf))),
        .single (Or.inl (.appR hrx))⟩
    | appR hux =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hux
      exact ⟨.app f w, KBCompletedSteps.appR hw₁, KBCompletedSteps.appR hw₂⟩

private theorem inducedUnary_vs_distillOrientable_joinable {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) :
    ∀ t u₁ u₂, InducedUnaryStep G t u₁ → RewriteStep (distillOrientableLookup G) t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  intro t u₁ u₂ hu
  induction hu generalizing u₂ with
  | @root c a y hl =>
    intro hd
    have hmem := ((mem_inducedUnaryRules_iff G).mp (mem_of_inducedUnaryLookup_eq_some hl)).1
    cases hd with
    | root hld =>
      have heq := inducedUnary_root_overlap_eq hsat hl
        ((distillOrientableLookup_eq_some_iff G).mp hld).1
      exact ⟨u₂, heq ▸ .refl, .refl⟩
    | appL hdf =>
      exact (no_distill_step_of_irreducible (distillRules_interreduced G hmem).2.2 _
        hdf.of_distillOrientable).elim
    | appR hdy =>
      rename_i y'
      exact ⟨a, .refl, .single (Or.inr (Or.inl (.root y' hl)))⟩
  | @appL f f' x huf ih =>
    intro hd
    cases hd with
    | root hld =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hld).1
      exact ((distillRules_inducedUnary_irreducible hsat hmem).1 f' huf).elim
    | appL hdf =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdf
      exact ⟨.app w x, KBCompletedSteps.appL hw₁, KBCompletedSteps.appL hw₂⟩
    | appR hdx =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appR hdx))),
        .single (Or.inr (Or.inl (.appL huf)))⟩
  | @appR f x x' hux ih =>
    intro hd
    cases hd with
    | root hld =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hld).1
      exact ((distillRules_inducedUnary_irreducible hsat hmem).2.1 x' hux).elim
    | appL hdf =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appL hdf))),
        .single (Or.inr (Or.inl (.appR hux)))⟩
    | appR hdx =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdx
      exact ⟨.app f w, KBCompletedSteps.appR hw₁, KBCompletedSteps.appR hw₂⟩

private theorem kRule_vs_distillOrientable_joinable {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G) :
    ∀ t u₁ u₂, KRuleStep t u₁ → RewriteStep (distillOrientableLookup G) t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  intro t u₁ u₂ hr
  induction hr generalizing u₂ with
  | root a x =>
    intro hd
    cases hd with
    | root hl =>
      have heq := kbNoK_root_overlap_eq hsat ((distillOrientableLookup_eq_some_iff G).mp hl).1
      exact ⟨u₂, heq ▸ .refl, .refl⟩
    | appL hdf =>
      cases hdf with
      | root hlk =>
        rename_i c
        obtain ⟨hdist, hcond⟩ := (distillOrientableLookup_eq_some_iff G).mp hlk
        have hlt : termLt a (.app c .s) := by
          rcases hcond with hne | hlt
          · exact (hne rfl).elim
          · exact hlt
        have hu : inducedUnaryLookup G c = some a :=
          (inducedUnaryLookup_eq_some_iff hkan).mpr
            ⟨(distillLookup_eq_some_iff G).mp hdist, hlt⟩
        exact ⟨a, .refl, .single (Or.inr (Or.inl (.root x hu)))⟩
      | appL hdk => cases hdk
      | appR hda =>
        rename_i a'
        exact ⟨a', .single (Or.inr (Or.inr hda)), .single (Or.inl (.root a' x))⟩
    | appR hdx =>
      rename_i x'
      exact ⟨a, .refl, .single (Or.inl (.root a x'))⟩
  | @appL f f' x hrf ih =>
    intro hd
    cases hd with
    | root hl =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hl).1
      exact ((distillRules_R_irreducible hsat hmem).1 f' hrf).elim
    | appL hdf =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdf
      exact ⟨.app w x, KBCompletedSteps.appL hw₁, KBCompletedSteps.appL hw₂⟩
    | appR hdx =>
      rename_i x'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appR hdx))),
        .single (Or.inl (.appL hrf))⟩
  | @appR f x x' hrx ih =>
    intro hd
    cases hd with
    | root hl =>
      have hmem := (distillLookup_eq_some_iff G).mp
        ((distillOrientableLookup_eq_some_iff G).mp hl).1
      exact ((distillRules_R_irreducible hsat hmem).2.1 x' hrx).elim
    | appL hdf =>
      rename_i f'
      exact ⟨.app f' x', .single (Or.inr (Or.inr (.appL hdf))),
        .single (Or.inl (.appR hrx))⟩
    | appR hdx =>
      obtain ⟨w, hw₁, hw₂⟩ := ih _ hdx
      exact ⟨.app f w, KBCompletedSteps.appR hw₁, KBCompletedSteps.appR hw₂⟩

/-- **Full Church–Rosser confluence** of `KBCompletedStep G`
(`kSchematic ∪ InducedUnaryStep G ∪ distillOrientableLookup G`) for every
`kSchematic`-saturated, `K`-cancellative finite E-graph `G`. -/
theorem kbCompleted_confluent {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G) :
    ∀ t u₁ u₂, KBCompletedSteps G t u₁ → KBCompletedSteps G t u₂ →
      ∃ w, KBCompletedSteps G u₁ w ∧ KBCompletedSteps G u₂ w := by
  refine newman_confluent (kbCompleted_terminates G) fun t u₁ u₂ h₁ h₂ => ?_
  rcases h₁ with hr₁ | hu₁ | hd₁
  · rcases h₂ with hr₂ | hu₂ | hd₂
    · obtain ⟨w, hw₁, hw₂⟩ := kRuleStep_locally_confluent t u₁ u₂ hr₁ hr₂
      exact ⟨w, KBCompletedSteps.of_kRule hw₁, KBCompletedSteps.of_kRule hw₂⟩
    · exact kRule_vs_inducedUnary_joinable hsat hkan t u₁ u₂ hr₁ hu₂
    · exact kRule_vs_distillOrientable_joinable hsat hkan t u₁ u₂ hr₁ hd₂
  · rcases h₂ with hr₂ | hu₂ | hd₂
    · obtain ⟨w, hw₂, hw₁⟩ := kRule_vs_inducedUnary_joinable hsat hkan t u₂ u₁ hr₂ hu₁
      exact ⟨w, hw₁, hw₂⟩
    · exact inducedUnary_locally_confluent hsat t u₁ u₂ hu₁ hu₂
    · exact inducedUnary_vs_distillOrientable_joinable hsat t u₁ u₂ hu₁ hd₂
  · rcases h₂ with hr₂ | hu₂ | hd₂
    · obtain ⟨w, hw₂, hw₁⟩ := kRule_vs_distillOrientable_joinable hsat hkan t u₂ u₁ hr₂ hd₁
      exact ⟨w, hw₁, hw₂⟩
    · obtain ⟨w, hw₂, hw₁⟩ := inducedUnary_vs_distillOrientable_joinable hsat t u₂ u₁ hu₂ hd₁
      exact ⟨w, hw₁, hw₂⟩
    · exact distillOrientable_locally_confluent G t u₁ u₂ hd₁ hd₂

/-- **Unique normal form** under `KBCompletedStep G`. -/
theorem kbCompleted_unique_nf {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G)
    {t u₁ u₂ : Term}
    (h₁ : KBCompletedSteps G t u₁) (h₂ : KBCompletedSteps G t u₂)
    (hnf₁ : ∀ v, ¬ KBCompletedStep G u₁ v) (hnf₂ : ∀ v, ¬ KBCompletedStep G u₂ v) :
    u₁ = u₂ :=
  unique_nf_of_confluent (kbCompleted_confluent hsat hkan) h₁ h₂ hnf₁ hnf₂

/-- **Full Church–Rosser confluence** of the pruned completed system
`KBPrunedStep G` (`kSchematic ∪ InducedUnaryStep G ∪ distillPrunedLookup G`). -/
theorem kbPruned_confluent {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G) :
    ∀ t u₁ u₂, KBPrunedSteps G t u₁ → KBPrunedSteps G t u₂ →
      ∃ w, KBPrunedSteps G u₁ w ∧ KBPrunedSteps G u₂ w := by
  have hrel : KBPrunedStep G = KBCompletedStep G := by
    funext t u
    exact propext (kbPrunedStep_iff_kbCompletedStep hsat t u)
  intro t u₁ u₂ h₁ h₂
  unfold KBPrunedSteps at h₁ h₂ ⊢
  rw [hrel] at h₁ h₂ ⊢
  exact kbCompleted_confluent hsat hkan t u₁ u₂ h₁ h₂

/-- **Unique normal form** under `KBPrunedStep G`. -/
theorem kbPruned_unique_nf {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G)
    {t u₁ u₂ : Term}
    (h₁ : KBPrunedSteps G t u₁) (h₂ : KBPrunedSteps G t u₂)
    (hnf₁ : ∀ v, ¬ KBPrunedStep G u₁ v) (hnf₂ : ∀ v, ¬ KBPrunedStep G u₂ v) :
    u₁ = u₂ :=
  unique_nf_of_confluent (kbPruned_confluent hsat hkan) h₁ h₂ hnf₁ hnf₂

/-! ### 8. Budgeted `termLt`-prefix extraction -/

/-- Whether class `c` lies within the `termLt`-prefix budget `B` (its canonical
representative exists and satisfies `termLe r B`). -/
def inPrefix {m : Nat} (G : FiniteEGraph m) (B : Term) (c : Fin m) : Bool :=
  match extractMin G c with
  | some r => decide (termLe r B)
  | none => false

/-- Whether an E-node `(e, c)` lies entirely within the `termLt`-prefix `B`. -/
def edgeInPrefix {m : Nat} (G : FiniteEGraph m) (B : Term) (e : ENode m) (c : Fin m) : Bool :=
  inPrefix G B c &&
    match e with
    | .s | .k | .j => true
    | .app a b => inPrefix G B a && inPrefix G B b

/-- The budgeted prefix subgraph of `G` retaining only classes whose canonical
representative is `termLe`-bounded by `B` and edges among those classes. -/
def prefixSubgraph {m : Nat} (G : FiniteEGraph m) (B : Term) : FiniteEGraph m where
  edges := G.edges.filter fun ec => edgeInPrefix G B ec.1 ec.2
  interp := G.interp
  sound := fun e c h => G.sound e c (List.mem_of_mem_filter h)
  congruenceClosed := fun e c₁ c₂ h₁ h₂ =>
    G.congruenceClosed e c₁ c₂ (List.mem_of_mem_filter h₁) (List.mem_of_mem_filter h₂)

theorem inPrefix_eq_true_iff {m : Nat} (G : FiniteEGraph m) (B : Term) (c : Fin m) :
    inPrefix G B c = true ↔ ∃ r, extractMin G c = some r ∧ termLe r B := by
  unfold inPrefix
  cases h : extractMin G c with
  | none => simp
  | some r => simp

theorem Represents.of_prefixSubgraph {m : Nat} {G : FiniteEGraph m} {B : Term}
    {t : Term} {c : Fin m} (h : Represents (prefixSubgraph G B) t c) :
    Represents G t c := by
  induction h with
  | s he => exact .s (List.mem_of_mem_filter he)
  | k he => exact .k (List.mem_of_mem_filter he)
  | j he => exact .j (List.mem_of_mem_filter he)
  | app _ _ he ihf ihx => exact .app ihf ihx (List.mem_of_mem_filter he)

theorem inPrefix_of_represents_prefixSubgraph {m : Nat} {G : FiniteEGraph m} {B : Term}
    {t : Term} {c : Fin m} (h : Represents (prefixSubgraph G B) t c) :
    inPrefix G B c = true := by
  cases h with
  | s he | k he | j he | app _ _ he =>
    have hpred : edgeInPrefix G B _ c = true := (List.mem_filter.mp he).2
    unfold edgeInPrefix at hpred
    exact (Bool.and_eq_true _ _ |>.mp hpred).1

/-- Every canonical representative `extractMin G c = some r` with `termLe r B`
remains represented in `prefixSubgraph G B`. -/
theorem extractMin_represents_prefixSubgraph {m : Nat} (G : FiniteEGraph m) (B : Term) :
    ∀ {r : Term} {c : Fin m}, extractMin G c = some r → termLe r B →
      Represents (prefixSubgraph G B) r c := by
  intro r
  refine termLt_wf.induction
    (C := fun r => ∀ {c : Fin m}, extractMin G c = some r → termLe r B →
      Represents (prefixSubgraph G B) r c) r ?_
  intro r ih c hr hle
  have hrep : Represents G r c := extractMin_represents G hr
  have hin_c : inPrefix G B c = true := (inPrefix_eq_true_iff G B c).mpr ⟨r, hr, hle⟩
  cases hrep with
  | s he =>
    refine .s (List.mem_filter.mpr ⟨he, ?_⟩)
    simp [edgeInPrefix, hin_c]
  | k he =>
    refine .k (List.mem_filter.mpr ⟨he, ?_⟩)
    simp [edgeInPrefix, hin_c]
  | j he =>
    refine .j (List.mem_filter.mpr ⟨he, ?_⟩)
    simp [edgeInPrefix, hin_c]
  | @app f x _ _ _ _ _ _ =>
    obtain ⟨a, b, he, ha, hb⟩ := extractMin_subterm_closed G hr
    have hlt_f : termLt f (.app f x) := termLt_app_left f x
    have hlt_x : termLt x (.app f x) := termLt_app_right f x
    have hle_f : termLe f B := termLe_trans (Or.inl hlt_f) hle
    have hle_x : termLe x B := termLe_trans (Or.inl hlt_x) hle
    have hrep_f := ih f hlt_f ha hle_f
    have hrep_x := ih x hlt_x hb hle_x
    have hin_a : inPrefix G B a = true := (inPrefix_eq_true_iff G B a).mpr ⟨f, ha, hle_f⟩
    have hin_b : inPrefix G B b = true := (inPrefix_eq_true_iff G B b).mpr ⟨x, hb, hle_x⟩
    refine .app hrep_f hrep_x (List.mem_filter.mpr ⟨he, ?_⟩)
    simp [edgeInPrefix, hin_c, hin_a, hin_b]

/-- **Exact representative agreement on the prefix:** `prefixSubgraph G B`
computes the exact same `extractMin` representative for every class with
`termLe r B`, and `none` for every class outside the prefix. -/
theorem extractMin_prefixSubgraph_eq {m : Nat} (G : FiniteEGraph m) (B : Term) (c : Fin m) :
    extractMin (prefixSubgraph G B) c =
      if inPrefix G B c then extractMin G c else none := by
  cases hin : inPrefix G B c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine extractMin_eq_none_of_unreachable (prefixSubgraph G B) fun t ht => ?_
    have := inPrefix_of_represents_prefixSubgraph ht
    rw [hin] at this; cases this
  | true =>
    simp only [↓reduceIte]
    obtain ⟨r, hr, hle⟩ := (inPrefix_eq_true_iff G B c).mp hin
    have hrep_p : Represents (prefixSubgraph G B) r c :=
      extractMin_represents_prefixSubgraph G B hr hle
    obtain ⟨r', hr', hrep_r', hrmin_p⟩ := extractMin_exact (prefixSubgraph G B) ⟨r, hrep_p⟩
    obtain ⟨r₂, hr₂, _, hrmin_g⟩ := extractMin_exact G ⟨r, extractMin_represents G hr⟩
    rw [hr, Option.some.injEq] at hr₂; subst hr₂
    have hle₁ : termLe r' r := hrmin_p r hrep_p
    have hle₂ : termLe r r' := hrmin_g r' hrep_r'.of_prefixSubgraph
    rw [hr', hr, termLe_antisymm hle₁ hle₂]

/-- `prefixSubgraph G B` unconditionally preserves `kSchematic`-saturation. -/
theorem prefixSubgraph_kSchematic_saturated {m : Nat} {G : FiniteEGraph m} (B : Term)
    (hsat : EGraphSaturated G kSchematic) :
    EGraphSaturated (prefixSubgraph G B) kSchematic := by
  intro t u c hrep hstep
  induction hstep generalizing c with
  | root a x =>
    cases hrep with
    | @app _ _ cf cx _ hf hx he =>
      cases hf with
      | @app _ _ ck ca _ hk ha hek =>
        have hrep_g : Represents G (.app (.app .k a) x) c :=
          .app (.app hk.of_prefixSubgraph ha.of_prefixSubgraph (List.mem_of_mem_filter hek))
            hx.of_prefixSubgraph (List.mem_of_mem_filter he)
        have hrep_ag : Represents G a c := hsat hrep_g (.root a x)
        have hca : ca = c := Represents.unique ha.of_prefixSubgraph hrep_ag
        exact hca ▸ ha
  | appL _ ih =>
    cases hrep with
    | app hf hx he => exact .app (ih hf) hx he
  | appR _ ih =>
    cases hrep with
    | app hf hx he => exact .app hf (ih hx) he

/-- `prefixSubgraph G B` unconditionally preserves `K`-cancellativity. -/
theorem prefixSubgraph_kCancellative {m : Nat} {G : FiniteEGraph m} (B : Term)
    (hkan : KCancellative G) : KCancellative (prefixSubgraph G B) := by
  intro a₁ a₂ c h₁ h₂
  cases h₁ with
  | @app _ _ ck₁ ca₁ _ hk₁ ha₁ he₁ =>
    cases h₂ with
    | @app _ _ ck₂ ca₂ _ hk₂ ha₂ he₂ =>
      obtain ⟨ca, hga₁, hga₂⟩ := hkan
        (.app hk₁.of_prefixSubgraph ha₁.of_prefixSubgraph (List.mem_of_mem_filter he₁))
        (.app hk₂.of_prefixSubgraph ha₂.of_prefixSubgraph (List.mem_of_mem_filter he₂))
      have e₁ : ca₁ = ca := Represents.unique ha₁.of_prefixSubgraph hga₁
      have e₂ : ca₂ = ca := Represents.unique ha₂.of_prefixSubgraph hga₂
      exact ⟨ca, e₁ ▸ ha₁, e₂ ▸ ha₂⟩

/-- **Prefix canonicalization agreement:** on every term represented in
`prefixSubgraph G B`, single-pass bottom-up canonicalization against the
budgeted prefix produces the exact same canonical representative as full `G`. -/
theorem canonBottomUp_prefixSubgraph_eq {m : Nat} (G : FiniteEGraph m) (B : Term)
    {t : Term} {c : Fin m} (hrep : Represents (prefixSubgraph G B) t c) :
    canonBottomUp (distillLookup (prefixSubgraph G B)) t =
      canonBottomUp (distillLookup G) t := by
  have hp := canonBottomUp_eq_extractMin (prefixSubgraph G B) hrep
  have hg := canonBottomUp_eq_extractMin G hrep.of_prefixSubgraph
  have hin := inPrefix_of_represents_prefixSubgraph hrep
  rw [extractMin_prefixSubgraph_eq G B c, hin] at hp
  simp only [↓reduceIte] at hp
  rw [← Option.some.injEq, ← hp, ← hg]

/-- **Full Church–Rosser confluence on budgeted prefixes:** truncating a
`kSchematic`-saturated, `K`-cancellative E-graph `G` to any `termLt`-prefix `B`
preserves full confluence of the pruned completed system. -/
theorem kbPruned_prefixSubgraph_confluent {m : Nat} {G : FiniteEGraph m} (B : Term)
    (hsat : EGraphSaturated G kSchematic) (hkan : KCancellative G) :
    ∀ t u₁ u₂, KBPrunedSteps (prefixSubgraph G B) t u₁ →
      KBPrunedSteps (prefixSubgraph G B) t u₂ →
      ∃ w, KBPrunedSteps (prefixSubgraph G B) u₁ w ∧
        KBPrunedSteps (prefixSubgraph G B) u₂ w :=
  kbPruned_confluent (prefixSubgraph_kSchematic_saturated B hsat)
    (prefixSubgraph_kCancellative B hkan)

end Hstar.EGraph
