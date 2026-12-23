module

public import Hstar.EGraph.Distill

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

end Hstar.EGraph
