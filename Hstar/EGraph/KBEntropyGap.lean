module

public import Hstar.DefinableClosure
public import Hstar.EGraph.HorizonSpeedup
import Hstar.EGraph.DivObstruction

/-!
# Strict base-rate gaps and enumeration bounds for finite E-graphs

The strict gap is proved for contextual constant reduction and for its
extension with the two left-extremum join rules (`bstar_lt_bJoinExtremeKB`).
In each case the finite sound congruence-closed E-graph supplies distilled
ground rules. The following results describe the constant-only schematic
baseline:

1. **Global `termLt`-minimality of `S K` (`sk_termLt_minimal`, `kbIrreducible_sk`):**
   `.app .s .k` has no strictly `termLt`-smaller semantically equivalent term in
   `H*`, so it is `KBStep R G`-irreducible for every sound `R` and `G`.
2. **Unrepresented identity wrapper `e = S K t₀` (`exists_unrepresented_id_gadget`):**
   Choosing any `KBStep kSchematic G`-normal form `t₀` whose behavior lies
   outside `Set.range G.interp` yields a `KBStep kSchematic G`-irreducible
   term `e` denoting `I` (`Algebra.denote .identity`) that is unrepresented in
   `G` and satisfies `isKApp e = false`.
3. **Fiber-preserving `KB`-irreducible leaf wrapping (`applyIWrappers`):**
   Attaching arbitrary counts of `e`-wrappers independently to every leaf of a
   minimal-leaf-count `KBStep kSchematic G`-normal form of each represented
   behavior preserves denotation, preserves `KBIrreducible kSchematic G`, and is
   globally injective.
4. **Strict base-rate / entropy gap (`betaCritHstar_lt_betaKB`, `bstar_lt_bKB`):**
   Summing over all wrapped terms proves
   `betaCritHstar ≤ betaKB G + Real.log (1 - Real.exp (-betaKB G * e.leafCount)) < betaKB G ≤ Real.log 11`,
   i.e., `Real.exp betaCritHstar < Real.exp (betaKB G)` strictly for every
   finite sound E-graph `G`.
5. **Undecided `DIV(x)` normal forms beat `b_*` and carry positive density:**
   - `undecided_div_beats_bstar`: For every `β ∈ (betaCritHstar, betaKB G)`,
     undecided `DIV x` normal forms exceed `C * exp (β * L)` infinitely often.
   - `undecided_div_pcfg_pos_density`: Under every normalizable `GrammarWeights`,
     undecided `DIV x` normal forms have strictly positive mass fraction among
     all `KBStep kSchematic G`-normal forms.
   - `undecided_div_upper_density_pos`: On unweighted size balls `≤ L`,
     undecided `DIV x` normal forms achieve density at least
     `(1 / 2) * 12⁻¹ ^ d.leafCount > 0` for infinitely many `L`.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)
open Hstar.Diffusion
open Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Global `termLt`-minimality of `S K` and unrepresented identity gadget -/

private theorem denoteTerm_sk_ne_k : denoteTerm (.app .s .k) ≠ denoteTerm .k := by
  intro h
  have h1 := congrArg (fun f => Behavior.app (Behavior.app f Top.top) ⊥) h
  have hl : Behavior.app (Behavior.app (denoteTerm (.app .s .k)) Top.top) ⊥ = ⊥ := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) Top.top) ⊥ = ⊥
    rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
  have hr : Behavior.app (Behavior.app (denoteTerm .k) Top.top) ⊥ = Top.top :=
    CombinatoryAlgebra.app_k Top.top ⊥
  rw [hl, hr] at h1
  exact Behavior.bot_ne_top h1

private theorem denoteTerm_sk_ne_j : denoteTerm (.app .s .k) ≠ denoteTerm .j := by
  intro h
  have h1 := congrArg (fun f => Behavior.app (Behavior.app f Top.top) ⊥) h
  have hl : Behavior.app (Behavior.app (denoteTerm (.app .s .k)) Top.top) ⊥ = ⊥ := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) Top.top) ⊥ = ⊥
    rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
  have hr : Behavior.app (Behavior.app (denoteTerm .j) Top.top) ⊥ = Top.top := by
    change (Top.top : Behavior) ⊔ ⊥ = Top.top
    exact sup_bot_eq Top.top
  rw [hl, hr] at h1
  exact Behavior.bot_ne_top h1

private theorem denoteTerm_sk_ne_s : denoteTerm (.app .s .k) ≠ denoteTerm .s := by
  intro h
  have h1 := congrArg (fun f => Behavior.app (Behavior.app (Behavior.app f ⊥) Top.top) ⊥) h
  have hl : Behavior.app (Behavior.app (Behavior.app (denoteTerm (.app .s .k)) ⊥) Top.top) ⊥ = Top.top := by
    have hsk : Behavior.app (Behavior.app (denoteTerm (.app .s .k)) ⊥) Top.top = Top.top := by
      change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) ⊥) Top.top = Top.top
      rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
    rw [hsk, Behavior.top_apply]
  have hr : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ⊥) Top.top) ⊥ = ⊥ := by
    have hs : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ⊥) Top.top) ⊥ =
        Behavior.app (Behavior.app ⊥ ⊥) (Behavior.app Top.top ⊥) :=
      CombinatoryAlgebra.app_s ⊥ Top.top ⊥
    rw [hs, Behavior.bot_apply, Behavior.bot_apply]
  rw [hl, hr] at h1
  exact Behavior.bot_ne_top h1.symm

private theorem denoteTerm_sk_ne_ss : denoteTerm (.app .s .k) ≠ denoteTerm (.app .s .s) := by
  intro h
  let kt : Behavior := Behavior.app (denoteTerm .k) Top.top
  let idB : Behavior := Algebra.denote .identity
  let ki : Behavior := Behavior.app (denoteTerm .k) idB
  have h1 := congrArg
    (fun f => Behavior.app (Behavior.app (Behavior.app (Behavior.app f kt) ki) ⊥) ⊥) h
  have hki : Behavior.app ki ⊥ = idB := CombinatoryAlgebra.app_k idB ⊥
  have hkt : Behavior.app kt ki = Top.top := CombinatoryAlgebra.app_k Top.top ki
  have hid : ∀ x : Behavior, Behavior.app idB x = x := Algebra.identity_apply
  have hl : Behavior.app (Behavior.app (Behavior.app (Behavior.app
      (denoteTerm (.app .s .k)) kt) ki) ⊥) ⊥ = ⊥ := by
    have hsk : Behavior.app (Behavior.app (denoteTerm (.app .s .k)) kt) ki = ki := by
      change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) kt) ki = ki
      rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
    rw [hsk, hki, hid ⊥]
  have hr : Behavior.app (Behavior.app (Behavior.app (Behavior.app
      (denoteTerm (.app .s .s)) kt) ki) ⊥) ⊥ = Top.top := by
    have hss : Behavior.app (Behavior.app (denoteTerm (.app .s .s)) kt) ki =
        Behavior.app (Behavior.app (denoteTerm .s) ki) (Behavior.app kt ki) :=
      CombinatoryAlgebra.app_s (denoteTerm .s) kt ki
    rw [hss, hkt]
    have hs2 : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) ki) Top.top) ⊥ =
        Behavior.app (Behavior.app ki ⊥) (Behavior.app Top.top ⊥) :=
      CombinatoryAlgebra.app_s ki Top.top ⊥
    rw [hs2, hki, Behavior.top_apply, hid Top.top, Behavior.top_apply]
  rw [hl, hr] at h1
  exact Behavior.bot_ne_top h1

/-- `.app .s .k` is globally `termLt`-minimal in its `H*` equivalence class. -/
theorem sk_termLt_minimal {u : Term} (hlt : termLt u (.app .s .k)) :
    denoteTerm u ≠ denoteTerm (.app .s .k) := by
  have hw : termWeight u ≤ 2 := termWeight_le_of_termLt hlt
  cases u with
  | s => exact denoteTerm_sk_ne_s.symm
  | k => exact denoteTerm_sk_ne_k.symm
  | j => exact denoteTerm_sk_ne_j.symm
  | app a b =>
    have ha := termWeight_pos a
    have hb := termWeight_pos b
    simp only [termWeight] at hw
    have hwa : termWeight a = 1 := by omega
    have hwb : termWeight b = 1 := by omega
    have ha_leaf : a = .s ∨ a = .k ∨ a = .j := by
      cases a with
      | s => exact Or.inl rfl
      | k => exact Or.inr (Or.inl rfl)
      | j => exact Or.inr (Or.inr rfl)
      | app f x => have := termWeight_pos f; have := termWeight_pos x; simp [termWeight] at hwa; omega
    have hb_leaf : b = .s ∨ b = .k ∨ b = .j := by
      cases b with
      | s => exact Or.inl rfl
      | k => exact Or.inr (Or.inl rfl)
      | j => exact Or.inr (Or.inr rfl)
      | app f x => have := termWeight_pos f; have := termWeight_pos x; simp [termWeight] at hwb; omega
    rcases ha_leaf with rfl | rfl | rfl <;> rcases hb_leaf with rfl | rfl | rfl
    · exact denoteTerm_sk_ne_ss.symm
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)
    · exact (by cases hlt)

/-- `.app .s .k` is `KBStep R G`-irreducible for every sound `R` and `G`. -/
theorem kbIrreducible_sk (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) :
    KBIrreducible R G (.app .s .k) := by
  intro u hu
  exact sk_termLt_minimal hu.termLt hu.sound.symm

private theorem exists_large_unrepresented_kbIrred (R : SchematicSystem)
    {m : ℕ} (G : FiniteEGraph m) (L : ℕ) :
    ∃ t : Term, KBIrreducible R G t ∧ L < t.leafCount ∧ denoteTerm t ∉ Set.range G.interp := by
  classical
  let seen := (rawBall L).image denoteTerm ∪ Finset.univ.image G.interp
  let n := seen.card
  let d := bitEncodingStride * n + Term.top.leafCount
  have hcount : seen.card < (cumClassFinset d).card :=
    (Nat.lt_two_pow_self (n := n)).trans_le (two_pow_le_cumClassCount n)
  have hmiss : ∃ c ∈ cumClassFinset d, c.1 ∉ seen := by
    by_contra! h
    have hle := Finset.card_le_card_of_injOn Subtype.val h Subtype.val_injective.injOn
    exact hcount.not_ge hle
  obtain ⟨c, _, hc⟩ := hmiss
  obtain ⟨t, ht⟩ := c.2
  obtain ⟨u, _, hirr, hden, _⟩ := exists_kbIrred_of_term R G t
  have hnot : denoteTerm u ∉ seen := fun hu => hc ((hden.trans ht) ▸ hu)
  refine ⟨u, hirr, ?_, ?_⟩
  · by_contra! h
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, (mem_rawBall_iff L u).mpr h, rfl⟩))
  · rintro ⟨a, ha⟩
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩))

/-- Every finite sound E-graph has an irreducible term whose denotation
is outside the range of its class interpretations. -/
theorem exists_unrepresented_kbIrred {m : Nat} (G : FiniteEGraph m) :
    ∃ t₀ : Term,
      KBIrreducible kSchematic G t₀ ∧
      denoteTerm t₀ ∉ Set.range G.interp ∧
      ∀ c : Fin m, ¬ Represents G t₀ c := by
  obtain ⟨t, hirr, _, hnot⟩ := exists_large_unrepresented_kbIrred kSchematic G 0
  exact ⟨t, hirr, hnot, not_represents_of_not_mem_range hnot⟩

/-- Every finite sound E-graph `G` admits an unrepresented `KBStep kSchematic G`-irreducible
term `e = S K t₀` denoting `I` (`Algebra.denote .identity`). -/
theorem exists_unrepresented_id_gadget {m : Nat} (G : FiniteEGraph m) :
    ∃ e : Term,
      denoteTerm e = Algebra.denote .identity ∧
      KBIrreducible kSchematic G e ∧
      (∀ c : Fin m, ¬ Represents G e c) ∧
      e ≠ .k ∧
      isKApp e = false := by
  obtain ⟨t₀, ht₀_irr, _, ht₀_unrep⟩ := exists_unrepresented_kbIrred G
  let e : Term := .app (.app .s .k) t₀
  have he_den : denoteTerm e = Algebra.denote .identity := by
    apply Observation.Behavior.ext
    intro x
    have h1 : Behavior.app (denoteTerm e) x = x := by
      change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) (denoteTerm t₀)) x = x
      rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
    have h2 : Behavior.app (Algebra.denote .identity) x = x := Algebra.identity_apply x
    exact h1.trans h2.symm
  have he_irr : KBIrreducible kSchematic G e := by
    intro u hu
    rcases hu with hr | hd
    · change KRuleStep (.app (.app .s .k) t₀) u at hr
      cases hr with
      | appL hrf => exact kbIrreducible_sk kSchematic G _ (Or.inl hrf)
      | appR hrx => exact ht₀_irr _ (Or.inl hrx)
    · change RewriteStep (distillLookup G) (.app (.app .s .k) t₀) u at hd
      cases hd with
      | root hl =>
        rw [distillLookup_eq_none_of_not_represented_right ht₀_unrep] at hl
        cases hl
      | appL hdf => exact kbIrreducible_sk kSchematic G _ (Or.inr hdf)
      | appR hdx => exact ht₀_irr _ (Or.inr hdx)
  have he_unrep : ∀ c : Fin m, ¬ Represents G e c := by
    intro c hc
    change Represents G (.app (.app .s .k) t₀) c at hc
    cases hc with
    | app _ hx _ => exact ht₀_unrep _ hx
  exact ⟨e, he_den, he_irr, he_unrep, (fun h => by dsimp only [e] at h; cases h), rfl⟩

/-! ### 2. Fiber-preserving `KB`-irreducible leaf wrapping -/

/-- Apply an identity gadget `e` `n` times to `x`. -/
def iterApp (e : Term) : ℕ → Term → Term
  | 0, x => x
  | n + 1, x => .app e (iterApp e n x)

theorem iterApp_denote {e : Term} (he : denoteTerm e = Algebra.denote .identity)
    (n : ℕ) (x : Term) :
    denoteTerm (iterApp e n x) = denoteTerm x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Behavior.app (denoteTerm e) (denoteTerm (iterApp e n x)) = denoteTerm x
    rw [he]
    have hid : Behavior.app (Algebra.denote .identity) (denoteTerm (iterApp e n x)) =
        denoteTerm (iterApp e n x) := Algebra.identity_apply _
    rw [hid, ih]

theorem iterApp_leafCount (e : Term) (n : ℕ) (x : Term) :
    (iterApp e n x).leafCount = x.leafCount + e.leafCount * n := by
  induction n with
  | zero => simp [iterApp]
  | succ n ih =>
    simp only [iterApp, Term.leafCount_app, ih]
    ring

theorem iterApp_injective_of_isLeaf (e : Term) {x : Term} (hx : x.IsLeaf) :
    Function.Injective (fun n => iterApp e n x) := by
  intro n m h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => cases x <;> simp [Term.IsLeaf, iterApp] at hx h
  | succ n ih =>
    cases m with
    | zero => cases x <;> simp [Term.IsLeaf, iterApp] at hx h
    | succ m =>
      simp only [iterApp, Term.app.injEq] at h
      exact congrArg Nat.succ (ih h.2)

/-- Independent wrapper counts attached to each leaf of a fixed term skeleton. -/
def LeafCounts : Term → Type
  | .s | .k | .j => ℕ
  | .app f x => LeafCounts f × LeafCounts x

/-- Total number of `e`-wrappers attached across all leaves of `t`. -/
def totalWraps : (t : Term) → LeafCounts t → ℕ
  | .s, n => n
  | .k, n => n
  | .j, n => n
  | .app f x, (wf, wx) => totalWraps f wf + totalWraps x wx

/-- Wrap every leaf of `t` with the specified number of `e`-applications. -/
def applyIWrappers (e : Term) : (t : Term) → LeafCounts t → Term
  | .s, n => iterApp e n .s
  | .k, n => iterApp e n .k
  | .j, n => iterApp e n .j
  | .app f x, (wf, wx) => .app (applyIWrappers e f wf) (applyIWrappers e x wx)

theorem applyIWrappers_denote {e : Term} (he : denoteTerm e = Algebra.denote .identity)
    (t : Term) (w : LeafCounts t) :
    denoteTerm (applyIWrappers e t w) = denoteTerm t := by
  induction t with
  | s => exact iterApp_denote he w .s
  | k => exact iterApp_denote he w .k
  | j => exact iterApp_denote he w .j
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    change Behavior.app (denoteTerm (applyIWrappers e f wf)) (denoteTerm (applyIWrappers e x wx)) =
      Behavior.app (denoteTerm f) (denoteTerm x)
    rw [ihf wf, ihx wx]

theorem applyIWrappers_leafCount (e : Term) (t : Term) (w : LeafCounts t) :
    (applyIWrappers e t w).leafCount = t.leafCount + e.leafCount * totalWraps t w := by
  induction t with
  | s => exact iterApp_leafCount e w .s
  | k => exact iterApp_leafCount e w .k
  | j => exact iterApp_leafCount e w .j
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    simp only [applyIWrappers, totalWraps, Term.leafCount_app, ihf wf, ihx wx]
    ring

theorem applyIWrappers_injective (e : Term) (t : Term) :
    Function.Injective (applyIWrappers e t) := by
  induction t with
  | s => exact iterApp_injective_of_isLeaf e (x := .s) trivial
  | k => exact iterApp_injective_of_isLeaf e (x := .k) trivial
  | j => exact iterApp_injective_of_isLeaf e (x := .j) trivial
  | app f x ihf ihx =>
    rintro ⟨wf₁, wx₁⟩ ⟨wf₂, wx₂⟩ h
    simp only [applyIWrappers, Term.app.injEq] at h
    exact Prod.ext (ihf h.1) (ihx h.2)

private theorem applyIWrappers_eq_self_of_zero (e : Term) (t : Term) (w : LeafCounts t)
    (hz : totalWraps t w = 0) : applyIWrappers e t w = t := by
  induction t with
  | s | k | j =>
    dsimp only [totalWraps] at hz
    change iterApp e w _ = _
    rw [hz]; rfl
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    simp only [totalWraps, Nat.add_eq_zero_iff] at hz
    simp only [applyIWrappers, ihf wf hz.1, ihx wx hz.2]

private theorem applyIWrappers_not_represents {m : Nat} {G : FiniteEGraph m} {e : Term}
    (he_unrep : ∀ c : Fin m, ¬ Represents G e c) (t : Term) (w : LeafCounts t)
    (hpos : 0 < totalWraps t w) :
    ∀ c : Fin m, ¬ Represents G (applyIWrappers e t w) c := by
  induction t with
  | s | k | j =>
    dsimp only [totalWraps] at hpos
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    intro c hc
    change Represents G (iterApp e w _) c at hc
    rw [hn] at hc
    cases hc with
    | app hf _ _ => exact he_unrep _ hf
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    simp only [totalWraps] at hpos
    intro c hc
    cases hc with
    | app hf hx _ =>
      by_cases hwf : 0 < totalWraps f wf
      · exact ihf wf hwf _ hf
      · exact ihx wx (by omega) _ hx

private theorem applyIWrappers_isKApp {e : Term} (he_nek : e ≠ .k) (t : Term) (w : LeafCounts t) :
    isKApp (applyIWrappers e t w) = true → isKApp t = true := by
  induction t with
  | s | k | j =>
    cases w with
    | zero => simp [applyIWrappers, iterApp, isKApp]
    | succ n =>
      intro h
      simp only [applyIWrappers, iterApp] at h
      cases e with
      | k => exact (he_nek rfl).elim
      | s | j | app _ _ => simp [isKApp] at h
  | app f x _ _ =>
    rcases w with ⟨wf, wx⟩
    intro h
    simp only [applyIWrappers] at h
    cases hf : applyIWrappers e f wf with
    | s | j | app _ _ => rw [hf] at h; simp [isKApp] at h
    | k =>
      cases f with
      | k => rfl
      | s | j =>
        cases wf with
        | zero => simp [applyIWrappers, iterApp] at hf
        | succ _ => simp [applyIWrappers, iterApp] at hf
      | app _ _ =>
        rcases wf with ⟨_, _⟩
        simp [applyIWrappers] at hf

private theorem kbIrreducible_iterApp {m : Nat} {G : FiniteEGraph m} {e : Term}
    (he_irr : KBIrreducible kSchematic G e) (he_unrep : ∀ c : Fin m, ¬ Represents G e c)
    (he_nonk : isKApp e = false) {x : Term} (hx_irr : KBIrreducible kSchematic G x) (n : ℕ) :
    KBIrreducible kSchematic G (iterApp e n x) := by
  induction n with
  | zero => exact hx_irr
  | succ n ih =>
    intro u hu
    rcases hu with hr | hd
    · cases hr with
      | root _ _ => simp [isKApp] at he_nonk
      | appL hrf => exact he_irr _ (Or.inl hrf)
      | appR hrx => exact ih _ (Or.inl hrx)
    · cases hd with
      | root hl =>
        rw [distillLookup_eq_none_of_not_represented_left he_unrep] at hl
        cases hl
      | appL hdf => exact he_irr _ (Or.inr hdf)
      | appR hdx => exact ih _ (Or.inr hdx)

private theorem kbIrreducible_leaf {m : Nat} {G : FiniteEGraph m} {x : Term} (hx : x.IsLeaf) :
    KBIrreducible kSchematic G x := by
  intro u hu
  cases x <;> simp [Term.IsLeaf] at hx
  all_goals rcases hu with hr | hd
  all_goals first | cases hr | cases hd

/-- Wrapping every leaf of a `KBStep kSchematic G`-irreducible term with an
unrepresented identity gadget `e` preserves `KBIrreducible kSchematic G`. -/
theorem applyIWrappers_kbIrreducible {m : Nat} {G : FiniteEGraph m} {e : Term}
    (he_irr : KBIrreducible kSchematic G e) (he_unrep : ∀ c : Fin m, ¬ Represents G e c)
    (he_nek : e ≠ .k) (he_nonk : isKApp e = false)
    {t : Term} (ht : KBIrreducible kSchematic G t) (w : LeafCounts t) :
    KBIrreducible kSchematic G (applyIWrappers e t w) := by
  induction t with
  | s => exact kbIrreducible_iterApp he_irr he_unrep he_nonk (kbIrreducible_leaf (x := .s) trivial) w
  | k => exact kbIrreducible_iterApp he_irr he_unrep he_nonk (kbIrreducible_leaf (x := .k) trivial) w
  | j => exact kbIrreducible_iterApp he_irr he_unrep he_nonk (kbIrreducible_leaf (x := .j) trivial) w
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    have hf_irr : KBIrreducible kSchematic G f := fun u hu => ht _ hu.appL
    have hx_irr : KBIrreducible kSchematic G x := fun u hu => ht _ hu.appR
    by_cases hz : totalWraps (.app f x) (wf, wx) = 0
    · rw [applyIWrappers_eq_self_of_zero e (.app f x) (wf, wx) hz]
      exact ht
    · have hpos : 0 < totalWraps f wf ∨ 0 < totalWraps x wx := by
        simp only [totalWraps] at hz; omega
      have hf'_irr := ihf hf_irr wf
      have hx'_irr := ihx hx_irr wx
      have hf_nonk : isKApp f = false := by
        cases hf : f with
        | s | k | j => rfl
        | app u v =>
          cases u with
          | k =>
            exfalso
            apply ht v
            rw [hf]
            exact Or.inl (.root v x)
          | s | j | app _ _ => rfl
      have hf'_nonk : isKApp (applyIWrappers e f wf) = false := by
        cases h : isKApp (applyIWrappers e f wf) with
        | false => rfl
        | true =>
          have := applyIWrappers_isKApp he_nek f wf h
          rw [hf_nonk] at this; cases this
      intro u hu
      rcases hu with hr | hd
      · change KRuleStep (.app (applyIWrappers e f wf) (applyIWrappers e x wx)) u at hr
        generalize hfa : applyIWrappers e f wf = fa at hr hf'_nonk hf'_irr
        cases hr with
        | root _ _ => simp [isKApp] at hf'_nonk
        | appL hrf => exact hf'_irr _ (Or.inl hrf)
        | appR hrx => exact hx'_irr _ (Or.inl hrx)
      · cases hd with
        | root hl =>
          rcases hpos with hwf | hwx
          · rw [distillLookup_eq_none_of_not_represented_left
              (applyIWrappers_not_represents he_unrep f wf hwf)] at hl
            cases hl
          · rw [distillLookup_eq_none_of_not_represented_right
              (applyIWrappers_not_represents he_unrep x wx hwx)] at hl
            cases hl
        | appL hdf => exact hf'_irr _ (Or.inr hdf)
        | appR hdx => exact hx'_irr _ (Or.inr hdx)

/-! ### 3. Strict base-rate / entropy gap: `betaCritHstar < betaKB G ≤ log 11` -/

/-- Type of `KBStep kSchematic G`-irreducible terms. -/
abbrev KBIrredTerm {m : Nat} (G : FiniteEGraph m) : Type :=
  {t : Term // KBIrreducible kSchematic G t}

/-- Single summand `exp (-β * t.leafCount)` of the KB-normal-form zeta function. -/
noncomputable def kbZetaTerm {m : Nat} (G : FiniteEGraph m) (β : ℝ) (t : KBIrredTerm G) : ℝ :=
  Real.exp (-β * (t.1.leafCount : ℝ))

/-- Abscissa of convergence `β_KB(G)` of the `KBStep kSchematic G`-normal-form
zeta function (its exponential growth rate is `b_KB(G) = exp (betaKB G)`). -/
noncomputable def betaKB {m : Nat} (G : FiniteEGraph m) : ℝ :=
  sInf {β : ℝ | Summable (kbZetaTerm G β)}

private theorem isKFree_of_kbIrreducible {m : Nat} {G : FiniteEGraph m} {t : Term}
    (ht : KBIrreducible kSchematic G t) : isKFree t = true := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    have hf := ihf fun u hu => ht _ hu.appL
    have hx := ihx fun u hu => ht _ hu.appR
    have hnonk : isKApp f = false := by
      cases hf' : f with
      | s | k | j => rfl
      | app u v =>
        cases u with
        | k => exfalso; apply ht v; rw [hf']; exact Or.inl (.root v x)
        | s | j | app _ _ => rfl
    simp [isKFree, hnonk, hf, hx]

/-- Every `KBStep kSchematic G`-irreducible term of leaf count `≤ L` is `K`-free,
bounding `(kbBall kSchematic G L).card ≤ 11^L`. -/
theorem kbBall_card_le_eleven_pow {m : Nat} (G : FiniteEGraph m) (L : ℕ) :
    ((kbBall kSchematic G L).card : ℝ) ≤ (11 : ℝ) ^ L := by
  have hsub : kbBall kSchematic G L ⊆ (Finset.range L).biUnion kFreeShell := by
    intro t ht
    rcases mem_kbBall_iff.mp ht with ⟨hleaf, hirr⟩
    have hpos := t.leafCount_pos
    refine Finset.mem_biUnion.mpr ⟨t.leafCount - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨(mem_rawShell_iff _ _).mpr (by omega), isKFree_of_kbIrreducible hirr⟩
  have hcard : ((kbBall kSchematic G L).card : ℝ) ≤
      ∑ k ∈ Finset.range L, ((kFreeShell k).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hsum : ∑ k ∈ Finset.range L, ((kFreeShell k).card : ℝ) ≤
      ∑ k ∈ Finset.range L, (11 / 2 : ℝ) * (11 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => kFreeShell_card_le k
  have hgeom : ∑ k ∈ Finset.range L, (11 / 2 : ℝ) * (11 : ℝ) ^ k ≤ (11 : ℝ) ^ L := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (11 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (11 : ℝ) ^ L := by positivity
    linarith
  exact hcard.trans (hsum.trans hgeom)

theorem summable_kbZetaTerm_of_gt_log_eleven {m : Nat} (G : FiniteEGraph m)
    {β : ℝ} (hβ : Real.log 11 < β) : Summable (kbZetaTerm G β) := by
  classical
  let r : ℝ := 11 * Real.exp (-β)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    have h1 : Real.exp (-β) < Real.exp (-Real.log 11) := Real.exp_lt_exp.mpr (neg_lt_neg hβ)
    rw [Real.exp_neg (Real.log 11), Real.exp_log (by norm_num : (0 : ℝ) < 11)] at h1
    dsimp only [r]
    linarith
  have hgeom_sum : Summable (fun n : ℕ => (11 / 2 : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hfiber : ∀ n : ℕ,
      ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
        ENNReal.ofReal (kbZetaTerm G β t.1) ≤
      ENNReal.ofReal ((11 / 2 : ℝ) * r ^ n) := by
    intro n
    have hfin : ((fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n}).Finite := by
      refine ((kFreeShell n).finite_toSet.preimage
        (Subtype.val_injective.injOn)).subset fun t ht => ?_
      have hleaf : t.1.leafCount = n + 1 := by
        have hpos := t.1.leafCount_pos
        change t.1.leafCount - 1 = n at ht; omega
      exact Finset.mem_filter.mpr ⟨(mem_rawShell_iff n t.1).mpr hleaf, isKFree_of_kbIrreducible t.2⟩
    let S : Finset (KBIrredTerm G) := hfin.toFinset
    have hcard_le : S.card ≤ (kFreeShell n).card := by
      have hsub : S.image Subtype.val ⊆ kFreeShell n := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
        have hleaf : t.1.leafCount = n + 1 := by
          have hpos := t.1.leafCount_pos
          have hmem := hfin.mem_toFinset.mp ht
          change t.1.leafCount - 1 = n at hmem; omega
        exact Finset.mem_filter.mpr ⟨(mem_rawShell_iff n _).mpr hleaf, isKFree_of_kbIrreducible t.2⟩
      rw [← Finset.card_image_of_injective S Subtype.val_injective]
      exact Finset.card_le_card hsub
    have htsum_eq :
        ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
          ENNReal.ofReal (kbZetaTerm G β t.1) =
        ∑ t ∈ S, ENNReal.ofReal (kbZetaTerm G β t) := by
      rw [tsum_subtype ((fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n})
        (fun t => ENNReal.ofReal (kbZetaTerm G β t))]
      rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Set.indicator_of_mem (hfin.mem_toFinset.mp ht)]
      · intro t ht
        have hnt : t ∉ (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n} :=
          fun h => ht (hfin.mem_toFinset.mpr h)
        rw [Set.indicator_of_notMem hnt]
    rw [htsum_eq]
    have hconst : ∀ t ∈ S,
        ENNReal.ofReal (kbZetaTerm G β t) = ENNReal.ofReal (Real.exp (-β * ((n + 1 : ℕ) : ℝ))) := by
      intro t ht
      have hleaf : t.1.leafCount = n + 1 := by
        have hpos := t.1.leafCount_pos
        have hmem := hfin.mem_toFinset.mp ht
        change t.1.leafCount - 1 = n at hmem; omega
      simp only [kbZetaTerm, hleaf]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (S.card : ℝ) ≤ (11 / 2 : ℝ) * (11 : ℝ) ^ n :=
      (Nat.cast_le.mpr hcard_le).trans (kFreeShell_card_le n)
    have h2 : Real.exp (-β * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-β) ^ n := by
      have hβ_pos : 0 < β := lt_trans (Real.log_pos (by norm_num)) hβ
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith
    calc
      (S.card : ℝ) * Real.exp (-β * ((n + 1 : ℕ) : ℝ))
          ≤ ((11 / 2 : ℝ) * (11 : ℝ) ^ n) * Real.exp (-β) ^ n :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = (11 / 2 : ℝ) * r ^ n := by dsimp only [r]; rw [mul_pow]; ring
  have htsum_enn :
      ∑' t : KBIrredTerm G, ENNReal.ofReal (kbZetaTerm G β t) ≤
        ENNReal.ofReal (∑' n : ℕ, (11 / 2 : ℝ) * r ^ n) := by
    rw [← ENNReal.tsum_fiberwise (fun t : KBIrredTerm G => ENNReal.ofReal (kbZetaTerm G β t))
      (fun t => t.1.leafCount - 1)]
    calc
      ∑' n : ℕ, ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
          ENNReal.ofReal (kbZetaTerm G β t.1)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((11 / 2 : ℝ) * r ^ n) := ENNReal.tsum_le_tsum hfiber
      _ = ENNReal.ofReal (∑' n : ℕ, (11 / 2 : ℝ) * r ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom_sum).symm
  exact (ENNReal.summable_toReal (lt_of_le_of_lt htsum_enn ENNReal.ofReal_lt_top).ne).congr fun t =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le

private theorem tsum_ennreal_leafCounts (β : ℝ) (hβ : 0 < β) (L_e : ℕ) (hLe : 1 ≤ L_e)
    (t : Term) :
    ∑' w : LeafCounts t,
        ENNReal.ofReal (Real.exp (-β * ((t.leafCount + L_e * totalWraps t w : ℕ) : ℝ))) =
      ENNReal.ofReal
        (Real.exp (-β * (t.leafCount : ℝ)) *
          (1 - Real.exp (-β * (L_e : ℝ)))⁻¹ ^ t.leafCount) := by
  let r : ℝ := Real.exp (-β * (L_e : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (L_e : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  induction t with
  | s | k | j =>
    simp only [Term.leafCount_s, Term.leafCount_k, Term.leafCount_j, Nat.cast_one, mul_one, pow_one]
    change ∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * ((1 + L_e * n : ℕ) : ℝ))) =
      ENNReal.ofReal (Real.exp (-β) * (1 - r)⁻¹)
    have hterm : ∀ n : ℕ,
        Real.exp (-β * ((1 + L_e * n : ℕ) : ℝ)) = Real.exp (-β) * r ^ n := fun n => by
      dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    simp_rw [hterm]
    have hsum : Summable (fun n : ℕ => Real.exp (-β) * r ^ n) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
      tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  | app f x ihf ihx =>
    have hsplit : ∀ w : LeafCounts f × LeafCounts x,
        ENNReal.ofReal (Real.exp (-β * (((f.app x).leafCount + L_e * totalWraps (.app f x) w : ℕ) : ℝ))) =
        ENNReal.ofReal (Real.exp (-β * ((f.leafCount + L_e * totalWraps f w.1 : ℕ) : ℝ))) *
          ENNReal.ofReal (Real.exp (-β * ((x.leafCount + L_e * totalWraps x w.2 : ℕ) : ℝ))) := by
      rintro ⟨wf, wx⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [Term.leafCount_app, totalWraps]
      push_cast; ring
    change ∑' w : LeafCounts f × LeafCounts x, _ = _
    simp_rw [hsplit]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ihf, ihx, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Term.leafCount_app, Nat.cast_add, pow_add]
    have hadd : -β * ((f.leafCount : ℝ) + (x.leafCount : ℝ)) =
        -β * (f.leafCount : ℝ) + -β * (x.leafCount : ℝ) := by ring
    rw [hadd, Real.exp_add]
    ring

/-- Minimum leaf count of a class of a term equivalence. -/
noncomputable def eqvMinLeafCount (Eqv : Setoid Term) (q : Quotient Eqv) : ℕ :=
  sInf {n : ℕ | ∃ t : Term, Quotient.mk Eqv t = q ∧ t.leafCount = n}

private theorem exists_eqvMinLeafCount_rep {Eqv : Setoid Term} (q : Quotient Eqv) :
    ∃ t, Quotient.mk Eqv t = q ∧ t.leafCount = eqvMinLeafCount Eqv q := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep q
  have hne : {n : ℕ | ∃ t : Term, Quotient.mk Eqv t = q ∧ t.leafCount = n}.Nonempty :=
    ⟨t.leafCount, t, ht, rfl⟩
  exact Nat.sInf_mem hne

/-- The partition series for equivalence classes, weighted by their minimum
leaf counts. -/
noncomputable def eqvZetaTerm (Eqv : Setoid Term) (β : ℝ) (q : Quotient Eqv) : ℝ :=
  Real.exp (-β * (eqvMinLeafCount Eqv q : ℝ))

/-- Logarithmic growth threshold of the equivalence-class series. -/
noncomputable def eqvEntropy (Eqv : Setoid Term) : ℝ :=
  sInf {β | Summable (eqvZetaTerm Eqv β)}

private theorem summable_eqvZetaTerm_at_log_twelve (Eqv : Setoid Term) :
    Summable (eqvZetaTerm Eqv (Real.log 12)) := by
  classical
  choose rep hrep hlen using fun q : Quotient Eqv => exists_eqvMinLeafCount_rep q
  have hinj : Function.Injective rep := by
    intro q r h
    rw [← hrep q, ← hrep r, h]
  let G := GrammarWeights.uniformSizeGrammar (Real.log 12)
  have hw := (G.summable_weight
    (GrammarWeights.uniformSizeGrammar_critical_of_ge_log_twelve le_rfl)).comp_injective hinj
  exact hw.congr fun q => by
    dsimp only [Function.comp_apply, G]
    rw [GrammarWeights.uniformSizeGrammar_weight, hlen, eqvZetaTerm]

private theorem summable_eqvZetaTerm_mono {Eqv : Setoid Term} {β γ : ℝ}
    (hβγ : β ≤ γ) (hs : Summable (eqvZetaTerm Eqv β)) : Summable (eqvZetaTerm Eqv γ) :=
  hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun _ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβγ) (Nat.cast_nonneg _))

/-- A sound term equivalence cannot lower the complexity growth threshold
below that of contextual equality. -/
theorem betaCritHstar_le_eqvEntropy (Eqv : Setoid Term)
    (hsound : ∀ {t u : Term}, Eqv.r t u → denoteTerm t = denoteTerm u) :
    betaCritHstar ≤ eqvEntropy Eqv := by
  refine le_csInf ⟨Real.log 12, summable_eqvZetaTerm_at_log_twelve Eqv⟩ (fun β hβ => ?_)
  by_contra! hlt
  apply not_summable_quotientZetaTerm_of_lt hlt
  classical
  choose rep hden hsize using fun c : RepresentedBehavior => exists_minLeafCount_rep c.2
  let key (c : RepresentedBehavior) := Quotient.mk Eqv (rep c)
  have hinj : Function.Injective key := by
    intro a b heq
    apply Subtype.ext
    exact (hden a).symm.trans ((hsound (Quotient.exact heq)).trans (hden b))
  refine (hβ.comp_injective hinj).congr fun c => ?_
  have hle : eqvMinLeafCount Eqv (key c) ≤ (rep c).leafCount :=
    Nat.sInf_le ⟨rep c, rfl, rfl⟩
  obtain ⟨t, ht, hlen⟩ := exists_eqvMinLeafCount_rep (key c)
  have hge : minLeafCount c.1 ≤ eqvMinLeafCount Eqv (key c) :=
    (minLeafCount_le ((hsound (Quotient.exact ht)).trans (hden c))).trans_eq hlen
  exact congrArg (fun n : ℕ => Real.exp (-β * n)) (le_antisymm (hle.trans_eq (hsize c)) hge)

private def leaves : List Term := [.s, .k, .j]

private def shortTerms : List Term :=
  leaves ++ leaves.flatMap fun f => leaves.map (Term.app f)

private theorem leaf_mem_leaves {t : Term} (h : t.leafCount ≤ 1) : t ∈ leaves := by
  cases t with
  | s | k | j => simp [leaves]
  | app f x =>
    have hf := f.leafCount_pos
    have hx := x.leafCount_pos
    simp only [Term.leafCount_app] at h
    omega

private theorem mem_shortTerms {t : Term} (h : t.leafCount ≤ 2) : t ∈ shortTerms := by
  cases t with
  | s | k | j => simp [shortTerms, leaves]
  | app f x =>
    have hf := f.leafCount_pos
    have hx := x.leafCount_pos
    simp only [Term.leafCount_app] at h
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, leaf_mem_leaves (by omega), List.mem_map.mpr ⟨x, leaf_mem_leaves (by omega), rfl⟩⟩)
private theorem denApp (f x : Term) :
    denoteTerm (.app f x) = CombinatoryAlgebra.app (denoteTerm f) (denoteTerm x) := rfl
private theorem topApp (x : Behavior) :
    CombinatoryAlgebra.app (Top.top : Behavior) x = Top.top := Behavior.top_apply _
private theorem botApp (x : Behavior) :
    CombinatoryAlgebra.app (⊥ : Behavior) x = ⊥ := Behavior.bot_apply _
private theorem supApp (f g x : Behavior) :
    CombinatoryAlgebra.app (f ⊔ g) x = CombinatoryAlgebra.app f x ⊔ CombinatoryAlgebra.app g x :=
  Behavior.sup_app _ _ _
local macro "separate " h:ident " by " xs:term : tactic =>
  `(tactic| (
    have hp := congrArg (fun f => BitstringAntichain.applyArgs f $xs) $h
    simp only [denApp, BitstringAntichain.applyArgs, Algebra.k_apply, Algebra.s_apply, Algebra.j_apply,
      topApp, botApp, supApp, Algebra.identity_apply, sup_top_eq, top_sup_eq, sup_bot_eq, bot_sup_eq] at hp
    first | exact Behavior.bot_ne_top hp | exact Behavior.bot_ne_top hp.symm))
private theorem denote_short_ne_identity {t : Term} (h : t.leafCount ≤ 2) :
    denoteTerm t ≠ denoteTerm .identity := by
  intro heq
  have hm := mem_shortTerms h
  fin_cases hm
  all_goals
    first
    | separate heq by [⊥, Top.top]
    | separate heq by [⊥, ⊥, Top.top]
    | separate heq by [⊥, Top.top, ⊥]
    | separate heq by [denoteTerm .k, ⊥, Top.top]
    | separate heq by [denoteTerm .identity, ⊥, Top.top]
    | separate heq by [⊥, Top.top, ⊥, ⊥]

/-- The usual identity term has minimum leaf count in its behavior class. -/
theorem minLeafCount_identity :
    minLeafCount (denoteTerm .identity) = Term.identity.leafCount := by
  refine le_antisymm (minLeafCount_le rfl) ?_
  obtain ⟨t, hd, hsize⟩ := exists_minLeafCount_rep (c := denoteTerm .identity) ⟨Term.identity, rfl⟩
  by_contra! h
  have hthree : Term.identity.leafCount = 3 := rfl
  change minLeafCount (denoteTerm .identity) < Term.identity.leafCount at h
  rw [hthree, ← hsize] at h
  exact denote_short_ne_identity (by omega) hd

/-- The final leaf of the minimum-size term S K K is unobservable, even
if the wrapper is allowed to vary over arbitrary behaviors. -/
theorem identity_leaf_wrapping_collision (e : Term) :
    ∃ u v : LeafCounts .identity, u ≠ v ∧
      denoteTerm (applyIWrappers e .identity u) = denoteTerm (applyIWrappers e .identity v) := by
  let u : (ℕ × ℕ) × ℕ := ((0, 0), 0)
  let v : (ℕ × ℕ) × ℕ := ((0, 0), 1)
  refine ⟨u, v, fun h => ?_, ?_⟩
  · have hs : u.2 = v.2 := congrArg Prod.snd (show u = v from h)
    exact Nat.zero_ne_one hs
  apply Behavior.ext
  intro x
  change Behavior.app (denoteTerm .identity) x =
    Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k))
      (Behavior.app (denoteTerm e) (denoteTerm .k))) x
  have hs : Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k))
      (Behavior.app (denoteTerm e) (denoteTerm .k))) x =
    Behavior.app (Behavior.app (denoteTerm .k) x)
      (Behavior.app (Behavior.app (denoteTerm e) (denoteTerm .k)) x) :=
    Algebra.s_apply _ _ _
  rw [Behavior.identity_apply, hs, Behavior.k_apply]

/-- A sufficient condition for growing the semantic entropy by independent
identity wrappers. For each represented behavior one minimal representative
must retain all of its leaf-count choices in distinct equivalence classes. -/
def HasUnmergedLeafWrappings (Eqv : Setoid Term) (e : Term) : Prop :=
  ∀ c : RepresentedBehavior, ∃ t : Term,
    denoteTerm t = c.1 ∧ t.leafCount = minLeafCount c.1 ∧
      Function.Injective (fun w => Quotient.mk Eqv (applyIWrappers e t w))

private theorem summable_quotientZeta_boosted_of_eqvZeta (Eqv : Setoid Term)
    (hsound : ∀ {t u : Term}, Eqv.r t u → denoteTerm t = denoteTerm u)
    {e : Term} (he : denoteTerm e = denoteTerm .identity)
    (hwrap : HasUnmergedLeafWrappings Eqv e)
    {β : ℝ} (hβ : 0 < β) (hs : Summable (eqvZetaTerm Eqv β)) :
    Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (e.leafCount : ℝ))))) := by
  classical
  choose rep hden hlen hinj using hwrap
  let embed (p : (c : RepresentedBehavior) × LeafCounts (rep c)) :=
    Quotient.mk Eqv (applyIWrappers e (rep p.1) p.2)
  have hembed : Function.Injective embed := by
    rintro ⟨a, wa⟩ ⟨b, wb⟩ h
    have hd := hsound (Quotient.exact h)
    change denoteTerm (applyIWrappers e (rep a) wa) = denoteTerm (applyIWrappers e (rep b) wb) at hd
    rw [applyIWrappers_denote he, applyIWrappers_denote he, hden, hden] at hd
    have hab : a = b := Subtype.ext hd
    subst b
    exact Sigma.ext rfl (heq_of_eq (hinj a h))
  let r := Real.exp (-β * (e.leafCount : ℝ))
  have hr : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (Nat.cast_pos.mpr e.leafCount_pos)))
  have hboost (c : RepresentedBehavior) :
      Real.exp (-β * ((rep c).leafCount : ℝ)) * (1 - r)⁻¹ ^ (rep c).leafCount =
        quotientZetaTerm (β + Real.log (1 - r)) c := by
    rw [quotientZetaTerm, hlen c]
    have hpow : (1 - r)⁻¹ ^ minLeafCount c.1 =
        Real.exp (-Real.log (1 - r) * (minLeafCount c.1 : ℝ)) := by
      rw [inv_pow, neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
    rw [hpow, ← Real.exp_add]
    congr 1
    ring
  have hle :
      ∑' c : RepresentedBehavior, ENNReal.ofReal (quotientZetaTerm (β + Real.log (1 - r)) c) ≤
        ∑' q : Quotient Eqv, ENNReal.ofReal (eqvZetaTerm Eqv β q) := by
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hembed _)
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro c
    rw [← hboost c, ← tsum_ennreal_leafCounts β hβ e.leafCount e.leafCount_pos (rep c)]
    apply ENNReal.tsum_le_tsum
    intro w
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmin : eqvMinLeafCount Eqv (embed ⟨c, w⟩) ≤
        (applyIWrappers e (rep c) w).leafCount := Nat.sInf_le ⟨_, rfl, rfl⟩
    rw [applyIWrappers_leafCount] at hmin
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hmin) (neg_nonpos.mpr hβ.le)
  have hfin : ∑' q : Quotient Eqv, ENNReal.ofReal (eqvZetaTerm Eqv β q) < Top.top := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := eqvZetaTerm Eqv β) (fun _ => (Real.exp_pos _).le) hs]
    exact ENNReal.ofReal_lt_top
  exact (ENNReal.summable_toReal ((lt_of_le_of_lt hle hfin).ne)).congr fun c =>
    ENNReal.toReal_ofReal (quotientZetaTerm_nonneg _ c)

private theorem betaCritHstar_lt_sInf_of_quotient_boost {S : Set ℝ} (hnonempty : S.Nonempty)
    {L : ℕ} (hL : 0 < L)
    (hmono : ∀ {β γ}, β ≤ γ → β ∈ S → γ ∈ S)
    (hboost : ∀ {β}, 0 < β → β ∈ S →
      Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (L : ℝ)))))) :
    BddBelow S ∧ betaCritHstar < sInf S := by
  have hlog_neg (β : ℝ) (hβ : 0 < β) :
      Real.log (1 - Real.exp (-β * (L : ℝ))) < 0 :=
    Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (Nat.cast_pos.mpr hL))))
      (sub_lt_self 1 (Real.exp_pos _))
  have hrate (β : ℝ) (hβ : 0 < β) (hs : β ∈ S) :
      betaCritHstar ≤ β + Real.log (1 - Real.exp (-β * (L : ℝ))) := by
    by_contra! h
    exact not_summable_quotientZetaTerm_of_lt h
      (hboost hβ hs)
  have hlower : ∀ β ∈ S, betaCritHstar ≤ β := by
    intro β hs
    by_cases hβ : 0 < β
    · linarith [hrate β hβ hs, hlog_neg β hβ]
    · let γ := betaCritHstar / 2
      have hγ : 0 < γ := half_pos betaCritHstar_pos
      have hγSum : γ ∈ S := hmono ((le_of_not_gt hβ).trans hγ.le) hs
      dsimp [γ] at hγ hγSum
      linarith [hrate _ hγ hγSum, hlog_neg _ hγ]
  have hbdd : BddBelow S := ⟨betaCritHstar, hlower⟩
  let τ := sInf S
  have hτ : betaCritHstar ≤ τ := le_csInf hnonempty hlower
  let δ := -Real.log (1 - Real.exp (-(τ + 1) * (L : ℝ)))
  have hδ : 0 < δ := neg_pos.mpr (hlog_neg (τ + 1) (by linarith [betaCritHstar_pos]))
  obtain ⟨β, hs, hlt⟩ := Real.lt_sInf_add_pos hnonempty (lt_min hδ zero_lt_one)
  change β < τ + min δ 1 at hlt
  have hβpos : 0 < β := betaCritHstar_pos.trans_le (hlower β hs)
  have hβmax : β ≤ τ + 1 := by linarith [min_le_right δ 1]
  have hlog : Real.log (1 - Real.exp (-β * (L : ℝ))) ≤ -δ := by
    dsimp only [δ]
    rw [neg_neg]
    refine Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβpos) (Nat.cast_pos.mpr hL)))) ?_
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβmax) (Nat.cast_nonneg _))) _
  have hthreshold := hrate β hβpos hs
  refine ⟨hbdd, ?_⟩
  change betaCritHstar < τ
  linarith only [hthreshold, hlog, hlt, min_le_left δ 1]

/-- Any sound equivalence that preserves independent leaf-wrapping choices
on some minimal representative of every behavior has a strict entropy gap. -/
theorem betaCritHstar_lt_eqvEntropy_of_leaf_wrappings (Eqv : Setoid Term)
    (hsound : ∀ {t u : Term}, Eqv.r t u → denoteTerm t = denoteTerm u)
    {e : Term} (he : denoteTerm e = denoteTerm .identity)
    (hwrap : HasUnmergedLeafWrappings Eqv e) : betaCritHstar < eqvEntropy Eqv :=
  (betaCritHstar_lt_sInf_of_quotient_boost
    ⟨Real.log 12, summable_eqvZetaTerm_at_log_twelve Eqv⟩ e.leafCount_pos
    summable_eqvZetaTerm_mono (summable_quotientZeta_boosted_of_eqvZeta Eqv hsound he hwrap)).2

private theorem summable_quotientZeta_boosted_of_irreducibleZeta
    (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) {e : Term}
    (he_den : denoteTerm e = denoteTerm .identity)
    (hw : ∀ {t}, KBIrreducible R G t → ∀ w, KBIrreducible R G (applyIWrappers e t w))
    {β : ℝ} (hβ : 0 < β)
    (hsum : Summable fun t : {t : Term // KBIrreducible R G t} =>
      Real.exp (-β * (t.1.leafCount : ℝ))) :
    Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (e.leafCount : ℝ))))) := by
  classical
  let weight (t : {t : Term // KBIrreducible R G t}) := Real.exp (-β * (t.1.leafCount : ℝ))
  have hrep_ex : ∀ c : RepresentedBehavior,
      ∃ t : Term, KBIrreducible R G t ∧ denoteTerm t = c.1 ∧
        t.leafCount = minLeafCount c.1 := by
    intro c
    obtain ⟨t₀, ht₀_den, ht₀_leaf⟩ := exists_minLeafCount_rep c.2
    obtain ⟨t, _, ht_irr, ht_den, ht_le⟩ := exists_kbIrred_of_term R G t₀
    have hge : minLeafCount c.1 ≤ t.leafCount := minLeafCount_le (ht_den.trans ht₀_den)
    exact ⟨t, ht_irr, ht_den.trans ht₀_den, le_antisymm (ht_le.trans ht₀_leaf.le) hge⟩
  let rep : RepresentedBehavior → Term := fun c => Classical.choose (hrep_ex c)
  have hrep_irr : ∀ c, KBIrreducible R G (rep c) := fun c => (Classical.choose_spec (hrep_ex c)).1
  have hrep_den : ∀ c, denoteTerm (rep c) = c.1 := fun c => (Classical.choose_spec (hrep_ex c)).2.1
  have hrep_leaf : ∀ c, (rep c).leafCount = minLeafCount c.1 := fun c => (Classical.choose_spec (hrep_ex c)).2.2
  let embed : (c : RepresentedBehavior) × LeafCounts (rep c) → {t : Term // KBIrreducible R G t} := fun p =>
    ⟨applyIWrappers e (rep p.1) p.2,
      hw (hrep_irr p.1) p.2⟩
  have hembed_inj : Function.Injective embed := by
    rintro ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ h
    have ht : applyIWrappers e (rep c₁) w₁ = applyIWrappers e (rep c₂) w₂ :=
      congrArg Subtype.val h
    have hc : c₁ = c₂ := by
      apply Subtype.ext
      have h1 := applyIWrappers_denote he_den (rep c₁) w₁
      have h2 := applyIWrappers_denote he_den (rep c₂) w₂
      rw [hrep_den c₁] at h1
      rw [hrep_den c₂] at h2
      rw [← h1, ← h2, ht]
    subst hc
    exact Sigma.ext rfl (heq_of_eq (applyIWrappers_injective e (rep c₁) ht))
  let r : ℝ := Real.exp (-β * (e.leafCount : ℝ))
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (e.leafCount : ℝ) := Nat.cast_pos.mpr e.leafCount_pos
    nlinarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hboost_eq : ∀ c : RepresentedBehavior,
      Real.exp (-β * ((rep c).leafCount : ℝ)) * (1 - r)⁻¹ ^ (rep c).leafCount =
        quotientZetaTerm (β + Real.log (1 - r)) c := by
    intro c
    rw [quotientZetaTerm, hrep_leaf c]
    have hpow : (1 - r)⁻¹ ^ minLeafCount c.1 =
        Real.exp (-Real.log (1 - r) * (minLeafCount c.1 : ℝ)) := by
      rw [inv_pow, neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h1mr_pos]
    rw [hpow, ← Real.exp_add]
    congr 1; ring
  have htsum_le :
      ∑' c : RepresentedBehavior, ENNReal.ofReal (quotientZetaTerm (β + Real.log (1 - r)) c) ≤
        ∑' t : {t : Term // KBIrreducible R G t}, ENNReal.ofReal (weight t) := by
    have h1 :
        ∑' p : (c : RepresentedBehavior) × LeafCounts (rep c),
          ENNReal.ofReal (weight (embed p)) ≤
        ∑' t : {t : Term // KBIrreducible R G t}, ENNReal.ofReal (weight t) :=
      ENNReal.tsum_comp_le_tsum_of_injective hembed_inj
        (fun t : {t : Term // KBIrreducible R G t} => ENNReal.ofReal (weight t))
    refine le_trans ?_ h1
    rw [ENNReal.tsum_sigma']
    refine le_of_eq (tsum_congr fun c => ?_)
    rw [← hboost_eq c, ← tsum_ennreal_leafCounts β hβ e.leafCount e.leafCount_pos (rep c)]
    refine tsum_congr fun w => ?_
    simp only [weight, embed, applyIWrappers_leafCount]
  have hfin_rhs : ∑' t : {t : Term // KBIrreducible R G t}, ENNReal.ofReal (weight t) < Top.top := by
    have hnn : ∀ t : {t : Term // KBIrreducible R G t}, 0 ≤ weight t := fun _ => (Real.exp_pos _).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_lt_top
  exact (ENNReal.summable_toReal (lt_of_le_of_lt htsum_le hfin_rhs).ne).congr fun c =>
    ENNReal.toReal_ofReal (quotientZetaTerm_nonneg _ c)

/-- **Key boosting lemma:** For any `G : FiniteEGraph m`, any unrepresented
identity gadget `e`, and any `β > 0`, if `kbZetaTerm G β` is summable then
`quotientZetaTerm (β + log (1 - exp (-β * e.leafCount)))` is summable. -/
theorem summable_quotientZeta_boosted_of_kbZeta {m : Nat} (G : FiniteEGraph m)
    {e : Term}
    (he_den : denoteTerm e = Algebra.denote .identity)
    (he_irr : KBIrreducible kSchematic G e)
    (he_unrep : ∀ c : Fin m, ¬ Represents G e c)
    (he_nek : e ≠ .k) (he_nonk : isKApp e = false)
    {β : ℝ} (hβ : 0 < β) (hsum : Summable (kbZetaTerm G β)) :
    Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (e.leafCount : ℝ))))) :=
  summable_quotientZeta_boosted_of_irreducibleZeta kSchematic G he_den
    (applyIWrappers_kbIrreducible he_irr he_unrep he_nek he_nonk) hβ hsum

/-- **Strict base-rate / entropy gap (`b_* < b_KB(G) ≤ 11`, Target 3):**
For *every* finite sound congruence-closed E-graph `G : FiniteEGraph m`, the
exponential growth rate `betaKB G` of `KBStep kSchematic G`-normal forms is
strictly greater than the semantic entropy rate `betaCritHstar` (and at most
`log 11`). -/
theorem betaCritHstar_lt_betaKB {m : Nat} (G : FiniteEGraph m) :
    betaCritHstar < betaKB G ∧ betaKB G ≤ Real.log 11 := by
  obtain ⟨e, he_den, he_irr, he_unrep, he_nek, he_nonk⟩ := exists_unrepresented_id_gadget G
  let S := {β : ℝ | Summable (kbZetaTerm G β)}
  have hnonempty : S.Nonempty :=
    ⟨Real.log 11 + 1, summable_kbZetaTerm_of_gt_log_eleven G (lt_add_one _)⟩
  have hmono {β γ : ℝ} (hβγ : β ≤ γ) (hs : β ∈ S) : γ ∈ S := by
    refine hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun _ => ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβγ) (Nat.cast_nonneg _))
  have hboost {β : ℝ} (hβ : 0 < β) (hs : β ∈ S) :
      Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (e.leafCount : ℝ))))) :=
    summable_quotientZeta_boosted_of_kbZeta G he_den he_irr he_unrep he_nek he_nonk hβ hs
  obtain ⟨hbdd, hlt⟩ := betaCritHstar_lt_sInf_of_quotient_boost hnonempty e.leafCount_pos hmono hboost
  refine ⟨hlt, le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact csInf_le hbdd (summable_kbZetaTerm_of_gt_log_eleven G (by linarith))


theorem bstar_lt_bKB {m : Nat} (G : FiniteEGraph m) :
    Real.exp betaCritHstar < Real.exp (betaKB G) :=
  Real.exp_lt_exp.mpr (betaCritHstar_lt_betaKB G).1

/-! ### Strict gap with schematic join simplification -/

/-- Contextual simplification of a join whose left operand is a literal
extremum. -/
inductive JoinExtremeStep : Term → Term → Prop
  | top (x : Term) : JoinExtremeStep (.app (.app .j .top) x) .top
  | bot (x : Term) : JoinExtremeStep (.app (.app .j .bottom) x) x
  | appL {f g x : Term} : JoinExtremeStep f g → JoinExtremeStep (.app f x) (.app g x)
  | appR {f x y : Term} : JoinExtremeStep x y → JoinExtremeStep (.app f x) (.app f y)

/-- Contextual constant reduction and the two schematic join reductions
with a literal extremum on the left. -/
def kJoinExtremeSchematic : SchematicSystem where
  step t u := KRuleStep t u ∨ JoinExtremeStep t u
  sound := by
    intro t u h
    rcases h with hk | hj
    · exact kSchematic.sound hk
    induction hj with
    | top x =>
      change Behavior.app (Behavior.app (denoteTerm .j) (denoteTerm .top))
        (denoteTerm x) = denoteTerm .top
      have he : denoteTerm .top = Top.top := Behavior.denote_top
      rw [Behavior.j_apply, he, top_sup_eq]
    | bot x =>
      change Behavior.app (Behavior.app (denoteTerm .j) (denoteTerm .bottom))
        (denoteTerm x) = denoteTerm x
      have he : denoteTerm .bottom = ⊥ := Behavior.denote_bottom
      rw [Behavior.j_apply, he, bot_sup_eq]
    | appL _ ih => exact congrArg (fun f => Behavior.app f _) ih
    | appR _ ih => exact congrArg (fun x => Behavior.app _ x) ih
  decreasing := by
    intro t u h
    rcases h with hk | hj
    · exact kSchematic.decreasing hk
    induction hj with
    | top x => exact termLt_trans (termLt_app_right .j .top) (termLt_app_left _ x)
    | bot x => exact termLt_app_right _ x
    | appL _ ih => exact termLt_app_mono_left ih _
    | appR _ ih => exact termLt_app_mono_right _ ih
  appL h := h.elim (fun hk => Or.inl (.appL hk)) (fun hj => Or.inr (.appL hj))
  appR h := h.elim (fun hk => Or.inl (.appR hk)) (fun hj => Or.inr (.appR hj))

private theorem exists_joinExtreme_wrapper {m : ℕ} (G : FiniteEGraph m) :
    ∃ e : Term, denoteTerm e = denoteTerm .identity ∧
      KBIrreducible kJoinExtremeSchematic G e ∧
      (∀ c, ¬ Represents G e c) ∧ e ≠ .k ∧ isKApp e = false ∧
      max (Term.app .j .top).leafCount (Term.app .j .bottom).leafCount < e.leafCount := by
  let L := max (Term.app .j .top).leafCount (Term.app .j .bottom).leafCount
  obtain ⟨t, ht, hsize, hnot⟩ := exists_large_unrepresented_kbIrred kJoinExtremeSchematic G L
  have hunrep := not_represents_of_not_mem_range hnot
  let e := Term.app (.app .s .k) t
  refine ⟨e, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · apply Behavior.ext
    intro x
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) (denoteTerm t)) x =
      Behavior.app (denoteTerm .identity) x
    rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k, Behavior.identity_apply]
  · intro u hu
    change KBStep kJoinExtremeSchematic G (.app (.app .s .k) t) u at hu
    rcases hu with (hk | hj) | hd
    · cases hk with
      | appL hf => exact kbIrreducible_sk kJoinExtremeSchematic G _ (Or.inl (Or.inl hf))
      | appR hx => exact ht _ (Or.inl (Or.inl hx))
    · cases hj with
      | appL hf => exact kbIrreducible_sk kJoinExtremeSchematic G _ (Or.inl (Or.inr hf))
      | appR hx => exact ht _ (Or.inl (Or.inr hx))
    · cases hd with
      | root h => rw [distillLookup_eq_none_of_not_represented_right hunrep] at h; cases h
      | appL hf => exact kbIrreducible_sk kJoinExtremeSchematic G _ (Or.inr hf)
      | appR hx => exact ht _ (Or.inr hx)
  · intro c hc
    change Represents G (.app (.app .s .k) t) c at hc
    cases hc with
    | app _ hx _ => exact hunrep _ hx
  · change Term.app (.app .s .k) t ≠ .k
    intro h
    cases h
  · change L < (Term.app (.app .s .k) t).leafCount
    rw [Term.leafCount_app]
    omega

private theorem applyIWrappers_eq_of_small {e t z : Term} {w : LeafCounts t}
    (hsize : z.leafCount < e.leafCount) (heq : applyIWrappers e t w = z) : t = z := by
  have hzero : totalWraps t w = 0 := by
    by_contra! h
    have hw := congrArg Term.leafCount heq
    rw [applyIWrappers_leafCount] at hw
    have hle := Nat.le_mul_of_pos_right e.leafCount (Nat.pos_of_ne_zero h)
    omega
  rwa [applyIWrappers_eq_self_of_zero e t w hzero] at heq

private theorem noJoinExtreme_iterApp {e t : Term}
    (he : ∀ u, ¬ JoinExtremeStep e u)
    (hsize : max (Term.app .j .top).leafCount (Term.app .j .bottom).leafCount < e.leafCount)
    (ht : ∀ u, ¬ JoinExtremeStep t u) (n : ℕ) : ∀ u, ¬ JoinExtremeStep (iterApp e n t) u := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    intro u hu
    change JoinExtremeStep (.app e (iterApp e n t)) u at hu
    cases hu with
    | top => exact (not_lt_of_ge (le_max_left _ _)) hsize
    | bot => exact (not_lt_of_ge (le_max_right _ _)) hsize
    | appL h => exact he _ h
    | appR h => exact ih _ h

private theorem noJoinExtreme_applyIWrappers {e t : Term}
    (he : ∀ u, ¬ JoinExtremeStep e u)
    (hsize : max (Term.app .j .top).leafCount (Term.app .j .bottom).leafCount < e.leafCount)
    (ht : ∀ u, ¬ JoinExtremeStep t u) (w : LeafCounts t) :
    ∀ u, ¬ JoinExtremeStep (applyIWrappers e t w) u := by
  induction t with
  | s | k | j => exact noJoinExtreme_iterApp he hsize ht w
  | app f x ihf ihx =>
    obtain ⟨wf, wx⟩ := w
    have hf := ihf (fun _ h => ht _ (.appL h)) wf
    have hx := ihx (fun _ h => ht _ (.appR h)) wx
    intro u hu
    change JoinExtremeStep (.app (applyIWrappers e f wf) (applyIWrappers e x wx)) u at hu
    generalize hfw : applyIWrappers e f wf = f' at hu hf
    cases hu with
    | top =>
      have h := applyIWrappers_eq_of_small ((le_max_left _ _).trans_lt hsize) hfw
      exact ht _ (h ▸ JoinExtremeStep.top x)
    | bot =>
      have h := applyIWrappers_eq_of_small ((le_max_right _ _).trans_lt hsize) hfw
      exact ht _ (h ▸ JoinExtremeStep.bot x)
    | appL h => exact hf _ h
    | appR h => exact hx _ h

private theorem kbIrreducible_joinExtreme_iff {m : ℕ} {G : FiniteEGraph m} {t : Term} :
    KBIrreducible kJoinExtremeSchematic G t ↔
      KBIrreducible kSchematic G t ∧ ∀ u, ¬ JoinExtremeStep t u := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (hu.elim (fun hk => Or.inl (Or.inl hk)) Or.inr),
      fun u hu => h u (Or.inl (Or.inr hu))⟩
  · rintro ⟨hk, hj⟩ u ((h | h) | h)
    · exact hk u (Or.inl h)
    · exact hj u h
    · exact hk u (Or.inr h)

private theorem applyIWrappers_joinExtreme_irreducible {m : ℕ} {G : FiniteEGraph m} {e t : Term}
    (he : KBIrreducible kJoinExtremeSchematic G e) (he_unrep : ∀ c, ¬ Represents G e c)
    (he_nek : e ≠ .k) (he_nonk : isKApp e = false)
    (hsize : max (Term.app .j .top).leafCount (Term.app .j .bottom).leafCount < e.leafCount)
    (ht : KBIrreducible kJoinExtremeSchematic G t) (w : LeafCounts t) :
    KBIrreducible kJoinExtremeSchematic G (applyIWrappers e t w) := by
  obtain ⟨hek, hej⟩ := kbIrreducible_joinExtreme_iff.mp he
  obtain ⟨htk, htj⟩ := kbIrreducible_joinExtreme_iff.mp ht
  exact kbIrreducible_joinExtreme_iff.mpr
    ⟨applyIWrappers_kbIrreducible hek he_unrep he_nek he_nonk htk w,
      noJoinExtreme_applyIWrappers hej hsize htj w⟩

/-- The convergence threshold of the irreducible-term series for contextual
constant reduction and the two left-extremum join rules, with the graph's
distilled rules. -/
noncomputable def betaJoinExtremeKB {m : ℕ} (G : FiniteEGraph m) : ℝ :=
  sInf {β : ℝ | Summable fun t : {t : Term // KBIrreducible kJoinExtremeSchematic G t} =>
    Real.exp (-β * (t.1.leafCount : ℝ))}

/-- The strict growth gap holds for contextual constant reduction with
left-extremum join simplification and every finite sound E-graph. -/
theorem bstar_lt_bJoinExtremeKB {m : ℕ} (G : FiniteEGraph m) :
    Real.exp betaCritHstar < Real.exp (betaJoinExtremeKB G) := by
  obtain ⟨e, hden, hirr, hunrep, hne, hnonk, hsize⟩ := exists_joinExtreme_wrapper G
  apply Real.exp_lt_exp.mpr
  let S := {β : ℝ | Summable fun t : {t : Term // KBIrreducible kJoinExtremeSchematic G t} =>
    Real.exp (-β * (t.1.leafCount : ℝ))}
  change betaCritHstar < sInf S
  have hnonempty : S.Nonempty := by
    refine ⟨Real.log 11 + 1, ?_⟩
    let f (t : {t : Term // KBIrreducible kJoinExtremeSchematic G t}) : KBIrredTerm G :=
      ⟨t.1, (kbIrreducible_joinExtreme_iff.mp t.2).1⟩
    have hf : Function.Injective f := by
      intro a b h
      exact Subtype.ext (congrArg (fun t : KBIrredTerm G => t.1) h)
    have hs : Summable (kbZetaTerm G (Real.log 11 + 1)) :=
      summable_kbZetaTerm_of_gt_log_eleven G (lt_add_one _)
    have hcomp := hs.comp_injective hf
    change Summable (fun t : {t : Term // KBIrreducible kJoinExtremeSchematic G t} =>
      Real.exp (-(Real.log 11 + 1) * (t.1.leafCount : ℝ)))
    exact hcomp.congr (fun _ => rfl)
  have hmono {β γ : ℝ} (hβγ : β ≤ γ) (hs : β ∈ S) : γ ∈ S := by
    change Summable (fun t : {t : Term // KBIrreducible kJoinExtremeSchematic G t} =>
      Real.exp (-β * (t.1.leafCount : ℝ))) at hs
    change Summable (fun t : {t : Term // KBIrreducible kJoinExtremeSchematic G t} =>
      Real.exp (-γ * (t.1.leafCount : ℝ)))
    apply Summable.of_nonneg_of_le _ _ hs
    · exact fun _ => (Real.exp_pos _).le
    · exact fun _ => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hβγ) (Nat.cast_nonneg _))
  have hboost {β : ℝ} (hβ : 0 < β) (hs : β ∈ S) :
      Summable (quotientZetaTerm (β + Real.log (1 - Real.exp (-β * (e.leafCount : ℝ))))) :=
    summable_quotientZeta_boosted_of_irreducibleZeta kJoinExtremeSchematic G hden
      (fun ht w => applyIWrappers_joinExtreme_irreducible hirr hunrep hne hnonk hsize ht w) hβ hs
  exact (betaCritHstar_lt_sInf_of_quotient_boost hnonempty e.leafCount_pos hmono hboost).2

/-! ### 4. Undecided `DIV(x)` terms: base `> b_*` and positive density -/

open Classical in
/-- `DIV`-wrapped `KBStep kSchematic G`-normal forms of leaf count `≤ L` whose
argument `x` is not represented in `G`. -/
noncomputable def undecidedDivBall {m : Nat} (G : FiniteEGraph m) (d : Term) (L : ℕ) :
    Finset Term :=
  (kbBall kSchematic G L).filter fun t =>
    ∃ x : Term, t = .app d x ∧ ∀ c : Fin m, ¬ Represents G x c

theorem kbBall_sub_le_undecidedDivBall {m : Nat} (G : FiniteEGraph m) {d : Term}
    (hd_irr : KBIrreducible kSchematic G d) (hd_nonk : isKApp d = false) (L : ℕ) :
    (kbBall kSchematic G L).card - m ≤ (undecidedDivBall G d (L + d.leafCount)).card := by
  classical
  let repInG : Finset Term := (kbBall kSchematic G L).filter fun x => ∃ c : Fin m, Represents G x c
  let unrep : Finset Term := (kbBall kSchematic G L).filter fun x => ∀ c : Fin m, ¬ Represents G x c
  have hrep_card : repInG.card ≤ m :=
    kbIrreducible_represented_card_le G repInG
      (fun _ hx => (mem_kbBall_iff.mp (Finset.mem_filter.mp hx).1).2)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hpart : (kbBall kSchematic G L).card = repInG.card + unrep.card := by
    have hunion : kbBall kSchematic G L = repInG ∪ unrep := by
      ext x; simp only [repInG, unrep, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint repInG unrep := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 c hc
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsub : unrep.image (Term.app d) ⊆ undecidedDivBall G d (L + d.leafCount) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hx_ball, hx_unrep⟩
    rcases mem_kbBall_iff.mp hx_ball with ⟨hx_leaf, hx_irr⟩
    refine Finset.mem_filter.mpr ⟨mem_kbBall_iff.mpr ⟨?_, ?_⟩, ⟨x, rfl, hx_unrep⟩⟩
    · simp only [Term.leafCount_app]; omega
    · exact kbIrreducible_app_div_of_not_represented hd_irr hd_nonk hx_irr hx_unrep
  have hinj : Function.Injective (Term.app d) := fun a b h => (Term.app.inj h).2
  have hle : unrep.card ≤ (undecidedDivBall G d (L + d.leafCount)).card := by
    rw [← Finset.card_image_of_injective unrep hinj]
    exact Finset.card_le_card hsub
  omega

private theorem exists_kbBall_stride_bound {m : ℕ} (G : FiniteEGraph m)
    {L_d L₀ : ℕ} (hLd_pos : 0 < L_d) (hL₀_pos : 0 < (kbBall kSchematic G L₀).card) :
    ∃ k : ℕ, ((kbBall kSchematic G (L₀ + (k + 1) * L_d)).card : ℝ) ≤
      (12 : ℝ) ^ L_d * ((kbBall kSchematic G (L₀ + k * L_d)).card : ℝ) := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ k : ℕ,
      ((12 : ℝ) ^ L_d) ^ k * ((kbBall kSchematic G L₀).card : ℝ) ≤
        ((kbBall kSchematic G (L₀ + k * L_d)).card : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hno k).le
      have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (12 : ℝ) ^ L_d)
      calc
        ((12 : ℝ) ^ L_d) ^ (k + 1) * ((kbBall kSchematic G L₀).card : ℝ)
            = (12 : ℝ) ^ L_d * (((12 : ℝ) ^ L_d) ^ k * ((kbBall kSchematic G L₀).card : ℝ)) := by
              rw [pow_succ']; ring
        _ ≤ (12 : ℝ) ^ L_d * ((kbBall kSchematic G (L₀ + k * L_d)).card : ℝ) := hmul
        _ ≤ ((kbBall kSchematic G (L₀ + (k + 1) * L_d)).card : ℝ) := hstep
  have hratio : (1 : ℝ) < (12 / 11 : ℝ) ^ L_d := one_lt_pow₀ (by norm_num) hLd_pos.ne'
  have htend : Tendsto (fun k : ℕ => ((12 / 11 : ℝ) ^ L_d) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend ((11 : ℝ) ^ L₀ + 1)).exists
  have hlo := hgrow k
  have hhi := kbBall_card_le_eleven_pow G (L₀ + k * L_d)
  have hcomb : ((12 : ℝ) ^ L_d) ^ k ≤ (11 : ℝ) ^ L₀ * ((11 : ℝ) ^ L_d) ^ k := by
    have h1 : (1 : ℝ) ≤ ((kbBall kSchematic G L₀).card : ℝ) := by exact_mod_cast hL₀_pos
    have h2 := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hlo.trans hhi)
    rw [mul_one, pow_add, mul_comm k L_d, pow_mul] at h2
    exact h2
  have hpos11 : (0 : ℝ) < ((11 : ℝ) ^ L_d) ^ k := by positivity
  have hdiv : ((12 / 11 : ℝ) ^ L_d) ^ k ≤ (11 : ℝ) ^ L₀ := by
    rw [div_pow, div_pow, div_le_iff₀ hpos11]
    exact hcomb
  linarith

/-- **Positive unweighted upper density of undecided `DIV x` normal forms:**
For every finite sound E-graph `G : FiniteEGraph m`, its `DIV` normal form `d`
leaves undecided `DIV x` terms with density at least `(1 / 2) * 12⁻¹ ^ d.leafCount`
inside `kbBall kSchematic G L` for infinitely many `L`. -/
theorem undecided_div_upper_density_pos {m : Nat} (G : FiniteEGraph m) :
    ∃ d : Term,
      denoteTerm d = Behavior.div ∧
      ∀ N : ℕ, ∃ L ≥ N,
        (1 / 2 : ℝ) * (12 : ℝ)⁻¹ ^ d.leafCount * ((kbBall kSchematic G L).card : ℝ) ≤
          ((undecidedDivBall G d L).card : ℝ) := by
  obtain ⟨d, hd_irr, hd_den, _, hd_nonk⟩ := exists_kbIrred_div G
  obtain ⟨e, _, he_irr, he_unrep, _, he_nonk⟩ := exists_unrepresented_id_gadget G
  refine ⟨d, hd_den, fun N => ?_⟩
  -- First find `L₁ ≥ N` where `2 * m ≤ (kbBall kSchematic G L₁).card`:
  have hkb_unbounded : ∀ B : ℕ, ∃ L ≥ N, B ≤ (kbBall kSchematic G L).card := by
    intro B
    let L : ℕ := max N (1 + e.leafCount * B)
    refine ⟨L, le_max_left _ _, ?_⟩
    let S : Finset Term := (Finset.range B).image fun n => iterApp e n .s
    have hsub : S ⊆ kbBall kSchematic G L := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
      have hn_lt : n < B := Finset.mem_range.mp hn
      rw [mem_kbBall_iff]
      refine ⟨?_, kbIrreducible_iterApp he_irr he_unrep he_nonk
        (kbIrreducible_leaf (x := .s) trivial) n⟩
      rw [iterApp_leafCount, Term.leafCount_s]
      have : e.leafCount * n ≤ e.leafCount * B := Nat.mul_le_mul_left _ hn_lt.le
      omega
    have hcard : S.card = B := by
      rw [Finset.card_image_of_injective _ (iterApp_injective_of_isLeaf e (x := .s) trivial),
        Finset.card_range]
    exact hcard ▸ Finset.card_le_card hsub
  obtain ⟨L₀, hL₀_ge, hL₀_card⟩ := hkb_unbounded (2 * m + 1)
  have hL₀_pos : 0 < (kbBall kSchematic G L₀).card := by omega
  -- By contradiction, if `(kbBall (L₀ + k * L_d)).card` grew by `> 12^L_d` at every step,
  -- it would exceed `11^(L₀ + k * L_d)`, contradicting `kbBall_card_le_eleven_pow`!
  let L_d : ℕ := d.leafCount
  have hLd_pos : 0 < L_d := d.leafCount_pos
  obtain ⟨k, hk⟩ := exists_kbBall_stride_bound G hLd_pos hL₀_pos
  let L₁ : ℕ := L₀ + k * L_d
  have hL₁_ge : L₀ ≤ L₁ := Nat.le_add_right _ _
  have hmono : (kbBall kSchematic G L₀).card ≤ (kbBall kSchematic G L₁).card := by
    refine Finset.card_le_card fun t ht => ?_
    rcases mem_kbBall_iff.mp ht with ⟨hl, hi⟩
    exact mem_kbBall_iff.mpr ⟨hl.trans hL₁_ge, hi⟩
  have hhalf : (1 / 2 : ℝ) * ((kbBall kSchematic G L₁).card : ℝ) ≤
      (((kbBall kSchematic G L₁).card - m : ℕ) : ℝ) := by
    have hm_le : m ≤ (kbBall kSchematic G L₁).card := by omega
    rw [Nat.cast_sub hm_le]
    have h2m : (2 * m : ℝ) ≤ ((kbBall kSchematic G L₁).card : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ (kbBall kSchematic G L₁).card)
    linarith
  have hstep_eq : L₁ + d.leafCount = L₀ + (k + 1) * L_d := by
    dsimp only [L₁, L_d]; ring
  refine ⟨L₁ + d.leafCount, by omega, ?_⟩
  have hdiv_le := kbBall_sub_le_undecidedDivBall G hd_irr hd_nonk L₁
  have hdiv_real : (((kbBall kSchematic G L₁).card - m : ℕ) : ℝ) ≤
      ((undecidedDivBall G d (L₁ + d.leafCount)).card : ℝ) := by exact_mod_cast hdiv_le
  have hinv_le : (12 : ℝ)⁻¹ ^ d.leafCount * ((kbBall kSchematic G (L₁ + d.leafCount)).card : ℝ) ≤
      ((kbBall kSchematic G L₁).card : ℝ) := by
    rw [hstep_eq]
    have hmul := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ (12 : ℝ)⁻¹ ^ L_d)
    have hcancel : (12 : ℝ)⁻¹ ^ L_d * (12 : ℝ) ^ L_d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  calc
    (1 / 2 : ℝ) * (12 : ℝ)⁻¹ ^ d.leafCount * ((kbBall kSchematic G (L₁ + d.leafCount)).card : ℝ)
        = (1 / 2 : ℝ) * ((12 : ℝ)⁻¹ ^ d.leafCount * ((kbBall kSchematic G (L₁ + d.leafCount)).card : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((kbBall kSchematic G L₁).card : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    _ ≤ (((kbBall kSchematic G L₁).card - m : ℕ) : ℝ) := hhalf
    _ ≤ ((undecidedDivBall G d (L₁ + d.leafCount)).card : ℝ) := hdiv_real

/-- **Undecided `DIV x` normal forms have strictly positive PCFG mass** under
every normalizable grammar `W : GrammarWeights`. -/
theorem undecided_div_pcfg_pos_mass {m : Nat} (G : FiniteEGraph m)
    (W : GrammarWeights) (critical : 4 * W.app * W.leafWeight ≤ 1) :
    ∃ d : Term,
      denoteTerm d = Behavior.div ∧
      0 < ∑' t : {t : KBIrredTerm G // ∃ x, t.1 = .app d x ∧ ∀ c : Fin m, ¬ Represents G x c},
        W.weight t.1.1 := by
  obtain ⟨d, hd_irr, hd_den, _, hd_nonk⟩ := exists_kbIrred_div G
  obtain ⟨t₀, ht₀_irr, _, ht₀_unrep⟩ := exists_unrepresented_kbIrred G
  let target : {t : KBIrredTerm G // ∃ x, t.1 = .app d x ∧ ∀ c : Fin m, ¬ Represents G x c} :=
    ⟨⟨.app d t₀, kbIrreducible_app_div_of_not_represented hd_irr hd_nonk ht₀_irr ht₀_unrep⟩,
      ⟨t₀, rfl, ht₀_unrep⟩⟩
  have hsum : Summable (fun t : {t : KBIrredTerm G // ∃ x, t.1 = .app d x ∧ ∀ c : Fin m, ¬ Represents G x c} =>
      W.weight t.1.1) := by
    have hinj : Function.Injective (fun t : {t : KBIrredTerm G // ∃ x, t.1 = .app d x ∧ ∀ c : Fin m, ¬ Represents G x c} =>
        t.1.1) := fun a b h => Subtype.ext (Subtype.ext h)
    exact (W.summable_weight critical).comp_injective hinj
  refine ⟨d, hd_den, lt_of_lt_of_le (W.weight_pos target.1.1) ?_⟩
  have hle := hsum.sum_le_tsum {target} (fun t _ => (W.weight_pos t.1.1).le)
  simpa only [Finset.sum_singleton] using hle

/-- **Exponential growth of undecided `DIV x` normal forms strictly beats `b_*`:**
For every finite sound E-graph `G : FiniteEGraph m`, its `DIV` normal form `d`,
every `β < betaKB G` (in particular any `β ∈ (betaCritHstar, betaKB G)`), and
every constant `C > 0`, there are infinitely many `L` where
`C * exp (β * L) < (undecidedDivBall G d L).card`. -/
theorem undecided_div_beats_bstar {m : Nat} (G : FiniteEGraph m) :
    ∃ d : Term,
      denoteTerm d = Behavior.div ∧
      ∀ β : ℝ, betaCritHstar < β → β < betaKB G →
        ∀ (C : ℝ) (N : ℕ), ∃ L ≥ N,
          C * Real.exp (β * (L : ℝ)) < ((undecidedDivBall G d L).card : ℝ) := by
  obtain ⟨d, hd_irr, hd_den, _, hd_nonk⟩ := exists_kbIrred_div G
  refine ⟨d, hd_den, fun β hβ_lo hβ_hi C N => ?_⟩
  let β' : ℝ := (β + betaKB G) / 2
  have hβ'_gt : β < β' := by dsimp only [β']; linarith
  have hβ'_lt : β' < betaKB G := by dsimp only [β']; linarith
  have hnot_sum : ¬ Summable (kbZetaTerm G β') := fun hs => by
    have hbdd : BddBelow {γ : ℝ | Summable (kbZetaTerm G γ)} := by
      refine ⟨0, fun γ hγ => ?_⟩
      by_contra hneg; push Not at hneg
      obtain ⟨e, _, he_irr, he_unrep, _, he_nonk⟩ := exists_unrepresented_id_gadget G
      have hinj : Function.Injective (fun n : ℕ => (⟨iterApp e n .s,
          kbIrreducible_iterApp he_irr he_unrep he_nonk (kbIrreducible_leaf (x := .s) trivial) n⟩ : KBIrredTerm G)) :=
        fun a b h => iterApp_injective_of_isLeaf e (x := .s) trivial (congrArg Subtype.val h)
      have hlim := (hγ.comp_injective hinj).tendsto_atTop_zero
      have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply, kbZetaTerm]
        exact Real.one_le_exp (by
          have : (0 : ℝ) ≤ ((iterApp e n .s).leafCount : ℝ) := Nat.cast_nonneg _; nlinarith))
      linarith
    exact not_le_of_gt hβ'_lt (csInf_le hbdd hs)
  -- If `(undecidedDivBall G d L).card ≤ C * exp (β * L)` for all `L ≥ N`,
  -- then `(kbBall kSchematic G L).card ≤ m + C * exp (β * (L + L_d))` for all `L ≥ N`,
  -- making `kbZetaTerm G β'` summable, contradiction!
  by_contra hle
  push Not at hle
  have hβ'_pos : 0 < β' := lt_trans (lt_trans betaCritHstar_pos hβ_lo) hβ'_gt
  let C' : ℝ := max C 0 * Real.exp (β * (d.leafCount : ℝ)) + (m : ℝ) +
    ((kbBall kSchematic G N).card : ℝ)
  have hC'_nn : 0 ≤ C' := by positivity
  have hball_le : ∀ n : ℕ, ((kbBall kSchematic G (n + 1)).card : ℝ) ≤
      C' * Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by
    intro n
    by_cases hn : N ≤ n + 1 + d.leafCount
    · have h1 := hle (n + 1 + d.leafCount) hn
      have h2 := kbBall_sub_le_undecidedDivBall G hd_irr hd_nonk (n + 1)
      have h3 : ((kbBall kSchematic G (n + 1)).card : ℝ) ≤
          ((undecidedDivBall G d (n + 1 + d.leafCount)).card : ℝ) + (m : ℝ) := by
        exact_mod_cast (show (kbBall kSchematic G (n + 1)).card ≤
          (undecidedDivBall G d (n + 1 + d.leafCount)).card + m by omega)
      have hC_le : C ≤ max C 0 := le_max_left C 0
      have hexp1 : 1 ≤ Real.exp (β * ((n + 1 : ℕ) : ℝ)) :=
        Real.one_le_exp (mul_nonneg (lt_trans betaCritHstar_pos hβ_lo).le (Nat.cast_nonneg _))
      have hexp_add : Real.exp (β * ((n + 1 + d.leafCount : ℕ) : ℝ)) =
          Real.exp (β * (d.leafCount : ℝ)) * Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hmul_le : C * Real.exp (β * ((n + 1 + d.leafCount : ℕ) : ℝ)) ≤
          max C 0 * Real.exp (β * (d.leafCount : ℝ)) * Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by
        rw [hexp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (Real.exp_pos _).le
      calc
        ((kbBall kSchematic G (n + 1)).card : ℝ)
            ≤ C * Real.exp (β * ((n + 1 + d.leafCount : ℕ) : ℝ)) + (m : ℝ) := by linarith
        _ ≤ max C 0 * Real.exp (β * (d.leafCount : ℝ)) * Real.exp (β * ((n + 1 : ℕ) : ℝ)) +
              ((m : ℝ) + ((kbBall kSchematic G N).card : ℝ)) * Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by
            have hN_nn : (0 : ℝ) ≤ ((kbBall kSchematic G N).card : ℝ) := Nat.cast_nonneg _
            have : (m : ℝ) ≤ ((m : ℝ) + ((kbBall kSchematic G N).card : ℝ)) *
                Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by
              nlinarith
            linarith
        _ = C' * Real.exp (β * ((n + 1 : ℕ) : ℝ)) := by dsimp only [C']; ring
    · have hsub : kbBall kSchematic G (n + 1) ⊆ kbBall kSchematic G N := by
        intro t ht
        rcases mem_kbBall_iff.mp ht with ⟨hl, hi⟩
        exact mem_kbBall_iff.mpr ⟨by omega, hi⟩
      have hcard : ((kbBall kSchematic G (n + 1)).card : ℝ) ≤ ((kbBall kSchematic G N).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hexp1 : 1 ≤ Real.exp (β * ((n + 1 : ℕ) : ℝ)) :=
        Real.one_le_exp (mul_nonneg (lt_trans betaCritHstar_pos hβ_lo).le (Nat.cast_nonneg _))
      have hC'_ge : ((kbBall kSchematic G N).card : ℝ) ≤ C' := by
        dsimp only [C']
        have : 0 ≤ max C 0 * Real.exp (β * (d.leafCount : ℝ)) + (m : ℝ) := by positivity
        linarith
      nlinarith
  -- Now prove `Summable (kbZetaTerm G β')` using `hball_le`:
  let r : ℝ := Real.exp (-(β' - β))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => C' * r ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective Nat.succ_injective).mul_left C'
  have hfiber : ∀ n : ℕ,
      ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
        ENNReal.ofReal (kbZetaTerm G β' t.1) ≤
      ENNReal.ofReal (C' * r ^ (n + 1)) := by
    classical
    intro n
    have hfin : ((fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n}).Finite := by
      refine ((kbBall kSchematic G (n + 1)).finite_toSet.preimage
        (Subtype.val_injective.injOn)).subset fun t ht => ?_
      have hleaf : t.1.leafCount = n + 1 := by
        have hpos := t.1.leafCount_pos
        change t.1.leafCount - 1 = n at ht; omega
      exact mem_kbBall_iff.mpr ⟨hleaf.le, t.2⟩
    let S : Finset (KBIrredTerm G) := hfin.toFinset
    have hcard_le : S.card ≤ (kbBall kSchematic G (n + 1)).card := by
      have hsub : S.image Subtype.val ⊆ kbBall kSchematic G (n + 1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
        have hleaf : t.1.leafCount = n + 1 := by
          have hpos := t.1.leafCount_pos
          have hmem := hfin.mem_toFinset.mp ht
          change t.1.leafCount - 1 = n at hmem; omega
        exact mem_kbBall_iff.mpr ⟨hleaf.le, t.2⟩
      rw [← Finset.card_image_of_injective S Subtype.val_injective]
      exact Finset.card_le_card hsub
    have htsum_eq :
        ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
          ENNReal.ofReal (kbZetaTerm G β' t.1) =
        ∑ t ∈ S, ENNReal.ofReal (kbZetaTerm G β' t) := by
      rw [tsum_subtype ((fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n})
        (fun t => ENNReal.ofReal (kbZetaTerm G β' t))]
      rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Set.indicator_of_mem (hfin.mem_toFinset.mp ht)]
      · intro t ht
        have hnt : t ∉ (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n} :=
          fun h => ht (hfin.mem_toFinset.mpr h)
        rw [Set.indicator_of_notMem hnt]
    rw [htsum_eq]
    have hconst : ∀ t ∈ S,
        ENNReal.ofReal (kbZetaTerm G β' t) = ENNReal.ofReal (Real.exp (-β' * ((n + 1 : ℕ) : ℝ))) := by
      intro t ht
      have hleaf : t.1.leafCount = n + 1 := by
        have hpos := t.1.leafCount_pos
        have hmem := hfin.mem_toFinset.mp ht
        change t.1.leafCount - 1 = n at hmem; omega
      simp only [kbZetaTerm, hleaf]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (S.card : ℝ) ≤ C' * Real.exp (β * ((n + 1 : ℕ) : ℝ)) :=
      (Nat.cast_le.mpr hcard_le).trans (hball_le n)
    calc
      (S.card : ℝ) * Real.exp (-β' * ((n + 1 : ℕ) : ℝ))
          ≤ (C' * Real.exp (β * ((n + 1 : ℕ) : ℝ))) * Real.exp (-β' * ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C' * r ^ (n + 1) := by
            dsimp only [r]
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
            congr 2; ring
  have htsum_enn :
      ∑' t : KBIrredTerm G, ENNReal.ofReal (kbZetaTerm G β' t) ≤
        ENNReal.ofReal (∑' n : ℕ, C' * r ^ (n + 1)) := by
    rw [← ENNReal.tsum_fiberwise (fun t : KBIrredTerm G => ENNReal.ofReal (kbZetaTerm G β' t))
      (fun t => t.1.leafCount - 1)]
    calc
      ∑' n : ℕ, ∑' t : (fun t : KBIrredTerm G => t.1.leafCount - 1) ⁻¹' {n},
          ENNReal.ofReal (kbZetaTerm G β' t.1)
          ≤ ∑' n : ℕ, ENNReal.ofReal (C' * r ^ (n + 1)) := ENNReal.tsum_le_tsum hfiber
      _ = ENNReal.ofReal (∑' n : ℕ, C' * r ^ (n + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom).symm
  exact hnot_sum ((ENNReal.summable_toReal (lt_of_le_of_lt htsum_enn ENNReal.ofReal_lt_top).ne).congr fun t =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- For a fixed smaller cache and any fixed overshoot, arbitrarily large
search horizons admit any prescribed speedup factor. The larger cache has
a uniform compaction band on its covered balls, and its distilled rules
are bounded by the cache horizon. There is no lower growth assumption on
the semantic class count at the critical exponent. -/
theorem horizon_fixed_overshoot_speedup {m₁ : ℕ} (G₁ : FiniteEGraph m₁)
    {A F : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (k N : ℕ) :
    ∃ C ≥ N + k + 1, ∀ {m₂ : ℕ} (G₂ : FiniteEGraph m₂), MaxRuleWeight G₂ (C - k) →
      CoversHorizon G₂ (C - k) →
      (∀ j ≤ C - k, ((canonRepsLe G₂ j).card : ℝ) ≤ A * (cumClassCount j : ℝ)) →
      F * ((kbBall kSchematic G₂ C).card : ℝ) < ((kbBall kSchematic G₁ C).card : ℝ) := by
  classical
  let β := (betaCritHstar + betaKB G₁) / 2
  have hβ₁ : betaCritHstar < β := by
    dsimp [β]
    linarith [betaCritHstar_lt_betaKB G₁]
  have hβ₂ : β < betaKB G₁ := by
    dsimp [β]
    linarith [betaCritHstar_lt_betaKB G₁]
  let A' := A * Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ))
  obtain ⟨D, _, hD⟩ := kbBall_card_le_exp_of_fixed_overshoot betaCritHstar_pos.le hβ₁
    A' (by dsimp [A']; positivity) k
  obtain ⟨d, _, hgap⟩ := undecided_div_beats_bstar G₁
  obtain ⟨C, hC, hs⟩ := hgap β hβ₁ hβ₂ (F * D) (N + k + 1)
  refine ⟨C, hC, fun G₂ hmax hcover hcompact => ?_⟩
  have hband (j : ℕ) (hj : j ≤ C - k) :
      ((kbBall kSchematic G₂ j).card : ℝ) ≤ A' * Real.exp (betaCritHstar * j) := by
    have hle : ((kbBall kSchematic G₂ j).card : ℝ) ≤ ((canonRepsLe G₂ j).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (kbBall_subset_canonRepsLe_of_covers hcover hj)
    refine (hle.trans (hcompact j hj)).trans
      ((mul_le_mul_of_nonneg_left (cumClassCount_le_exp_betaCritHstar j) hA).trans_eq ?_)
    dsimp [A']
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hupper := hD (by omega : 1 ≤ C - k) hmax hband C (by omega)
  have hsubset : undecidedDivBall G₁ d C ⊆ kbBall kSchematic G₁ C := Finset.filter_subset _ _
  calc
    _ ≤ F * (D * Real.exp (β * C)) := mul_le_mul_of_nonneg_left hupper hF
    _ = (F * D) * Real.exp (β * C) := (mul_assoc _ _ _).symm
    _ < ((undecidedDivBall G₁ d C).card : ℝ) := hs
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsubset

/-- A fixed finite set of semantic merges can preserve a positive fraction
of the enumeration savings even at twice the larger coverage radius. The
smaller graph and its rule bound are fixed. The larger graph must identify
behaviorally equal terms on one finite ball, independently of its actual
coverage radius. -/
theorem horizon_twice_cache_positive_saving {m₁ : ℕ} (G₁ : FiniteEGraph m₁)
    {d₁ : ℕ} (hmax₁ : MaxRuleWeight G₁ d₁) :
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ N : ℕ, ∃ d₂ ≥ max N D,
      ∀ {m₂ : ℕ} (G₂ : FiniteEGraph m₂),
        (∀ t u, t.leafCount ≤ D → u.leafCount ≤ D → denoteTerm t = denoteTerm u →
          ∃ c, Represents G₂ t c ∧ Represents G₂ u c) →
        ((kbBall kSchematic G₂ (2 * d₂)).card : ℝ) ≤
          (1 - δ) * ((kbBall kSchematic G₁ (2 * d₂)).card : ℝ) := by
  classical
  obtain ⟨e, he_den, he_irr, he_unrep, he_nek, he_nonk⟩ := exists_unrepresented_id_gadget G₁
  let g := iterApp e 3 e
  let L := g.leafCount
  let D := max d₁ L
  let δ : ℝ := (12 : ℝ)⁻¹ ^ L
  have hL : L = 2 * (2 * e.leafCount) := by
    dsimp [L, g]
    rw [iterApp_leafCount]
    omega
  have hL₀ : 0 < L := g.leafCount_pos
  have hg_den : denoteTerm g = denoteTerm .identity := (iterApp_denote he_den 3 e).trans he_den
  have hg_irr : KBIrreducible kSchematic G₁ g :=
    kbIrreducible_iterApp he_irr he_unrep he_nonk he_irr 3
  have hg_unrep : ∀ c, ¬ Represents G₁ g c := by
    intro c hc
    change Represents G₁ (.app e (iterApp e 2 e)) c at hc
    cases hc with
    | app hf _ _ => exact he_unrep _ hf
  have hg_nonk : isKApp g = false := by
    change isKApp (.app e (iterApp e 2 e)) = false
    cases e <;> first | rfl | exact (he_nek rfl).elim
  have hidL : Term.identity.leafCount < L := by
    have he_pos := e.leafCount_pos
    have hthree : Term.identity.leafCount = 3 := rfl
    omega
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) hL₀.ne'
  refine ⟨D, δ, hδ, hδ_lt, fun N => ?_⟩
  let start := 2 * (N + D + 1)
  have hstart : 0 < (kbBall kSchematic G₁ start).card := by
    apply Finset.card_pos.mpr
    exact ⟨.s, mem_kbBall_iff.mpr ⟨by change 1 ≤ start; dsimp [start]; omega,
      kbIrreducible_leaf (x := .s) trivial⟩⟩
  obtain ⟨k, hk⟩ := exists_kbBall_stride_bound G₁ hL₀ hstart
  let d₂ := N + D + 1 + (k + 1) * (2 * e.leafCount)
  have hC : 2 * d₂ = start + (k + 1) * L := by rw [hL]; dsimp [d₂, start]; ring
  let prev := start + k * L
  have hCL : 2 * d₂ = prev + L := by rw [hC, Nat.succ_mul]; simp [prev, Nat.add_assoc]
  have hstep : ((kbBall kSchematic G₁ (2 * d₂)).card : ℝ) ≤
      (12 : ℝ) ^ L * ((kbBall kSchematic G₁ prev).card : ℝ) := by
    rw [hC]
    exact hk
  have hsave : δ * ((kbBall kSchematic G₁ (2 * d₂)).card : ℝ) ≤
      ((kbBall kSchematic G₁ prev).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep hδ.le
    have hcancel : δ * (12 : ℝ) ^ L = 1 := by
      dsimp [δ]
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  refine ⟨d₂, max_le (by dsimp [d₂]; omega) (by dsimp [d₂]; omega), fun G₂ hmerge => ?_⟩
  have hreducible {t u : Term} (ht : t.leafCount ≤ D) (hlt : termLt u t)
      (heq : denoteTerm t = denoteTerm u) : ¬ KBIrreducible kSchematic G₂ t := by
    intro hi
    have hu := (leafCount_le_of_termLe (Or.inl hlt)).trans ht
    obtain ⟨c, hc, huc⟩ := hmerge t u ht hu heq
    obtain ⟨v, hv, _, hmin⟩ := extractMin_exact G₂ ⟨u, huc⟩
    rw [eq_extractMin_of_kbIrreducible_represents hi hc] at hv
    cases hv
    rcases hmin u huc with h | heq'
    · exact (termLt_irrefl t) (termLt_trans h hlt)
    · exact (termLt_irrefl t) (heq' ▸ hlt)
  have hne_g : ¬ KBIrreducible kSchematic G₂ g :=
    hreducible (le_max_right _ _) (termLt_of_weight_lt (by simpa only [termWeight_eq_leafCount] using hidL)) hg_den
  have hmono : ∀ {t}, KBIrreducible kSchematic G₂ t → KBIrreducible kSchematic G₁ t := by
    intro t hi u hu
    rcases hu with h | h
    · exact hi u (Or.inl h)
    induction h with
    | root hh =>
      have hwt := hmax₁ _ ((distillLookup_eq_some_iff G₁).mp hh)
      exact hreducible (by rw [Term.leafCount_app]; exact hwt.trans (le_max_left _ _))
        (RewriteStep.distill_termLt (.root hh)) (KBStep.sound (KBStep.of_distill (R := kSchematic) (G := G₁) (.root hh))) hi
    | appL hh ih => exact ih fun _ hv => hi _ (KBStep.appL hv)
    | appR hh ih => exact ih fun _ hv => hi _ (KBStep.appR hv)
  let S₁ := kbBall kSchematic G₁ (2 * d₂)
  let S₂ := kbBall kSchematic G₂ (2 * d₂)
  have hsub : S₂ ⊆ S₁ := by
    intro t ht
    obtain ⟨hsize, hi⟩ := mem_kbBall_iff.mp ht
    exact mem_kbBall_iff.mpr ⟨hsize, hmono hi⟩
  have himage : ((kbBall kSchematic G₁ prev).image (Term.app g)) ⊆ S₁ \ S₂ := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hsize, hi⟩ := mem_kbBall_iff.mp hx
    refine Finset.mem_sdiff.mpr ⟨mem_kbBall_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Term.leafCount_app, hCL]
      exact add_le_add (by rfl) hsize |>.trans_eq (Nat.add_comm L prev)
    · exact kbIrreducible_iterApp hg_irr hg_unrep hg_nonk hi 1
    · intro hs
      exact hne_g (fun u hu => (mem_kbBall_iff.mp hs).2 _ (KBStep.appL hu))
  have hcard := Finset.card_le_card himage
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Term.app.inj h).2)] at hcard
  have hsum : ((kbBall kSchematic G₁ prev).card : ℝ) + S₂.card ≤ S₁.card := by
    exact_mod_cast (Nat.add_le_add_right hcard _).trans_eq (Finset.card_sdiff_add_card_eq_card hsub)
  change δ * (S₁.card : ℝ) ≤ _ at hsave
  change (S₂.card : ℝ) ≤ (1 - δ) * S₁.card
  rw [sub_mul, one_mul]
  linarith only [hsum, hsave]

end Hstar.EGraph
