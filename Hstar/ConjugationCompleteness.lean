module

public import Hstar.ObservationCompletion
public import Hstar.Semi.Separation
import Hstar.Pair.Reconstruction
import Hstar.Semi
import Hstar.Semi.Repair

/-!
# A reconstruction class: conjugation callbacks

The generated conjugation aggregate is already idempotent. Its outer V
therefore adds nothing: it equals SEMI. Every admissible conjugation is
bounded by that aggregate, yielding complete reconstruction for these
callbacks, including arbitrary nonlinear middle functions.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation

namespace Context

/-- Interpreting a program context as a map on the observational quotient. -/
def act : Context → Behavior → Behavior
  | .hole, x => x
  | .appLeft c t, x => Behavior.app (c.act x) (Behavior.ofCode t)
  | .appRight t c, x => Behavior.app (Behavior.ofCode t) (c.act x)

theorem act_ofCode (c : Context) (t : Code) :
    c.act (Behavior.ofCode t) = Behavior.ofCode (c.fill t) := by
  induction c with
  | hole => rfl
  | appLeft c t ih => exact congrArg (fun f => Behavior.app f (Behavior.ofCode t)) ih
  | appRight t c ih => exact congrArg (Behavior.app (Behavior.ofCode t)) ih

/-- Acting by a composite context is acting by its parts in turn. -/
theorem act_compose (c d : Context) (x : Behavior) :
    (c.compose d).act x = c.act (d.act x) := by
  induction c with
  | hole => rfl
  | appLeft c t ih => exact congrArg (fun f => Behavior.app f (Behavior.ofCode t)) ih
  | appRight t c ih => exact congrArg (Behavior.app (Behavior.ofCode t)) ih

theorem act_mono (c : Context) : Monotone c.act := by
  induction c with
  | hole => intro a b h; exact h
  | appLeft c t ih => intro a b h; exact Behavior.app_mono (ih h) le_rfl
  | appRight t c ih => intro a b h; exact Behavior.app_mono le_rfl (ih h)

end Context

namespace Behavior

/-- Finite unfolding suprema pass through arbitrary program contexts. -/
theorem fixed_context_le_iff_unfold (f z : Behavior) (c : Context) :
    c.act (fixed f) ≤ z ↔ ∀ n, c.act (unfold f n) ≤ z := by
  constructor
  · intro h n
    exact (c.act_mono (unfold_le_fixed f n)).trans h
  · induction f using Quotient.inductionOn with | h f
    induction z using Quotient.inductionOn with | h z
    change (∀ n, c.act (unfold (ofCode f) n) ≤ ofCode z) →
      c.act (fixed (ofCode f)) ≤ ofCode z
    intro h
    rw [fixed_ofCode, c.act_ofCode]
    change Less (c.fill (.fixed f)) z
    intro d hd
    have hd' : Converges ((d.compose c).fill (.fixed f)) := by
      simpa only [Context.fill_compose] using hd
    obtain ⟨n, hn⟩ := (fixed_context_iff f (d.compose c)).mp hd'
    have hb : Less (c.fill (.iterate f n)) z := by
      have hb := h n
      rw [unfold_ofCode, c.act_ofCode] at hb
      exact hb
    exact hb d (by simpa only [Context.fill_compose] using hn)

private theorem pairConjugate_fold_bound (p : PairData) (hp : GeneratedPair p)
    (f : Behavior) (ps : List PairData) (hps : ∀ q ∈ ps, GeneratedPair q) :
    pairConjugate p (app (pairFold ps) (app (Algebra.denote .pairConjugation) f)) ≤
      app semiStep f := by
  induction ps with
  | nil =>
    apply Algebra.le_of_app_le
    intro x
    change app (pairConjugate p (app (pairFold [])
      (app (Algebra.denote .pairConjugation) f))) x ≤ app (app semiStep f) x
    rw [pairConjugate, comp_apply, comp_apply, pairFold, bot_apply, bot_apply,
      admissible_strict hp.admissible]
    exact _root_.bot_le
  | cons q ps ih =>
    rw [pairFold, sup_app, pair_apply, pairConjugation_apply]
    change Algebra.comp p.1 (Algebra.comp (_ ⊔ _) p.2) ≤ _
    rw [conjugation_join hp.preservesJoin.1]
    apply sup_le
    · change pairConjugate p (pairConjugate q f) ≤ _
      rw [← pairConjugate_comp]
      exact (hp.comp (hps q (List.mem_cons_self))).conjugation_le f
    · exact ih (fun t ht => hps t (List.mem_cons_of_mem _ ht))

/-- Composition closure of the generators absorbs any further conjugation. -/
theorem GeneratedPair.conjugate_semiStep_le {p : PairData} (hp : GeneratedPair p)
    (f : Behavior) : pairConjugate p (app semiStep f) ≤ app semiStep f := by
  rcases p with ⟨r, sec⟩
  apply Algebra.le_of_app_le
  intro x
  conv_lhs => rw [semiStep_apply]
  induction r using Quotient.inductionOn with | h r
  induction sec using Quotient.inductionOn with | h sec
  induction f using Quotient.inductionOn with | h f
  induction x using Quotient.inductionOn with | h x
  let q := Code.app (.ofTerm .pairConjugation) f
  let sx := Code.app sec x
  let c : Context := .appRight r (.appLeft (.appLeft .hole q) sx)
  have hq : ofCode q = app (Algebra.denote .pairConjugation) (ofCode f) := by
    change app (ofCode (.ofTerm .pairConjugation)) (ofCode f) = _
    rw [← denote_eq]
  change app (pairConjugate (ofCode r, ofCode sec)
    (app generatedPairs (app (Algebra.denote .pairConjugation) (ofCode f)))) (ofCode x) ≤
      app (app semiStep (ofCode f)) (ofCode x)
  rw [← hq]
  rw [pairConjugate, comp_apply, comp_apply]
  change c.act (fixed (Algebra.denote .pairStep)) ≤
    app (app semiStep (ofCode f)) (ofCode x)
  apply (fixed_context_le_iff_unfold _ _ c).mpr
  intro n
  rw [unfold_pairStep]
  have hb := pairConjugate_fold_bound (ofCode r, ofCode sec) hp (ofCode f)
    (pairApproximants n) (pairApproximants_generated n)
  change app (ofCode r) (app (app (pairFold (pairApproximants n)) (ofCode q))
    (app (ofCode sec) (ofCode x))) ≤ _
  rw [hq]
  have hx := app_mono hb (le_refl (ofCode x))
  rw [pairConjugate, comp_apply, comp_apply] at hx
  exact hx

theorem semiStep_idempotent (f : Behavior) :
    app semiStep (app semiStep f) = app semiStep f := by
  apply le_antisymm
  · apply (semiStep_le_iff _ _).mpr
    intro p hp
    exact hp.conjugate_semiStep_le f
  · have hi : GeneratedPair ((Algebra.denote .identity : Behavior), Algebra.denote .identity) := by
      apply GeneratedPair.seed
      simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons]
      exact Or.inl trivial
    have hb := hi.conjugation_le (app semiStep f)
    simpa only [Algebra.identity_comp, Algebra.comp_identity] using hb

theorem semiStep_extensive (f : Behavior) : f ≤ app semiStep f := by
  have hi : GeneratedPair ((Algebra.denote .identity : Behavior), Algebra.denote .identity) := by
    apply GeneratedPair.seed
    simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons]
    exact Or.inl trivial
  simpa only [Algebra.identity_comp, Algebra.comp_identity] using hi.conjugation_le f

theorem semiStep_eq_semiCandidate : semiStep = semiCandidate := by
  apply ext
  intro f
  apply le_antisymm
  · exact (app_mono le_rfl (semiCandidate_extensive f)).trans (map_closure_le semiStep f)
  · exact closure_le semiStep (semiStep_extensive f) (semiStep_idempotent f).le

/-- Every admissible pair's conjugation is covered by old generated conjugations. -/
theorem admissible_conjugation_le_semiStep {r s : Behavior} (h : Algebra.Admissible r s)
    (f : Behavior) : Algebra.comp r (Algebra.comp f s) ≤ app semiStep f := by
  rw [semiStep_eq_semiCandidate]
  by_cases hb : f = ⊥
  · subst f
    rw [semiCandidate_bot]
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.comp r (Algebra.comp (⊥ : Behavior) s)) x ≤ app (⊥ : Behavior) x
    rw [comp_apply, comp_apply, bot_apply, bot_apply, admissible_strict h]
  · by_cases hf : f ≤ Algebra.denote .identity
    · rw [semiCandidate_eq_identity_of_le hb hf]
      have hh : Algebra.comp r (Algebra.comp (Algebra.denote .identity) s) ≤
          Algebra.denote .identity := by
        rw [Algebra.identity_comp]
        exact h
      exact (Algebra.comp_mono le_rfl (Algebra.comp_mono hf le_rfl)).trans hh
    · rw [semiCandidate_raise hf]
      exact _root_.le_top

private theorem traces_app_code (b : Behavior) (x : Code) (args : List Code) :
    args ∈ (app b (ofCode x)).traces ↔ x :: args ∈ b.traces := by
  induction b using Quotient.inductionOn with | h b
  change Probe (.app b x) args ↔ Probe b (x :: args)
  exact probe_app b x args

theorem generatedPairs_callback_trace_iff (f : Behavior) (args : List Code) :
    args ∈ (app generatedPairs f).traces ↔
      ∃ p : PairData, GeneratedPair p ∧ args ∈ (app (app f p.1) p.2).traces := by
  induction f using Quotient.inductionOn with | h f
  change args ∈ (app generatedPairs (ofCode f)).traces ↔
    ∃ p : PairData, GeneratedPair p ∧ args ∈ (app (app (ofCode f) p.1) p.2).traces
  rw [traces_app_code, generatedPairs_trace_iff]
  apply exists_congr
  intro p
  rw [← traces_app_code, pair_apply]

theorem semiStep_trace_iff (f : Behavior) (args : List Code) :
    args ∈ (app semiStep f).traces ↔
      ∃ p : PairData, GeneratedPair p ∧ args ∈ (pairConjugate p f).traces := by
  rw [semiStep_apply, generatedPairs_callback_trace_iff]
  simp only [pairConjugation_apply, pairConjugate]

/-- A complete successful-observation reconstruction class, for arbitrary F. -/
theorem admissible_conjugation_probe_cover {r s : Behavior}
    (h : Algebra.Admissible r s) (f : Behavior) (args : List Code)
    (ha : args ∈ (Algebra.comp r (Algebra.comp f s)).traces) :
    ∃ p : PairData, GeneratedPair p ∧ args ∈ (pairConjugate p f).traces :=
  (semiStep_trace_iff f args).mp
    ((traces_le_iff _ _).mpr (admissible_conjugation_le_semiStep h f) ha)

end Behavior

/-- The specified supremum of all admissible conjugations is finite SKJ-definable. -/
theorem Completion.conjugation_sup_eq_semi (f : Behavior) :
    sSup {c : Completion | ∃ r s : Behavior, Algebra.Admissible r s ∧
      c = Completion.embed (Algebra.comp r (Algebra.comp f s))} =
    Completion.embed (Behavior.app Behavior.semiCandidate f) := by
  apply le_antisymm
  · apply sSup_le
    rintro c ⟨r, sec, hadm, rfl⟩
    apply (Completion.embed_le_iff _ _).mpr
    rw [← Behavior.semiStep_eq_semiCandidate]
    exact Behavior.admissible_conjugation_le_semiStep hadm f
  · intro args ha
    change args ∈ (Behavior.app Behavior.semiCandidate f).traces at ha
    have ht : args ∈ (Behavior.app Behavior.semiStep f).traces := by
      simpa only [Behavior.semiStep_eq_semiCandidate] using ha
    obtain ⟨p, hp, hobs⟩ := (Behavior.semiStep_trace_iff f args).mp ht
    exact ⟨Completion.embed (Behavior.pairConjugate p f),
      ⟨p.1, p.2, hp.admissible, rfl⟩, hobs⟩

end Hstar.Observation
