module

public import Hstar.Angelic.EGraphQuotient
public import Hstar.Diffusion.NoisyRounds
public import Hstar.Markov.AdaptiveRefresh
public import Hstar.Diffusion.PragmaticListener
public import Hstar.Markov.AngelicHybrid
public import Hstar.Markov.ParallelTempering
import Hstar.Diffusion.AngelicTempering
import Mathlib.Algebra.BigOperators.Field

/-!
# A finite active inference step

A pooled question gives a noisy binary likelihood. After either answer we
tilt to the posterior and mix local refresh with a proposal proportional
to one plus cached rollout success. The additive floor makes the global
jump bound independent of the search oracle and cache contents.
-/

@[expose] public section

namespace Hstar.Diffusion.ActiveAgent

open Observation Behavior Angelic NoisyProbeDesign ParallelTempering Refresh

variable {α H : Type*} [Fintype α] [Nonempty α] [Fintype H] {n : ℕ}

/-- Posterior relative to the reference chain, up to normalization. -/
noncomputable def loss (Q : ReversibleChain H) (π L : H → ℝ) (i : H) : ℝ :=
  -Real.log (π i * L i / Q.mass i)

theorem posterior_mass (Q : ReversibleChain H) (beh : H → Behavior) (π : H → ℝ)
    (hπ : ∀ i, 0 < π i) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (cs : List Term) (y : Bool) (i : H) :
    (Q.tilt (loss Q π (likelihood beh ε cs y))).mass i =
      posterior beh π ε (1 - ε) (probePool cs) y i := by
  let L := likelihood beh ε cs y
  have he (j : H) : Q.mass j * Real.exp (-loss Q π L j) = π j * L j := by
    rw [loss, neg_neg, Real.exp_log (div_pos (mul_pos (hπ j)
      (likelihood_mem beh h0 h1 cs j y)) (Q.mass_pos j)), mul_div_cancel₀ _ (Q.mass_pos j).ne']
  change Q.mass i * Real.exp (-loss Q π L i) /
    (∑ j, Q.mass j * Real.exp (-loss Q π L j)) = _
  simp_rw [he]
  rfl

/-- Normalized proposal with a unit floor. -/
noncomputable def proposal (v : α → ℝ) (x : α) : ℝ :=
  (1 + v x) / ∑ z, (1 + v z)

theorem proposal_spec (v : α → ℝ) (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x, 0 < proposal v x) ∧ (∑ x, proposal v x = 1) ∧
    ∀ (T : ReversibleChain α) x, T.mass x ≤ (2 * Fintype.card α) * proposal v x := by
  have h (x) : 0 < 1 + v x := by linarith [(hv x).1]
  have hz := Finset.sum_pos (s := Finset.univ) (fun x _ => h x) Finset.univ_nonempty
  refine ⟨fun x => div_pos (h x) hz, ?_, fun T x => ?_⟩
  · unfold proposal
    rw [← Finset.sum_div, div_self hz.ne']
  · have ht := Finset.single_le_sum (f := T.mass) (fun z _ => (T.mass_pos z).le)
      (Finset.mem_univ x)
    rw [T.mass_sum] at ht
    apply ht.trans
    rw [proposal, ← mul_div_assoc, le_div_iff₀ hz, one_mul]
    calc
      _ ≤ ∑ _ : α, (2 : ℝ) := Finset.sum_le_sum fun z _ => by linarith [(hv z).2]
      _ = 2 * Fintype.card α := by simp [mul_comm]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [(hv x).1])

/-- Inputs held fixed during one transition. Index zero is the cold replica. -/
structure Schedule (n : ℕ) where
  temp : Fin (n + 1) → ℝ
  cold : temp 0 = 1
  ratio : ℝ
  positive : 0 < ratio
  jump : ℝ
  lower : 0 < jump
  upper : jump ≤ 1

theorem Schedule.refresh (s : Schedule n) :
    adaptiveRate s.ratio ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(adaptiveRate_mem s.positive).1, (adaptiveRate_mem s.positive).2.trans (by norm_num)⟩

/-- The joint sampler preserves the tempered law. Its cold marginal is
the posterior and the cold update before exchange dominates a fixed
positive fraction of that posterior, from every incoming edge. -/
def Rejuvenates (G : GrammarWeights) (read : α ↪ Term) (q : α → H)
    (hq : Function.Surjective q) (sched : Schedule n) (cost post : H → ℝ)
    (v : α → ℝ) (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1) : Prop :=
  let T := fun i => (G.leafWalk read).tilt ((sched.temp i • cost) ∘ q)
  let p := proposal v
  let hp := (proposal_spec v hv).1
  let hs := (proposal_spec v hv).2.1
  let localK := fun i => (T i).nonBacktrackingRefreshKernel q hq (adaptiveRate sched.ratio)
    sched.refresh.1.le sched.refresh.2.le
  let globalK := fun i =>
    ((T i).skewEdge.independenceMH ((T i).symmEdgeProposal p)
      ((T i).symmEdgeProposal_pos hp) ((T i).symmEdgeProposal_sum hs)
      ((T i).symmEdgeProposal_rev p)).kernel
  let mix := fun i => (localK i).mix (globalK i) sched.jump sched.lower.le sched.upper
  let R := fun i => (T i).edgeLift
  let J := withPhase (joint R)
  let K := sampler R (fun _ => ⟨Subtype.val, Subtype.val_injective⟩) mix
  K.IsStationary J.mass ∧
    (∀ b, ReversibleChain.sumFiber
      (fun x => q ((T 0).edgeTarget (x.2 0))) J.mass b = post b) ∧
    ∀ e b, (sched.jump / (2 * Fintype.card α)) * post b ≤
      ReversibleChain.sumFiber (q ∘ (T 0).edgeTarget) ((mix 0).step e) b

theorem rejuvenate (G : GrammarWeights) (read : α ↪ Term) (q : α → H)
    (hq : Function.Surjective q) (sched : Schedule n) (cost post : H → ℝ)
    (hm : ∀ b, (((G.leafWalk read).quotient q hq).tilt cost).mass b = post b)
    (v : α → ℝ) (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1) :
    Rejuvenates G read q hq sched cost post v hv := by
  obtain ⟨hp, hs, hb⟩ := proposal_spec v hv
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha := G.angelicUnifiedSampler read q hq cost sched.temp sched.refresh.1 sched.refresh.2
    sched.lower.le sched.upper (fun _ => proposal v) (fun _ => hp) (fun _ => hs)
    (fun _ => 2 * Fintype.card α) (fun _ => by positivity) (fun _ => hb _)
  have he (b) : (((G.leafWalk read).quotient q hq).tilt (sched.temp 0 • cost)).mass b =
      post b := by rw [sched.cold, one_smul, hm]
  refine ⟨ha.1, fun b => ((ha.2.2 0).1 b).trans (he b), fun e b => ?_⟩
  rw [← he b]
  exact (ha.2.2 0).2.2.1 e b

/-- A sound relation and a table of certified bottom heads. -/
structure Memory where
  rel : Code → Code → Prop
  table : Set Code
  sound : ∀ x y, rel x y → ofCode x = ofCode y
  bottom : ∀ x ∈ table, ofCode x = ⊥

def Memory.Extends (new old : Memory) : Prop :=
  (∀ x y, old.rel x y → new.rel x y) ∧ old.table ⊆ new.table

/-- Choices that may depend on the current posterior and observed answer.
The schedule is fixed during the resulting transition. -/
structure Controller (H : Type*) (n : ℕ) where
  oracle : Oracle Config
  support : oracle.FullSupport
  fuel : ℕ
  probes : ℕ
  schedule : (H → ℝ) → List Term → Bool → Schedule n
  learn : Memory → List Term → Bool → Memory
  grows : ∀ m cs y, (learn m cs y).Extends m

/-- Roll out the current question on each syntactic representative.
The oracle need not be calibrated to the observation likelihood. -/
noncomputable def score (ctl : Controller H n) (m : Memory) (cs : List Term) (t : Term) : ℝ :=
  success (memoStep headStep (classCache m.rel m.table)) ctl.oracle ctl.fuel
    (.ofTerm (.app (probePool cs) t), List.replicate ctl.probes .top)

def Law (π : H → ℝ) : Prop := (∀ i, 0 < π i) ∧ ∑ i, π i = 1

/-- Bayes conditioning is the scaled listener with log prior multipliers. -/
theorem listener (beh : H → Behavior) (ε : ℝ) (cs : List Term) (π : H → ℝ)
    (hπ : Law π) (y : Bool) :
    posterior beh π ε (1 - ε) (probePool cs) y =
      fun i => PragmaticScaling.scaledListener (fun j z => likelihood beh ε cs z j)
        (fun j => Real.log (π j)) i y := by
  funext i
  simp only [PragmaticScaling.scaledListener, Real.exp_log (hπ.1 _), likelihood,
    posterior, marginalLik, mul_comm]

/-- One experiment, including both possible posterior transitions. -/
def Experiment (G : GrammarWeights) (read : α ↪ Term) (q : α → H)
    (hq : Function.Surjective q) (beh : H → Behavior) (ε : ℝ) (ctl : Controller H n)
    (π : H → ℝ) (m : Memory) (cs : List Term) : Prop :=
  let post := posterior beh π ε (1 - ε) (probePool cs)
  let prob := marginalLik beh π ε (1 - ε) (probePool cs)
  shannonEnt π - (prob true * shannonEnt (post true) + prob false * shannonEnt (post false)) =
    binaryMI ε (1 - ε) (acceptMass beh π (probePool cs)) ∧
  ∀ y, let next := ctl.learn m cs y
       let v := fun x => score ctl next cs (read x)
       Law (post y) ∧
       (post y = fun i => PragmaticScaling.scaledListener (fun j z => likelihood beh ε cs z j)
         (fun j => Real.log (π j)) i y) ∧
       next.Extends m ∧ (∀ x, score ctl m cs (read x) ≤ v x) ∧
       Rejuvenates G read q hq (ctl.schedule π cs y)
         (loss ((G.leafWalk read).quotient q hq) π (likelihood beh ε cs y))
         (post y) v (fun _ => success_bounds _ _ _ _)

variable (G : GrammarWeights) (read : α ↪ Term) (q : α → H)
    (hq : Function.Surjective q) (beh : H → Behavior) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1 / 2) (ctl : Controller H n)

include h0 h1 in
theorem experiment {π : H → ℝ} (hπ : Law π) (m : Memory) (cs : List Term) :
    Experiment G read q hq beh ε ctl π m cs := by
  refine ⟨(expectedEntropyReduction_eq_binaryMI beh hπ.1 hπ.2 h0 (by linarith)
    (by linarith) (by linarith) (probePool cs)).1, fun y => ?_⟩
  let next := ctl.learn m cs y
  have hg := ctl.grows m cs y
  have hm := posterior_mass ((G.leafWalk read).quotient q hq) beh π hπ.1 h0 h1 cs y
  refine ⟨?_, listener beh ε cs π hπ y, hg, fun x => ?_, rejuvenate G read q hq _ _ _ hm _ _⟩
  · unfold Law
    simp_rw [← hm]
    exact ⟨ReversibleChain.mass_pos _, ReversibleChain.mass_sum _⟩
  · exact classCache_growth hg.1 hg.2 next.sound next.bottom ctl.support _ _

variable [DecidableEq H]

/-- Transcript recursion supplies the updated distribution and memory
to both continuations of every experiment. -/
def Runs (G : GrammarWeights) (read : α ↪ Term) (q : α → H)
    (hq : Function.Surjective q) (beh : H → Behavior) (ε : ℝ) (ctl : Controller H n)
    {k : ℕ} (p : Policy H k) (π : H → ℝ) (m : Memory) : Prop :=
  match p with
  | .guess _ => Law π
  | .ask cs a b =>
    Experiment G read q hq beh ε ctl π m cs ∧
    Runs G read q hq beh ε ctl a (posterior beh π ε (1 - ε) (probePool cs) true)
      (ctl.learn m cs true) ∧
    Runs G read q hq beh ε ctl b (posterior beh π ε (1 - ε) (probePool cs) false)
      (ctl.learn m cs false)

omit [DecidableEq H] in
include h0 h1 in
theorem runs {k : ℕ} (p : Policy H k) {π : H → ℝ} (hπ : Law π) (m : Memory) :
    Runs G read q hq beh ε ctl p π m := by
  induction p generalizing π m with
  | guess => exact hπ
  | ask cs a b ha hb =>
    have he := experiment G read q hq beh h0 h1 ctl hπ m cs
    exact ⟨he, ha (he.2 true).1 _, hb (he.2 false).1 _⟩

variable [Nonempty H] (test : H → Term) (sel : ∀ i j, lhsAccepts (test i) (beh j) ↔ i = j)

omit [Nonempty H] [DecidableEq H] in
include sel in
theorem balanced_pool (π : H → ℝ) (half : Finset H) (hs : ∑ i ∈ half, π i = 1 / 2) :
    acceptMass beh π (probePool (half.toList.map test)) = 1 / 2 := by
  classical
  rw [acceptMass_probePool, ← hs]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp [sel]

include sel h0 h1 in
private theorem continuation (cs : List Term) (y : Bool) {δ : ℝ} (hd : 0 < δ)
    (k : ℕ) (hk : 2 * Real.log (Fintype.card H) - Real.log (δ / 2) ≤
      -(k : ℝ) * Real.log (NoisyProbeDesign.rate ε)) :
    ∃ p : Policy H k, p.Uses test ∧ ∀ i, likelihood beh ε cs y i * p.err beh ε i ≤ δ / 2 := by
  let L := likelihood beh ε cs y
  have hl (i) : 0 < L i := likelihood_mem beh h0 h1 cs i y
  have hu (i) : L i ≤ 1 := by
    unfold L likelihood channelLik
    split_ifs <;> linarith
  exact weighted_rounds beh test sel h0 h1 (half_pos hd) L (fun i => (hl i).le) hu k hk

include sel h0 h1 in
/-- Start with a balanced pool if a half-mass subset is available.
Both noisy continuations admit pooled policies with logarithmic depth.
Every node preserves the exact joint law for its updated target, with
a uniform cold jump bound. Passive individual tests require linear depth. -/
theorem activeAgent {π : H → ℝ} (hπ : Law π) (m : Memory)
    (half : Finset H) (hs : ∑ i ∈ half, π i = 1 / 2)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 2)
    (k : ℕ) (hk : 2 * Real.log (Fintype.card H) - Real.log (δ / 2) ≤
      -(k : ℝ) * Real.log (NoisyProbeDesign.rate ε)) :
    let cs := half.toList.map test
    let post := posterior beh π ε (1 - ε) (probePool cs)
    let prob := marginalLik beh π ε (1 - ε) (probePool cs)
    acceptMass beh π (probePool cs) = 1 / 2 ∧
    shannonEnt π - (prob true * shannonEnt (post true) + prob false * shannonEnt (post false)) =
      binaryMI ε (1 - ε) (1 / 2) ∧
    (∃ a b : Policy H k, let p := Policy.ask cs a b
      p.Uses test ∧ Runs G read q hq beh ε ctl p π m ∧ ∀ i, p.err beh ε i ≤ δ) ∧
    ∀ (r : ℕ) (p : Policy H r) (xs : List H), p.Passive test xs →
      (∀ i, p.err beh ε i ≤ δ) → Fintype.card H ≤ r + 1 := by
  intro cs post prob
  have hb := balanced_pool beh test sel π half hs
  refine ⟨hb, (experiment G read q hq beh h0 h1 ctl hπ m cs).1.trans (congrArg _ hb), ?_,
    fun _ p xs hp he => passive_rounds beh test sel h0 h1 p xs hp fun i => (he i).trans_lt hd'⟩
  obtain ⟨a, ha, ea⟩ := continuation beh h0 h1 test sel cs true hd k hk
  obtain ⟨b, hb', eb⟩ := continuation beh h0 h1 test sel cs false hd k hk
  refine ⟨a, b, ⟨?_, ha, hb'⟩, runs G read q hq beh h0 h1 ctl _ hπ m, fun i => ?_⟩
  · intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨j, rfl⟩
  · exact (add_le_add (ea i) (eb i)).trans (by linarith)

end Hstar.Diffusion.ActiveAgent
