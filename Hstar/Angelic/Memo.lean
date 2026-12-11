module

public import Hstar.Angelic.Head
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Hstar.Angelic.Complexity
import Mathlib.Tactic.Positivity.Finset

/-!
# Certified rejection and shared memoization

A deterministic rejection certifies a dead configuration for the current
observation. A cache can mask such successors at a join. If one successor
survives, its conditional probability becomes one.
-/

@[expose] public section

namespace Hstar.Angelic

variable {σ : Type*}

/-- A finite certificate of rejection through forced steps only. -/
inductive Refutes (step : σ → Step σ) : σ → Nat → Prop where
  | reject {x : σ} (h : step x = .reject) : Refutes step x 1
  | forced {x y : σ} {n : Nat} (h : step x = .forced y) (tail : Refutes step y n) :
      Refutes step x (n + 1)

theorem Refutes.success_eq_zero {step : σ → Step σ} {x : σ} {cost : Nat}
    (h : Refutes step x cost) (q : Oracle σ) (fuel : Nat) : success step q fuel x = 0 := by
  induction h generalizing fuel with
  | reject h => cases fuel <;> simp [success, h]
  | forced h _ ih => cases fuel <;> simp [success, h, ih]

/-- Mask cached successors of a choice. A single live child becomes a forced
step, including when the original oracle assigned all mass to its sibling. -/
def memoStep (step : σ → Step σ) (cached : σ → Bool) (x : σ) : Step σ :=
  match step x with
  | .branch l r =>
    match cached l, cached r with
    | true, true => .reject
    | true, false => .forced r
    | false, true => .forced l
    | false, false => .branch l r
  | other => other

/-- A cache of zero-success configurations preserves positive success by
every deadline under a full-support oracle. -/
theorem memo_success_pos_iff (step : σ → Step σ) (q : Oracle σ) (hq : q.FullSupport)
    (cached : σ → Bool) (sound : ∀ x, cached x = true → ∀ n, success step q n x = 0)
    (fuel : Nat) (x : σ) :
    0 < success (memoStep step cached) q fuel x ↔ 0 < success step q fuel x := by
  have branch_pos {a b : ℝ} {x : σ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 < q.left x * a + (1 - q.left x) * b ↔ 0 < a ∨ 0 < b := by
    constructor
    · intro h
      by_contra! hn
      have hzero : a = 0 ∧ b = 0 := ⟨le_antisymm hn.1 ha, le_antisymm hn.2 hb⟩
      simp [hzero.1, hzero.2] at h
    · rintro (ha' | hb')
      · exact add_pos_of_pos_of_nonneg (mul_pos (hq x).1 ha')
          (mul_nonneg (sub_nonneg.mpr (q.le_one _)) hb)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (q.nonneg _) ha)
          (mul_pos (sub_pos.mpr (hq x).2) hb')
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih =>
    cases hs : step x with
    | accept => simp [success, memoStep, hs]
    | reject => simp [success, memoStep, hs]
    | forced y => simpa [success, memoStep, hs] using ih y
    | branch l r =>
      simp only [success, hs]
      rw [branch_pos (success_bounds step q n l).1 (success_bounds step q n r).1]
      cases hl : cached l <;> cases hr : cached r
      · simp only [memoStep, hs, hl, hr,
          branch_pos (success_bounds (memoStep step cached) q n l).1
            (success_bounds (memoStep step cached) q n r).1, ih l, ih r]
      · simp [memoStep, hs, hl, hr, sound r hr n, ih l]
      · simp [memoStep, hs, hl, hr, sound l hl n, ih r]
      · simp [memoStep, hs, hl, hr, sound l hl n, sound r hr n]

section Shared

open Observation

/-- A reducible bottom branch shared by all levels of the example. -/
def sharedBottom : Code := .app .ident .bot

/-- The unfolding of the directed acyclic graph with a TOP leaf, one shared
bottom branch, and `d` join nodes. At each join the right edge points to
the preceding level. -/
def sharedJoins : Nat → Code
  | 0 => .top
  | d + 1 => Code.join sharedBottom (sharedJoins d)

theorem sharedBottom_refutes (args : List Code) :
    Refutes headStep (sharedBottom, args) 3 :=
  .forced rfl (.forced rfl (.reject rfl))

theorem sharedBottom_bottom : Behavior.ofCode sharedBottom = ⊥ := by
  apply Behavior.sound
  apply (equiv_bot_iff _).mpr
  rintro ⟨probes, h⟩
  obtain ⟨fuel, hw⟩ := h.bounded
  let q : Oracle Config := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩
  have hp := (success_pos_iff_within q (fun _ => by constructor <;> norm_num [q]) fuel
    (sharedBottom, List.replicate probes .top)).mpr ⟨fuel, le_rfl, hw⟩
  rw [(sharedBottom_refutes _).success_eq_zero] at hp
  exact (lt_irrefl 0) hp

/-- Every join uses an independent fair choice in a memoryless trial. -/
noncomputable def fairOracle : Oracle Config :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩

private theorem shared_success_succ (d fuel : Nat) :
    success headStep fairOracle (fuel + 3) (sharedJoins (d + 1), []) =
      (1 / 2 : ℝ) * success headStep fairOracle fuel (sharedJoins d, []) := by
  change 1 / 2 * success headStep fairOracle fuel (sharedBottom, []) +
    (1 - 1 / 2) * success headStep fairOracle fuel (sharedJoins d, []) = _
  rw [(sharedBottom_refutes []).success_eq_zero]
  norm_num

/-- The all-right path is the only winning path. Its exact cost is
`3*d + 1` inspections and it has probability `2^(-d)`. -/
theorem shared_success (d fuel : Nat) :
    success headStep fairOracle fuel (sharedJoins d, []) =
      if 3 * d + 1 ≤ fuel then (1 / 2 : ℝ) ^ d else 0 := by
  induction d generalizing fuel with
  | zero => cases fuel <;> simp [success, sharedJoins, headStep]
  | succ d ih =>
    match fuel with
    | 0 | 1 => norm_num [success, sharedJoins, Code.join, headStep]
    | 2 =>
      have hl : ¬ (3 * (d + 1) + 1 ≤ 2) := by omega
      simp [success, sharedJoins, Code.join, headStep, hl]
    | fuel + 3 =>
      rw [shared_success_succ, ih]
      simp only [show (3 * (d + 1) + 1 ≤ fuel + 3) ↔ (3 * d + 1 ≤ fuel) by omega]
      split <;> simp [pow_succ']

/-- The unique cache entry used by the example. Its key is the shared head
with the empty argument stack. -/
def sharedCache (x : Config) : Bool := decide (x = (sharedBottom, []))

theorem sharedCache_sound (q : Oracle Config) (x : Config)
    (h : sharedCache x = true) (n : Nat) : success headStep q n x = 0 := by
  have hx : x = (sharedBottom, []) := of_decide_eq_true h
  rw [hx, (sharedBottom_refutes []).success_eq_zero]

private theorem not_sharedBottom (d : Nat) : sharedJoins d ≠ sharedBottom := by
  cases d <;> simp [sharedJoins, sharedBottom, Code.join]

/-- Once the single rejection certificate is cached, every join is forced
right; all oracle parameters disappear from the success probability. -/
theorem shared_memo_success (q : Oracle Config) (d : Nat) :
    success (memoStep headStep sharedCache) q (3 * d + 1) (sharedJoins d, []) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 3 * (d + 1) + 1 = (3 * d + 1) + 3 by omega]
    have hr : sharedCache (sharedJoins d, []) = false := by
      simp [sharedCache, not_sharedBottom]
    change success (memoStep headStep sharedCache) q ((3 * d + 1) + 1)
      (.j, [sharedBottom, sharedJoins d]) = 1
    have hs : memoStep headStep sharedCache (.j, [sharedBottom, sharedJoins d]) =
        .forced (sharedJoins d, []) := by
      simp only [memoStep, headStep, show sharedCache (sharedBottom, []) = true from rfl, hr]
    rw [success, hs]
    exact ih

/-- Independent memoryless attempts at any sufficient cutoff have mean
count exactly `2^d`. -/
theorem shared_tree_attempts (d fuel : Nat) (hf : 3 * d + 1 ≤ fuel) :
    (∑' n : Nat, (1 - success headStep fairOracle fuel (sharedJoins d, [])) ^ n) = 2 ^ d := by
  rw [expectedAttempts_eq_inv _ (success_bounds _ _ _ _).2, shared_success, ite_eq_left hf,
    ← inv_pow]
  · norm_num
  · rw [shared_success, ite_eq_left hf]
    positivity

/-- A bounded trial's result. A rejection remembers the last branch entry;
a timeout supplies no rejection certificate. -/
inductive TrialResult (σ : Type*) where
  | timeout
  | accepted
  | rejected (anchor : σ)

/-- A deterministic realization of the head machine by a supplied stream.
On rejection, return the last chosen successor, whose intervening steps
were forced. The branch decisions are indexed by remaining fuel. -/
def trialResult (step : σ → Step σ) (choose : Nat → Bool) :
    Nat → σ → σ → TrialResult σ
  | 0, _, _ => .timeout
  | n + 1, x, anchor =>
    match step x with
    | .accept => .accepted
    | .reject => .rejected anchor
    | .forced y => trialResult step choose n y anchor
    | .branch l r => if choose n then trialResult step choose n r r
        else trialResult step choose n l l

/-- At cutoff `3*d+3`, every cold rollout either accepts or identifies
the one shared bottom key. The trailing forced rejection supplies a
certificate for that key. -/
theorem sharedTrial_outcome (choose : Nat → Bool) (d spare : Nat) (anchor : Config) :
    trialResult headStep choose (3 * d + (spare + 3)) (sharedJoins d, []) anchor =
      .accepted ∨
    trialResult headStep choose (3 * d + (spare + 3)) (sharedJoins d, []) anchor =
      .rejected (sharedBottom, []) := by
  induction d generalizing anchor with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rw [show 3 * (d + 1) + (spare + 3) = (3 * d + (spare + 3)) + 3 by omega]
    change (if choose (3 * d + (spare + 3)) then _ else TrialResult.rejected (sharedBottom, [])) =
        TrialResult.accepted ∨
      (if choose (3 * d + (spare + 3)) then _ else TrialResult.rejected (sharedBottom, [])) =
        TrialResult.rejected (sharedBottom, [])
    split <;> simp_all

/-- Starting with an empty cache, the first sufficient trial either wins
or learns exactly the key needed for a probability-one retry. At most
`6*d+4` head inspections are reserved over the two trials, including the
first rejection. -/
theorem shared_memo_two_trials (choose : Nat → Bool) (q : Oracle Config) (d : Nat) :
    trialResult headStep choose (3 * d + 3) (sharedJoins d, []) (sharedJoins d, []) = .accepted ∨
    (trialResult headStep choose (3 * d + 3) (sharedJoins d, []) (sharedJoins d, []) =
        .rejected (sharedBottom, []) ∧
      Refutes headStep (sharedBottom, []) 3 ∧
      success (memoStep headStep sharedCache) q (3 * d + 1) (sharedJoins d, []) = 1) := by
  rcases sharedTrial_outcome choose d 0 (sharedJoins d, []) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, sharedBottom_refutes [], shared_memo_success q d⟩

end Shared
end Hstar.Angelic
