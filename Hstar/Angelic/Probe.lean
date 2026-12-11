module

public import Hstar.Angelic.Runtime
public import Hstar.Angelic.Committor
public import Hstar.Solvability

/-!
# Supplying observation arguments on demand

The contextual test can start with an empty stack. When a combinator needs
one more argument, supply TOP, the greatest observation constant. This is
a forced inspection. The machine still rejects at a bottom head.
-/

@[expose] public section

namespace Hstar.Angelic

open Observation
open scoped ENNReal

/-- Append observations to the end of the stack. -/
def extend (c : Config) (args : List Code) : Config := (c.1, c.2 ++ args)

/-- The observation machine with on-demand TOP probes. -/
def probeStep (c : Config) : Step Config :=
  match headStep c with
  | .reject => if c.1 = .bot then .reject else .forced (extend c [.top])
  | other => other

private theorem headStep_extend (c : Config) (args : List Code) :
    match headStep c with
    | .accept => headStep (extend c args) = .accept
    | .reject => True
    | .forced y => headStep (extend c args) = .forced (extend y args)
    | .branch l r => headStep (extend c args) = .branch (extend l args) (extend r args) := by
  fun_cases headStep c <;> first | rfl | trivial

private theorem probeStep_sound (c : Config) :
    match probeStep c with
    | .accept => Probe c.1 c.2
    | .reject => True
    | .forced y => Probe y.1 y.2 → Probe c.1 c.2
    | .branch l r => (Probe l.1 l.2 ∨ Probe r.1 r.2) → Probe c.1 c.2 := by
  have he := headStep_extend c
  cases hs : headStep c with
  | accept =>
    simp only [probeStep, hs]
    have ha : headStep (extend c []) = .accept := by simpa only [hs] using he []
    exact ⟨0, ((within_succ_iff_headStep 0 (extend c [])).mpr (by rw [ha])).succeeds⟩
  | reject =>
    by_cases hb : c.1 = .bot
    · simp [probeStep, hs, hb]
    · simp only [probeStep, hs, ite_eq_right hb]
      rintro ⟨n, hn⟩
      exact ⟨n + 1, by simpa [extend, List.replicate_succ, List.append_assoc] using hn⟩
  | forced y =>
    simp only [probeStep, hs]
    rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := hk.bounded
    have he' := he (List.replicate k .top)
    rw [hs] at he'
    exact ⟨k, ((within_succ_iff_headStep n (extend c _)).mpr (by rwa [he'])).succeeds⟩
  | branch l r =>
    simp only [probeStep, hs]
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · obtain ⟨n, hn⟩ := hk.bounded
      have he' := he (List.replicate k .top)
      rw [hs] at he'
      exact ⟨k, ((within_succ_iff_headStep n (extend c _)).mpr (by rw [he']; exact Or.inl hn)).succeeds⟩
    · obtain ⟨n, hn⟩ := hk.bounded
      have he' := he (List.replicate k .top)
      rw [hs] at he'
      exact ⟨k, ((within_succ_iff_headStep n (extend c _)).mpr (by rw [he']; exact Or.inr hn)).succeeds⟩

theorem Winning.probe {q : Oracle Config} {c : Config} {cost : Nat} {ds : List (Bool × ℝ)}
    (h : Winning probeStep q c cost ds) : Probe c.1 c.2 := by
  induction h with
  | @accept x h =>
    have hs := probeStep_sound x
    rw [h] at hs
    exact hs
  | @forced x y n ds h _ ih =>
    have hs := probeStep_sound x
    rw [h] at hs
    exact hs ih
  | @left x l r n ds h _ ih =>
    have hs := probeStep_sound x
    rw [h] at hs
    exact hs (Or.inl ih)
  | @right x l r n ds h _ ih =>
    have hs := probeStep_sound x
    rw [h] at hs
    exact hs (Or.inr ih)

private theorem exists_winning_probe_of_within (q : Oracle Config) (c : Config) (probes n : Nat)
    (hw : Within n c.1 (c.2 ++ List.replicate probes .top)) :
    ∃ cost ds, Winning probeStep q c cost ds := by
  cases n with
  | zero => cases hw
  | succ n =>
    have he := headStep_extend c (List.replicate probes .top)
    have hnext := (within_succ_iff_headStep n (extend c (List.replicate probes .top))).mp hw
    cases hs : headStep c with
    | accept => exact ⟨_, _, .accept (by simp only [probeStep, hs])⟩
    | reject =>
      have hb : c.1 ≠ .bot := by
        rcases c with ⟨t, args⟩
        intro ht
        change t = .bot at ht
        subst t
        cases hw
      cases probes with
      | zero =>
        have hc : extend c (List.replicate 0 .top) = c := by cases c; simp [extend]
        rw [hc, hs] at hnext
        exact False.elim hnext
      | succ probes =>
        have hw' : Within (n + 1) (extend c [.top]).1
            ((extend c [.top]).2 ++ List.replicate probes .top) := by
          simpa [extend, List.replicate_succ, List.append_assoc] using hw
        obtain ⟨_, _, htail⟩ := exists_winning_probe_of_within q (extend c [.top]) probes (n + 1) hw'
        exact ⟨_, _, .forced (by simp only [probeStep, hs, ite_eq_right hb]) htail⟩
    | forced y =>
      rw [hs] at he
      rw [he] at hnext
      obtain ⟨_, _, htail⟩ := exists_winning_probe_of_within q y probes n hnext
      exact ⟨_, _, .forced (by simp only [probeStep, hs]) htail⟩
    | branch l r =>
      rw [hs] at he
      rw [he] at hnext
      rcases hnext with hl | hr
      · obtain ⟨_, _, htail⟩ := exists_winning_probe_of_within q l probes n hl
        exact ⟨_, _, .left (r := r) (by simp only [probeStep, hs]) htail⟩
      · obtain ⟨_, _, htail⟩ := exists_winning_probe_of_within q r probes n hr
        exact ⟨_, _, .right (l := l) (by simp only [probeStep, hs]) htail⟩
termination_by n + probes

/-- The single on-demand observation has positive eventual success
probability exactly when the original contextual stack test may succeed. -/
theorem probe_committor_pos_iff (q : Oracle Config) (hq : q.FullSupport) (c : Config) :
    0 < committor probeStep q c ↔ Probe c.1 c.2 := by
  rw [committor_pos_iff]
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨_, _, _, h⟩ := winning_of_success_pos probeStep q hp
    exact h.probe
  · rintro ⟨probes, hp⟩
    obtain ⟨n, hn⟩ := hp.bounded
    obtain ⟨cost, _, h⟩ := exists_winning_probe_of_within q c probes n hn
    exact ⟨cost, (h.mass_pos hq).trans_le (h.mass_le_success le_rfl)⟩

/-- With full support, the on-demand rollout starts on an empty stack and
eventually accepts with positive probability exactly for contextual
nonbottom code in the observation quotient of the lambda-join calculus. -/
theorem probe_nonbottom_iff (q : Oracle Config) (hq : q.FullSupport) (t : Code) :
    0 < committor probeStep q (t, []) ↔ Behavior.ofCode t ≠ ⊥ := by
  change _ ↔ ¬ (Behavior.ofCode t = ⊥)
  rw [probe_committor_pos_iff q hq, probe_nil,
    show (Behavior.ofCode t = ⊥) ↔ Equiv t .bot from Quotient.eq, equiv_bot_iff, not_not]

/-- The universal restart policy has finite expected actual inspection work
on every contextually nonbottom input under any full-support oracle. -/
theorem probe_restart_finite (q : Oracle Config) (hq : q.FullSupport) {t : Code}
    (ht : Behavior.ofCode t ≠ ⊥) :
    actualRestartWork
      (fun n => success probeStep q n (t, []))
      (fun n => cappedWork probeStep q n (t, [])) < ∞ := by
  obtain ⟨fuel, h⟩ := (committor_pos_iff _ _ _).mp ((probe_nonbottom_iff q hq t).mpr ht)
  obtain ⟨_, _, _, hw⟩ := winning_of_success_pos probeStep q h
  exact (hw.actualRestartWork_le (hw.mass_pos hq)).trans_lt ENNReal.ofReal_lt_top

end Hstar.Angelic
