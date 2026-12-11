module

public import Hstar.Angelic.Rollout
public import Hstar.Behavior

/-!
# Stochastic head reduction for the lambda-join calculus

The machine uses closed observation code and a stack. The only stochastic
instruction is a saturated head join. A head with too few arguments rejects
the current observation. Contextual solvability allows additional probes
with TOP, the greatest observation constant.
-/

@[expose] public section

namespace Hstar.Angelic

open Observation

/-- A closed head and its unevaluated argument stack. -/
abbrev Config := Code × List Code

/-- One head inspection. BOT is the bottom constant. The rules for S
(substitution), K (constant), I (identity), B (composition), and W (copy)
are deterministic. J (join) chooses exactly one of its two arguments. -/
def headStep : Config → Step Config
  | (.top, _) => .accept
  | (.app f x, args) => .forced (f, x :: args)
  | (.s, f :: g :: x :: args) => .forced (.app (.app f x) (.app g x), args)
  | (.k, x :: _ :: args) => .forced (x, args)
  | (.ident, x :: args) => .forced (x, args)
  | (.compose, f :: g :: x :: args) => .forced (.app f (.app g x), args)
  | (.copy, f :: x :: args) => .forced (.app (.app f x) x, args)
  | (.j, x :: y :: args) => .branch (x, args) (y, args)
  | _ => .reject

theorem within_succ_iff_headStep (n : Nat) (c : Config) :
    Within (n + 1) c.1 c.2 ↔
      match headStep c with
      | .accept => n = 0
      | .reject => False
      | .forced y => Within n y.1 y.2
      | .branch l r => Within n l.1 l.2 ∨ Within n r.1 r.2 := by
  fun_cases headStep c
  · constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact .top _
  · exact ⟨fun h => by cases h; assumption, Within.app⟩
  · exact ⟨fun h => by cases h; assumption, Within.s⟩
  · exact ⟨fun h => by cases h; assumption, Within.k⟩
  · exact ⟨fun h => by cases h; assumption, Within.i⟩
  · exact ⟨fun h => by cases h; assumption, Within.b⟩
  · exact ⟨fun h => by cases h; assumption, Within.w⟩
  · constructor
    · intro h
      cases h
      · exact Or.inl ‹_›
      · exact Or.inr ‹_›
    · exact fun h => h.elim Within.j_left Within.j_right
  · rename_i htop happ hs hk hi hb hw hj
    constructor
    · intro h
      rcases c with ⟨t, args⟩
      cases h
      · exact htop _ rfl
      · exact happ _ _ _ rfl
      · exact hs _ _ _ _ rfl
      · exact hk _ _ _ rfl
      · exact hi _ _ rfl
      · exact hb _ _ _ _ rfl
      · exact hw _ _ _ rfl
      · exact hj _ _ _ rfl
      · exact hj _ _ _ rfl
    · exact False.elim

theorem winning_iff_within (q : Oracle Config) (n : Nat) (c : Config) :
    (∃ ds, Winning headStep q c n ds) ↔ Within n c.1 c.2 := by
  induction n generalizing c with
  | zero =>
    constructor
    · rintro ⟨_, h⟩
      cases h
    · intro h
      cases h
  | succ n ih =>
    rw [within_succ_iff_headStep]
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | accept h => simp [h]
      | forced h ht => simpa [h] using (ih _).mp ⟨_, ht⟩
      | left h ht =>
        rw [h]
        exact Or.inl ((ih _).mp ⟨_, ht⟩)
      | right h ht =>
        rw [h]
        exact Or.inr ((ih _).mp ⟨_, ht⟩)
    · cases h : headStep c with
      | accept => rintro rfl; exact ⟨_, .accept h⟩
      | reject => exact False.elim
      | forced y =>
        intro hw
        obtain ⟨_, ht⟩ := (ih y).mpr hw
        exact ⟨_, .forced h ht⟩
      | branch l r =>
        rintro (hl | hr)
        · obtain ⟨_, ht⟩ := (ih l).mpr hl
          exact ⟨_, .left h ht⟩
        · obtain ⟨_, ht⟩ := (ih r).mpr hr
          exact ⟨_, .right h ht⟩

theorem success_pos_iff_within (q : Oracle Config) (hq : q.FullSupport)
    (fuel : Nat) (c : Config) :
    0 < success headStep q fuel c ↔ ∃ n ≤ fuel, Within n c.1 c.2 := by
  simp only [success_pos_iff headStep q hq, winning_iff_within]

/-- With full support, some finite TOP test with finite fuel has positive
success probability exactly for nonbottom contextual behavior. -/
theorem exists_success_pos_iff_nonbottom (q : Oracle Config) (hq : q.FullSupport) (t : Code) :
    (∃ probes fuel, 0 < success headStep q fuel (t, List.replicate probes .top)) ↔
      Behavior.ofCode t ≠ ⊥ := by
  change _ ↔ ¬ (Behavior.ofCode t = ⊥)
  rw [show (Behavior.ofCode t = ⊥) ↔ Equiv t .bot from Quotient.eq, equiv_bot_iff, not_not]
  constructor
  · rintro ⟨probes, fuel, h⟩
    obtain ⟨_, _, hw⟩ := (success_pos_iff_within q hq fuel _).mp h
    exact ⟨probes, hw.succeeds⟩
  · rintro ⟨probes, h⟩
    obtain ⟨fuel, hw⟩ := h.bounded
    exact ⟨probes, fuel, (success_pos_iff_within q hq fuel _).mpr ⟨fuel, le_rfl, hw⟩⟩

end Hstar.Angelic
