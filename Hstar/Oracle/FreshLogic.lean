module

public import Hstar.Oracle.FreshReflection
import Hstar.Oracle.QueryAction

/-! # Classical reasoning from fresh challenges

A successor judgment is stable because a generic challenge refutes it.
Separation transfers stability to rank zero. This derives double
negation elimination without a classical inference rule.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

def arrow (p q : Query) := (p.meet q.neg).neg

theorem arrow_pull (p q : Query) (t : Completion) :
    (arrow p q).pull t = arrow (p.pull t) (q.pull t) := by
  simp only [arrow,neg_pull,Query.meet_pull]

namespace Core
variable {r : Query → Query → Prop} (c : Core r) {p q t u : Query}
include c

theorem exchange (h : r (p.meet q) t) : r (q.meet p) t :=
  c.trans (c.pair (c.right _ _) (c.left _ _)) h

theorem meetMono (h : r p t) (k : r q u) : r (p.meet q) (t.meet u) :=
  c.pair (c.trans (c.left _ _) h) (c.trans (c.right _ _) k)

theorem negation (p q : Query) : r p q.neg ↔ r (p.meet q) fail := by
  have step : r p q.neg ↔ r ((p.pull tl).meet (q.pull tl)) fail := by
    rw [← challenge_neg q]
    exact c.fresh p q.rank (comp K q.body)
  rw [step,← Query.meet_pull]
  constructor
  · intro h
    have k := c.pull h (concrete.push I I)
    rw [Query.pull_pull,show comp tl (concrete.push I I) = I from concrete.snd _ _,
      pull_id,fail_pull] at k
    exact k
  intro h
  have k := c.pull h tl
  rwa [fail_pull] at k

theorem clash (p : Query) : r (p.neg.meet p) fail := (c.negation _ _).mp (c.refl _)

theorem contra (h : r p q) : r q.neg p.neg :=
  (c.negation _ _).mpr (c.trans (c.meetMono (c.refl _) h) (c.clash _))

theorem twice (p : Query) : r p p.neg.neg :=
  (c.negation _ _).mpr (c.exchange (c.clash _))

theorem stableStep (n : ℕ) (f : Completion) :
    let a : Query := ⟨n + 1,f⟩
    r a.neg.neg a := by
  let a : Query := ⟨n + 1,f⟩
  have h := (c.fresh a n f).mp (c.refl _)
  have h' := (c.negation _ _).mpr (c.exchange h)
  apply (c.fresh a.neg.neg n f).mpr
  rw [neg_pull,neg_pull]
  exact c.trans (c.meetMono (c.refl _) h') (c.clash _)

theorem stable (p : Query) : r p.neg.neg p := by
  obtain ⟨n,f⟩ := p
  cases n with
  | zero =>
    exact c.trans (c.contra (c.contra (c.raise f)))
      (c.trans (c.stableStep 0 (promote 0 f)) (c.lower f))
  | succ n => exact c.stableStep n f

theorem explode (p : Query) : r fail p :=
  c.trans ((c.negation _ _).mpr (c.left _ _)) (c.stable p)

theorem reductio (h : r (p.meet q.neg) fail) : r p q :=
  c.trans ((c.negation _ _).mpr h) (c.stable q)

theorem residuate (p q t : Query) : r p (arrow q t) ↔ r (p.meet q) t := by
  rw [arrow,c.negation]
  constructor
  · intro h
    apply c.reductio
    have l := c.left (p.meet q) t.neg
    exact c.trans (c.pair (c.trans l (c.left _ _))
      (c.pair (c.trans l (c.right _ _)) (c.right _ _))) h
  intro h
  have k := c.right p (q.meet t.neg)
  exact c.trans (c.pair (c.trans k (c.right _ _))
    (c.trans (c.pair (c.left _ _) (c.trans k (c.left _ _))) h)) (c.clash _)

theorem introArrow (h : r (p.meet q) t) : r p (arrow q t) :=
  (c.residuate _ _ _).mpr h

theorem useArrow (h : r p (arrow q t)) (k : r p q) : r p t :=
  c.trans (c.pair (c.refl _) k) ((c.residuate _ _ _).mp h)

end Core
end Hstar.Observation.Completion.Reflection.Small
