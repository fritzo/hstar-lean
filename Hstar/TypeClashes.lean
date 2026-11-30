module

public import Hstar.GeneratedPairs
public import Hstar.Head.Exposure
public import Mathlib.Logic.Function.Iterate
import Hstar.Semi.Repair
import Hstar.StrictPairCompleteness
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Uniform witnesses for the three annotation clash cases

Finite arrow types are interpreted by generated pairs. Distinct atoms and
atom/arrow mismatches have generated assignments making the cross
retraction/section composite TOP. The arrow may contain the same atom:
the witnesses do not assume that the compared types are disjoint.
-/

@[expose] public section

namespace Hstar

inductive ProbeType (α : Type) where
  | atom : α → ProbeType α
  | arrow : ProbeType α → ProbeType α → ProbeType α
  deriving Repr, DecidableEq

def ProbeType.arity {α : Type} : ProbeType α → Nat
  | .atom _ => 0
  | .arrow _ b => b.arity + 1

def ProbeType.resultAtom {α : Type} : ProbeType α → α
  | .atom i => i
  | .arrow _ b => b.resultAtom

namespace Observation.Behavior

variable {α : Type}

def probePair (ρ : α → PairData) : ProbeType α → PairData
  | .atom i => ρ i
  | .arrow a b => arrowPair (probePair ρ a) (probePair ρ b)

theorem probePair_generated (ρ : α → PairData) (hρ : ∀ i, GeneratedPair (ρ i))
    (t : ProbeType α) : GeneratedPair (probePair ρ t) := by
  induction t with
  | atom i => exact hρ i
  | arrow a b ha hb => exact ha.arrow hb

theorem probe_retract_at (ρ : α → PairData) (a b : ProbeType α) (f x : Behavior) :
    app (app (probePair ρ (.arrow a b)).1 f) x =
      app (probePair ρ b).1 (app f (app (probePair ρ a).2 x)) := by
  change app (app (arrowPair (probePair ρ a) (probePair ρ b)).1 f) x = _
  rw [arrowPair_retraction, comp_apply, comp_apply]

theorem probe_section_at (ρ : α → PairData) (a b : ProbeType α) (f x : Behavior) :
    app (app (probePair ρ (.arrow a b)).2 f) x =
      app (probePair ρ b).2 (app f (app (probePair ρ a).1 x)) := by
  change app (app (arrowPair (probePair ρ a) (probePair ρ b)).2 f) x = _
  rw [arrowPair_section, comp_apply, comp_apply]

theorem probePair_identity {α : Type} (t : ProbeType α) :
    probePair (fun _ => ((Algebra.denote .identity : Behavior), Algebra.denote .identity)) t =
      (Algebra.denote .identity, Algebra.denote .identity) := by
  induction t with
  | atom _ => rfl
  | arrow a b ha hb =>
    apply Prod.ext <;> apply ext <;> intro f <;> apply ext <;> intro x
    · rw [probe_retract_at, ha, hb]
      simp only [Behavior.identity_apply]
    · rw [probe_section_at, ha, hb]
      simp only [Behavior.identity_apply]

private theorem exact_at (p : PairData) (hp : Algebra.comp p.1 p.2 = Algebra.denote .identity)
    (x : Behavior) : app p.1 (app p.2 x) = x := by
  have h := congrArg (fun q : Behavior => app q x) hp
  simpa only [comp_apply, identity_apply] using h

theorem exact_composePair (p q : PairData)
    (hp : Algebra.comp p.1 p.2 = Algebra.denote .identity)
    (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity) :
    Algebra.comp (composePair p q).1 (composePair p q).2 = Algebra.denote .identity := by
  apply ext
  intro x
  simp only [composePair, comp_apply, identity_apply]
  rw [exact_at q hq, exact_at p hp]

theorem probePair_exact (ρ : α → PairData)
    (hρ : ∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity) (t : ProbeType α) :
    Algebra.comp (probePair ρ t).1 (probePair ρ t).2 = Algebra.denote .identity := by
  induction t with
  | atom i => exact hρ i
  | arrow a b ha hb =>
    apply ext
    intro f
    apply ext
    intro x
    rw [comp_apply, probe_retract_at, probe_section_at,
      exact_at (probePair ρ a) ha, exact_at (probePair ρ b) hb, identity_apply]

theorem probe_roundtrip (ρ : α → PairData)
    (hρ : ∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity)
    (t : ProbeType α) (x : Behavior) : app (probePair ρ t).1 (app (probePair ρ t).2 x) = x :=
  exact_at (probePair ρ t) (probePair_exact ρ hρ t) x

theorem probe_retraction_top (ρ : α → PairData)
    (hρ : ∀ i, app (ρ i).1 ⊤ = ⊤) (t : ProbeType α) :
    app (probePair ρ t).1 ⊤ = ⊤ := by
  induction t with
  | atom i => exact hρ i
  | arrow a b _ hb =>
    apply ext
    intro x
    rw [probe_retract_at, top_apply, hb, top_apply]

theorem probe_section_ne_bot (ρ : α → PairData)
    (hρ : ∀ i x, app (ρ i).2 x ≠ ⊥) (t : ProbeType α) (f : Behavior) :
    app (probePair ρ t).2 f ≠ ⊥ := by
  induction t generalizing f with
  | atom i => exact hρ i f
  | arrow a b _ hb =>
    intro h
    have he := congrArg (fun q : Behavior => app q ⊥) h
    rw [probe_section_at, bot_apply] at he
    exact hb _ he

/-- A guard on each atom is reached after the right-hand arrow spine. -/
theorem probe_section_top_probe (ρ : α → PairData)
    (hρ : ∀ i x, app (app (ρ i).2 x) ⊤ = ⊤) (t : ProbeType α) (f : Behavior) :
    applyList (app (probePair ρ t).2 f) (List.replicate (t.arity + 1) ⊤) = ⊤ := by
  induction t generalizing f with
  | atom i => exact hρ i f
  | arrow a b _ hb =>
    change applyList (app (probePair ρ (.arrow a b)).2 f)
      (⊤ :: List.replicate (b.arity + 1) ⊤) = ⊤
    rw [applyList, probe_section_at]
    exact hb _

/-- k lower/raise moves followed by push/pull. -/
def paddedPull : Nat → PairData
  | 0 => (push, pull)
  | k + 1 => composePair (lower, raise) (paddedPull k)

theorem paddedPull_generated (k : Nat) : GeneratedPair (paddedPull k) := by
  induction k with
  | zero => exact push_pull_generated
  | succ k ih => exact lower_raise_generated.comp ih

theorem paddedPull_exact (k : Nat) :
    Algebra.comp (paddedPull k).1 (paddedPull k).2 = Algebra.denote .identity := by
  induction k with
  | zero => exact push_pull_pair
  | succ k ih => exact exact_composePair (lower, raise) (paddedPull k) lower_raise_pair ih

theorem paddedPull_retract (k : Nat) (f : Behavior) :
    app (paddedPull k).1 f = (app lower)^[k] (app push f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change app (Algebra.comp lower (paddedPull k).1) f = _
    rw [comp_apply, ih, Function.iterate_succ_apply']

theorem paddedPull_guard (k : Nat) (x : Behavior) :
    app (app (paddedPull k).2 x) ⊤ = ⊤ := by
  induction k generalizing x with
  | zero => exact pull_top x
  | succ k ih =>
    change app (app (Algebra.comp (paddedPull k).2 raise) x) ⊤ = ⊤
    rw [comp_apply, ih]

theorem paddedPull_retraction_top (k : Nat) : app (paddedPull k).1 ⊤ = ⊤ := by
  rw [paddedPull_retract, push_apply, top_apply, lower_iterate_top]

def TypeClash (a b : ProbeType α) : Prop :=
  ∃ ρ : α → PairData, (∀ i, GeneratedPair (ρ i)) ∧
    (∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity) ∧
    Algebra.comp (probePair ρ a).1 (probePair ρ b).2 = ⊤

/-- Different atoms can be assigned lower/raise and push/pull. -/
theorem typeClash_atoms [DecidableEq α] {i j : α} (hij : i ≠ j) : TypeClash (.atom i) (.atom j) := by
  let ρ : α → PairData := fun n => if n = i then (lower, raise) else (push, pull)
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro n
    dsimp only [ρ]
    split
    · exact lower_raise_generated
    · exact push_pull_generated
  · intro n
    dsimp only [ρ]
    split
    · exact lower_raise_pair
    · exact push_pull_pair
  · have hj : ¬ j = i := Ne.symm hij
    change Algebra.comp (ρ i).1 (ρ j).2 = ⊤
    simp only [ρ, ite_eq_left rfl, ite_eq_right hj]
    apply ext
    intro x
    rw [comp_apply, lower_pull, top_apply]

/-- No disjointness assumption: the arrow can contain i arbitrarily often. -/
theorem typeClash_arrow_atom (a b : ProbeType α) (i : α) : TypeClash (.arrow a b) (.atom i) := by
  let ρ : α → PairData := fun _ => (push, pull)
  have hret : ∀ j, app (ρ j).1 ⊤ = ⊤ := by
    intro j
    exact (push_apply ⊤).trans (top_apply ⊥)
  have hsec : ∀ j x, app (ρ j).2 x ≠ ⊥ := by
    intro j x he
    have ht := pull_top x
    rw [he, bot_apply] at ht
    exact _root_.bot_ne_top ht
  refine ⟨ρ, fun _ => push_pull_generated, fun _ => push_pull_pair, ?_⟩
  apply ext
  intro x
  apply ext
  intro y
  rw [comp_apply, probe_retract_at]
  change app (probePair ρ b).1 (app (app pull x) (app (probePair ρ a).2 y)) = app (app ⊤ x) y
  rw [pull_apply_apply, div_eq_top_of_ne_bot (probe_section_ne_bot ρ hsec a y), sup_top_eq,
    probe_retraction_top ρ hret b, top_apply, top_apply]

/-- The opposite clash uses a finite padding determined by the arrow spine. -/
theorem typeClash_atom_arrow (i : α) (a b : ProbeType α) : TypeClash (.atom i) (.arrow a b) := by
  let k := (ProbeType.arrow a b).arity
  let ρ : α → PairData := fun _ => paddedPull k
  refine ⟨ρ, fun _ => paddedPull_generated k, fun _ => paddedPull_exact k, ?_⟩
  apply ext
  intro x
  rw [comp_apply]
  change app (paddedPull k).1 (app (probePair ρ (.arrow a b)).2 x) = app ⊤ x
  rw [paddedPull_retract, ← applyList_top_iterate, push_apply, probe_section_at, top_apply]
  exact probe_section_top_probe ρ (fun _ z => paddedPull_guard k z) b _

theorem TypeClash.arrow {b d : ProbeType α} (h : TypeClash b d) (a c : ProbeType α) :
    TypeClash (.arrow a b) (.arrow c d) := by
  obtain ⟨ρ, hg, he, hc⟩ := h
  refine ⟨ρ, hg, he, ?_⟩
  have ht (x : Behavior) : app (probePair ρ b).1 (app (probePair ρ d).2 x) = ⊤ := by
    have h := congrArg (fun q : Behavior => app q x) hc
    simpa only [comp_apply, top_apply] using h
  apply ext
  intro f
  apply ext
  intro x
  rw [comp_apply, probe_retract_at, probe_section_at, ht, top_apply, top_apply]

/-- An arity or result-atom disagreement is already a complete clash certificate. -/
theorem typeClash_of_fingerprint_ne [DecidableEq α] (a b : ProbeType α)
    (h : ¬ (a.arity = b.arity ∧ a.resultAtom = b.resultAtom)) : TypeClash a b := by
  induction a generalizing b with
  | atom i =>
    cases b with
    | atom j =>
      apply typeClash_atoms
      intro hij
      exact h ⟨rfl, hij⟩
    | arrow c d => exact typeClash_atom_arrow i c d
  | arrow a tail _ ht =>
    cases b with
    | atom i => exact typeClash_arrow_atom a tail i
    | arrow c d =>
      apply TypeClash.arrow (ht d ?_) a c
      intro he
      apply h
      exact ⟨congrArg (· + 1) he.1, he.2⟩

/-- With the same right spine, exactness makes the cross composite strict. -/
theorem probe_cross_bot_of_fingerprint_eq (ρ : α → PairData)
    (he : ∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity)
    (a b : ProbeType α) (h : a.arity = b.arity ∧ a.resultAtom = b.resultAtom) :
    app (probePair ρ a).1 (app (probePair ρ b).2 ⊥) = ⊥ := by
  induction a generalizing b with
  | atom i =>
    cases b with
    | atom j =>
      have hij : i = j := h.2
      subst j
      exact exact_at (ρ i) (he i) ⊥
    | arrow c d => have := h.1; simp only [ProbeType.arity] at this; omega
  | arrow a tail _ ht =>
    cases b with
    | atom i => have := h.1; simp only [ProbeType.arity] at this; omega
    | arrow c d =>
      have hd : tail.arity = d.arity ∧ tail.resultAtom = d.resultAtom :=
        ⟨Nat.add_right_cancel h.1, h.2⟩
      apply ext
      intro x
      rw [probe_retract_at, probe_section_at, bot_apply, ht d hd, bot_apply]

theorem typeClash_iff_fingerprint_ne [DecidableEq α] (a b : ProbeType α) :
    TypeClash a b ↔ ¬ (a.arity = b.arity ∧ a.resultAtom = b.resultAtom) := by
  refine ⟨?_, typeClash_of_fingerprint_ne a b⟩
  rintro ⟨ρ, _hg, he, hc⟩ hab
  have h := congrArg (fun q : Behavior => app q ⊥) hc
  rw [comp_apply, probe_cross_bot_of_fingerprint_eq ρ he a b hab, top_apply] at h
  exact _root_.bot_ne_top h

end Observation.Behavior
end Hstar
