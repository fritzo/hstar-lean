module

public import Hstar.Oracle.BinaryGeneration
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.SelectorGuard

/-! # Free binary trees over an arbitrary selectable alphabet

A leaf sends its label to the first handler. A fork sends its two children
to the second. The enumerator supplies both comprehension and an order guard
without building a recursive type cast or assuming an equality program.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Trees

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "PR" => embed (Algebra.denote Term.pair)

def leaf := embed (Algebra.denote Term.inl)
def fork := comp (app B K) PR

def leaves (D : Completion → Prop) (x : Completion) := ∃ a, D a ∧ x = app leaf a

abbrev Tree (D : Completion → Prop) := Generated (leaves D) fork

def enumerate (e : Completion) := closeBinary (comp e (Orbit.shift leaf)) fork

theorem fork_at (u v : Completion) : app (app fork u) v = app K (pair u v) := by
  rw [fork, comp_apply]
  exact comp_apply _ _ _

/-- Send a tree to its two handlers. -/
def casesOf (p q : Completion) := comp (app box q) (app box p)

theorem cases_leaf (p q a : Completion) : app (casesOf p q) (app leaf a) = app p a := by
  rw [casesOf, comp_apply, box_at, box_at, leaf]
  approximate_completion
  exact Behavior.inl_apply _ _ _

theorem cases_fork (p q u v : Completion) :
    app (casesOf p q) (app (app fork u) v) = app (app q u) v := by
  rw [casesOf, comp_apply, box_at, box_at, fork_at, k_apply, pair]
  approximate_completion
  exact Algebra.pair_apply _ _ _

variable {D : Completion → Prop} {e : Completion}

theorem leaves_enumerated (he : Enumerates D e) :
    Enumerates (leaves D) (comp e (Orbit.shift leaf)) := by
  intro f
  rw [comp_apply, he]
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ⟨_, a.val, a.property, rfl⟩ ?_
    exact (Orbit.shift_at _ _ _).le
  refine iSup_le fun t => ?_
  obtain ⟨a, ha, ht⟩ := t.property
  rw [ht]
  exact le_iSup_of_le ⟨a, ha⟩ (Orbit.shift_at _ _ _).ge

theorem enumerates (he : Enumerates D e) : Enumerates (Tree D) (enumerate e) :=
  closeBinary_enumerates fork (leaves_enumerated he)

private def Picks (D : Completion → Prop) (x : Completion) :=
  ∃ p, app p x = I ∧ ∀ y, D y → y ≠ x → app p y = BOT

private theorem picks_leaf (hs : Selectable D) {a : Completion} (ha : D a) :
    Picks (Tree D) (app leaf a) := by
  obtain ⟨p, hp, off⟩ := hs a ha
  refine ⟨casesOf p BOT, (cases_leaf _ _ _).trans hp, ?_⟩
  intro t ht ne
  cases ht with
  | seed h =>
    obtain ⟨b, hb, rfl⟩ := h
    rw [cases_leaf]
    exact off b hb fun eq => ne (eq ▸ rfl)
  | fork _ _ => rw [cases_fork, bot_apply, bot_apply]

private theorem picks_fork {x y : Completion}
    (hx : Picks (Tree D) x) (hy : Picks (Tree D) y) :
    Picks (Tree D) (app (app fork x) y) := by
  obtain ⟨p, hp, left⟩ := hx
  obtain ⟨q, hq, right⟩ := hy
  refine ⟨casesOf BOT (comp (Orbit.shift q) p), ?_, ?_⟩
  · rw [cases_fork, comp_apply, Orbit.shift_at, hp, hq, identity_apply]
  intro t ht ne
  cases ht with
  | seed h =>
    obtain ⟨a, _, rfl⟩ := h
    rw [cases_leaf, bot_apply]
  | @fork u v hu hv =>
    rw [cases_fork, comp_apply, Orbit.shift_at]
    by_cases eq : u = x
    · subst u
      rw [hp, identity_apply]
      exact right v hv fun eq' => ne (eq' ▸ rfl)
    rw [left u hu eq, bot_apply]

/-- Point selectors compose structurally. No selector has to enumerate the
other trees or test all labels for equality. -/
theorem selectable (hs : Selectable D) : Selectable (Tree D) := by
  intro x hx
  change Picks (Tree D) x
  induction hx with
  | seed h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact picks_leaf hs ha
  | fork _ _ l r => exact picks_fork l r

theorem guards (he : Enumerates D e) (hs : Selectable D) :
    Guards (Tree D) (guard (enumerate e)) := guard_exact (enumerates he) (selectable hs)

open Shallow.Basis

/-- Every shallow formula, including one quantifying over sets of trees,
admits a representing zero set on the free trees. -/
theorem comprehension (he : Enumerates D e) (hs : Selectable D) :
    ∀ φ, concrete.Form Valid φ → Valid (concrete.collect (member (enumerate e)) φ) := by
  have hd := member_decodes (enumerates he) (selectable hs)
  exact (comprehension_iff hd).mpr ((unequal_iff_isolated hd).mpr (selectable hs).isolated)

end Hstar.Observation.Completion.Generation.Trees
