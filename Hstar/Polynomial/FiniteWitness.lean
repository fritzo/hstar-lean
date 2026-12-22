module

import Hstar.ConjunctionBounds
public import Hstar.JoinDegreeCalculus
public import Hstar.Polynomial.Inhabitants
import Hstar.Polynomial.DegreeBounds
import Hstar.Polynomial.JoinDegree

/-!
# No finite family of pairs suffices for A

For each finite family, sufficiently many BOT arguments kill every
section applied to BOT whose retraction is nontrivial. A wider section
survives, and its own retraction exposes TOP. A single payload slot
transports this obstruction to a polynomial cast.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open JoinDegree ABindFieldBoxes
local notation "TOP" => (Top.top : Behavior)

/-- The callback sends (r,s) to r ((s BOT) BOT ... BOT). -/
def widthProbe (n : Nat) : Behavior :=
  app (app (Algebra.denote .c) (Algebra.denote .b))
    (Algebra.comp (stackMap (List.replicate n ⊥)) (evalAt ⊥))

theorem widthProbe_apply (n : Nat) (r s : Behavior) :
    app (app (widthProbe n) r) s = app r (applyList (app s ⊥) (List.replicate n ⊥)) := by
  let d := Algebra.comp (stackMap (List.replicate n ⊥)) (evalAt (⊥ : Behavior))
  have he : app (widthProbe n) r = Algebra.comp r d :=
    Algebra.c_apply (Algebra.denote .b) d r
  rw [he, Behavior.comp_apply]
  unfold d
  rw [Behavior.comp_apply, evalAt_apply, stackMap_apply]

private theorem killed_eventually (p : Instance) :
    ∃ k, ∀ n ≥ k, callback (widthProbe n) p = ⊥ := by
  obtain ⟨⟨r, s⟩, h⟩ := p
  change Algebra.Admissible r s at h
  by_cases ht : app s ⊥ = TOP
  · refine ⟨0, fun n _ => ?_⟩
    change app (app (widthProbe n) r) s = _
    rw [widthProbe_apply, ht, applyList_top, ← ht]
    exact ((Algebra.admissible_iff _ _).mp h ⊥).antisymm _root_.bot_le
  obtain ⟨k, hk⟩ := (ne_top_iff_killed _).mp ht
  refine ⟨k, fun n hn => ?_⟩
  change app (app (widthProbe n) r) s = _
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [widthProbe_apply, List.replicate_add, applyList_append, hk, applyList_bot, admissible_strict h]

private theorem survives (n : Nat) : ∃ p : Instance, callback (widthProbe (n + 1)) p = TOP := by
  let w := n + 1
  have had : Algebra.Admissible (decode w) (pack w) :=
    (Algebra.admissible_iff _ _).mpr fun x => (decode_section w x).le
  refine ⟨⟨(decode w, pack w), had⟩, ?_⟩
  change app (app (widthProbe w) (decode w)) (pack w) = _
  have h := section_apply w ⊥ TOP (fun _ => ⊥)
  rw [List.ofFn_const, List.reverse_replicate, applyList_snoc, top_apply, applyList_top] at h
  rw [widthProbe_apply, decode_apply, show List.replicate w TOP =
    TOP :: List.replicate n TOP from List.replicate_succ, List.cons_append, applyList, h,
    applyList_top]

def pairValue (p : Instance) : Behavior := Algebra.pair p.val.1 p.val.2

/-- A single argument separates A from any finite join of admissible pairs. -/
theorem aConstructor_no_finite (t : Finset Instance) :
    ∃ n, app aConstructor (widthProbe n) = TOP ∧ app (t.sup pairValue) (widthProbe n) = ⊥ := by
  choose k hk using killed_eventually
  let n := t.sup k
  refine ⟨n + 1, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := survives n
    apply _root_.le_top.antisymm
    refine le_trans hp.ge ?_
    exact (traces_le_iff _ _).mp fun args ha => (callback_cover _ args).mpr ⟨p, ha⟩
  · apply Finset.sup_induction (p := fun b : Behavior => app b (widthProbe (n + 1)) = ⊥)
    · exact bot_apply _
    · intro a ha b hb
      rw [sup_app, ha, hb, sup_idem]
    · intro p h
      rw [pairValue, pair_apply]
      exact hk p _ ((Finset.le_sup (f := k) h).trans (Nat.le_succ n))

end Hstar.Observation.Behavior

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior JoinDegree

/-- A payload can store the shared pair. A fixed stack recovers the selected
pairs on every finite input and bounds A from above on the full input. -/
theorem payload_readback {m : Nat} {a : Fin m → Nat} (j : Fin m) (hj : 0 < a j) :
    ∃ g args, aConstructor ≤ applyList (app (raw a) (app aConstructor g)) args ∧
      ∀ t : Finset Instance, applyList (app (raw a) (t.sup (callback g))) args = t.sup pairValue := by
  classical
  let d := a j - 1
  let xs := List.replicate d (⊥ : Behavior)
  let enc := applyList (Algebra.denote (constructorOperator j (a j))) xs
  let env : Fin m → Behavior := fun _ => lastField d
  let args := (List.ofFn env).reverse
  let g := app (post 2 enc) (Algebra.denote .pair)
  have he (p : Instance) : callback g p = constructorValue j (xs ++ [pairValue p]) := by
    have len : (xs ++ [pairValue p]).length = a j := by
      simp only [xs, d, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    rw [constructorValue, len, applyList_snoc]
    exact post_apply 2 enc (Algebra.denote .pair) [p.val.1, p.val.2] rfl
  have read (p : Instance) : applyList (callback g p) args = pairValue p := by
    unfold args
    rw [he, constructorValue_apply]
    exact lastField_apply d _
  have hfix (p : Instance) : app (raw a) (callback g p) = callback g p := by
    rw [he]
    apply constructorValue_fixed
    simp only [xs, d, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have finite (t : Finset Instance) :
      applyList (app (raw a) (t.sup (callback g))) args = t.sup pairValue := by
    induction t using Finset.induction_on with
    | empty =>
      have hb : app (raw a) ⊥ = ⊥ := (cast _).fixed_of_natural (Natural.bot _)
      rw [Finset.sup_empty, Finset.sup_empty, hb, applyList_bot]
    | insert p t _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, raw_preservesJoin, applyList_sup, ih, hfix, read]
  have hl : aConstructor ≤ applyList (app (raw a) (app aConstructor g)) args := by
    apply (traces_le_iff _ _).mp
    intro zs hz
    obtain ⟨r, s, h, ho⟩ := (aConstructor_trace_iff zs).mp hz
    let p : Instance := ⟨(r, s), h⟩
    have hp : callback g p ≤ app aConstructor g :=
      (traces_le_iff _ _).mp fun us hu => (callback_cover _ us).mpr ⟨p, hu⟩
    have heq := applyList_mono (hp.trans (raw_extensive a _)) args
    rw [read] at heq
    exact (traces_le_iff _ _).mpr heq ho
  exact ⟨g, args, hl, finite⟩

/-- One fixed callback defeats all finite selections, even with no bound
on their cardinality. It stores the whole Church pair in one payload. -/
theorem payload_no_finite {m : Nat} {a : Fin m → Nat} (j : Fin m) (hj : 0 < a j) :
    ∃ g, ∀ t : Finset Instance, app (raw a) (app aConstructor g) ≠
      app (raw a) (t.sup (callback g)) := by
  obtain ⟨g, args, hl, finite⟩ := payload_readback j hj
  refine ⟨g, fun t ht => ?_⟩
  obtain ⟨n, hn, hb⟩ := aConstructor_no_finite t
  rw [ht, finite] at hl
  have hd := app_mono hl (le_refl (widthProbe n))
  rw [hn, hb] at hd
  exact _root_.top_ne_bot (hd.antisymm _root_.bot_le)

/-- Finite selection for every callback is equivalent to a nullary signature. -/
theorem finite_witness_iff {m : Nat} (a : Fin m → Nat) :
    (∀ g, ∃ t : Finset Instance, app (raw a) (app aConstructor g) =
      app (raw a) (t.sup (callback g))) ↔ ∀ i, a i = 0 := by
  constructor
  · intro h i
    by_contra hn
    obtain ⟨g, hg⟩ := payload_no_finite i (Nat.pos_of_ne_zero hn)
    obtain ⟨t, ht⟩ := h g
    exact hg t ht
  · intro ha g
    rw [funext ha]
    obtain ⟨t, _, he⟩ := nullary_aConstructor m g
    exact ⟨t, he⟩

end Hstar.Polynomial
