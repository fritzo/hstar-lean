module

public import Hstar.Oracle.Refutation
public import Hstar.Oracle.ComputableOrdinal
public import Hstar.Oracle.Strength
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Hstar.Oracle.HyperarithmeticalSupport

/-! # Ordinal bounds for total comparison experiments -/

@[expose] public noncomputable section

namespace Hstar.QLess

open OrdinalApprox EffectiveHierarchy

/-- Transfinite comparison rounds, starting at the empty table. -/
def stage (o : Ordinal.{0}) : Table := lfpApprox step ⊥ o

theorem stage_mono : Monotone stage := lfpApprox_mono_right step

theorem stage_sound (o : Ordinal.{0}) : stage o ⊆ qlessTable :=
  lfpApprox_le_of_mem_fixedPoints step (OrderHom.map_lfp step) bot_le o

def rows (o : Ordinal.{0}) := pairIndex '' stage o

theorem rows_pair (o : Ordinal.{0}) (p : Term × Term) :
    pairIndex p ∈ rows o ↔ p ∈ stage o :=
  pairIndex_injective.mem_set_image

theorem rows_step {i j : Ordinal.{0}} (h : i < j) {k : Nat} (hk : arithmeticStep (rows i) k) :
    k ∈ rows j := by
  obtain ⟨⟨a, m⟩, rfl⟩ := pairIndex_surjective k
  have he : {p | pairIndex p ∈ rows i} = stage i := Set.ext (rows_pair i)
  rw [arithmeticStep_iff, he, ← mem_step_iff_follows] at hk
  exact (rows_pair _ _).mpr (apply_lfpApprox_le_lfpApprox_of_lt step h hk)

namespace Refutation

def Active (i : Ordinal.{0}) (b : Challenge) : Prop :=
  legal b ∧ ¬ observationMatrix (rows i) b.1.unpair.2 b.2.1

theorem active_of_missing {i j : Ordinal.{0}} (h : i < j) {k : Nat} (hk : k ∉ rows j) :
    ∃ b, b.1 = k ∧ Active i b := by
  have hn : ¬ arithmeticStep (rows i) k := fun ht => hk (rows_step h ht)
  simp only [arithmeticStep] at hn
  push Not at hn
  obtain ⟨args, ⟨e, he⟩, hn⟩ := hn
  exact ⟨(k, args, e), rfl, he, hn⟩

theorem Active.mono {i j : Ordinal.{0}} (h : i ≤ j) {b : Challenge} (hb : Active j b) :
    Active i b := by
  refine ⟨hb.1, ?_⟩
  rintro ⟨ps, hp, he⟩
  exact hb.2 ⟨ps, fun p hmem => Set.image_mono (stage_mono h) (hp p hmem), he⟩

/-- Extend a finite refutation attempt, adding one legal challenge for
every missing premise among the first n replies. -/
theorem extend {i j : Ordinal.{0}} (h : i < j) (n : Nat) (bs : List Challenge)
    (hb : ∀ b ∈ bs, Active j b) :
    ∃ ds, (∀ b ∈ ds, Active i b) ∧ (∀ b ∈ bs, b ∈ ds) ∧ covers n bs ds := by
  classical
  let add (k : Nat) : List Challenge :=
    if hk : k ∉ rows j then [(active_of_missing h hk).choose] else []
  let keys := (List.range n).flatMap fun l =>
    (reply l).1.map fun p => Nat.pair p.1 p.2
  refine ⟨bs ++ keys.flatMap add, ?_, fun _ hm => List.mem_append_left _ hm, ?_⟩
  · intro b hm
    rcases List.mem_append.mp hm with he | he
    · exact Active.mono h.le (hb b he)
    obtain ⟨k, _, ha⟩ := List.mem_flatMap.mp he
    unfold add at ha
    split at ha
    · next hk =>
        obtain rfl := List.mem_singleton.mp ha
        exact (active_of_missing h hk).choose_spec.2
    · simp at ha
  · intro b hm l hl
    apply or_iff_not_imp_left.mpr
    intro hh
    have hw := not_not.mp hh
    by_contra hn
    apply (hb b hm).2
    refine ⟨(reply l).1, fun p hp => ?_, (reply l).2, hw⟩
    by_contra hk
    have hkey : Nat.pair p.1 p.2 ∈ keys :=
      List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    refine hn ⟨p, hp, _, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, hkey, ?_⟩), (active_of_missing h hk).choose_spec.1⟩
    simp [add, hk]

variable {e : Nat → Nat → Prop} {root : Nat → Nat}

/-- At a live node, each smaller stage admits a possibly different
one-step continuation. This avoids any continuity assumption at limits. -/
theorem delay {x : Node} (hx : Acc (move e root) x) {j : Ordinal.{0}}
    (ht : 0 < x.1) (he : ¬ Acc e x.2.1)
    (hl : ∀ b ∈ x.2.2, Active j b) : j ≤ hx.rank := by
  induction hx generalizing j with
  | intro x f ih =>
    apply le_of_not_gt
    intro lt
    obtain ⟨ds, hd, inc, hc⟩ := extend lt x.1 x.2.2 hl
    obtain ⟨w, hw, hn⟩ : ∃ w, e w x.2.1 ∧ ¬ Acc e w := by
      by_contra! h
      exact he (.intro _ h)
    let y : Node := (x.1 + 1, w, ds)
    have hy : move e root y x :=
      ⟨rfl, fun b hb => (hd b hb).1, .inr ⟨ht, hw, inc, hc⟩⟩
    exact ((Acc.intro x f).rank_lt_of_rel hy).not_ge (ih y hy (Nat.succ_pos _) hn hd)

theorem bounded (h : Acc (move e root) start) {j : Ordinal.{0}} (hj : h.rank < j)
    (k : Nat) (hk : ¬ Acc e (root k)) : k ∈ rows j := by
  by_contra hn
  obtain ⟨b, rfl, hb⟩ := active_of_missing hj hn
  let y : Node := (1, root b.1, [b])
  have he : move e root y start :=
    ⟨rfl, by simpa [y] using hb.1, .inl ⟨rfl, b, by simp [y], rfl⟩⟩
  exact (h.rank_lt_of_rel he).not_ge (delay (h.inv he) (Nat.succ_pos _) hk
    (by simpa [y] using hb))

end Refutation

open Refutation

/-- Every analytic family of true rows is covered by a single stage
with a primitive recursive well-order presentation. -/
theorem bounded_rows {S : Set Nat} (hs : S ⊆ Trees.tableIndex)
    (ha : Coanalytic (fun k => k ∉ S)) :
    ∃ o, Presented o ∧ S ⊆ rows o := by
  obtain ⟨edge, root, he, hr, heq⟩ := ha.has_computable_accessibility
  let e (i j : Nat) := edge (Nat.pair j i) = true
  have ep : PrimrecRel e :=
    Primrec.eq.comp (he.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
  have hw : Acc (move e root) start :=
    accessible fun k hn => hs (by_contra fun h => hn ((heq k).mp h))
  obtain ⟨o, ho, hlt⟩ := exists_presented_gt_rank (move_pr ep hr) hw
  exact ⟨o, ho, fun k hk => bounded hw hlt k (fun h => (heq k).mpr h hk)⟩

open PartrecCompiler

/-- One computable ordinal suffices on all inputs of the original program. -/
theorem ComputesPredicate.bounded {t : Term} {P : Nat → Prop} (h : ComputesPredicate t P) :
    ∃ o, Presented o ∧ ∀ n, sem (stage o) (.app t (numTerm n)) =
      sem qlessTable (.app t (numTerm n)) := by
  obtain ⟨S, hs, hh, he⟩ := h.support
  obtain ⟨o, ho, hb⟩ := bounded_rows hs hh.2
  have sub : {p | pairIndex p ∈ S} ⊆ stage o := fun p hp => (rows_pair o p).mp (hb hp)
  exact ⟨o, ho, fun n => le_antisymm (meaning_mono (stage_sound o) _)
    ((he n).ge.trans (meaning_mono sub _))⟩

end Hstar.QLess
