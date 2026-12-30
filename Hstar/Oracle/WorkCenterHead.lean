module

import Hstar.Oracle.MaskShift
public import Hstar.Oracle.WorkCenterRead
public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.WorkCenterBound
import Hstar.Oracle.WorkSpelling

/-! # Convert failed comparisons into membership and shift the next position into view
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Center
open MaskStream
local notation "E" => floorTerm
local notation "U" => allTerm
local notation "F" => canonicalize
local notation "ic" => Completion.embed (Algebra.denote Term.identity)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "a" => MaskStream.zero
local notation "tail" => readR

theorem read_zero {p : Completion} (d : p ≤ ic) :
    v(a) ≤ app v(F) p ↔ ¬ app p ic ≤ bot := by
  have e : v(a) = MaskStream.atom 0 := by
    rw [MaskStream.zero,value_app]
    rfl
  rw [e,detection d,MaskStream.gap,Samples.Deflation.miss_iff Samples.Deflation.prime_bot d]

theorem read_tail {p : Completion} (d : p ≤ ic) :
    app v(F) (app v(tail) p) = floor ⊔ app v(tail) (app v(F) p) := by
  rw [exact (next_le d),exact d,tail_region]
  apply congrArg region
  ext n
  exact not_congr (gap_succ d n).symm

def access : Bundle :=
  [one fun p => ⟨[.le p I,.nle (p ▹ I) BOT],.le a (F ▹ p)⟩,
   one fun p => ⟨[.le p I,.le a (F ▹ p)],.nle (p ▹ I) BOT⟩,
   one fun p => ⟨[.le p I,.le (p ▹ I) BOT],.nle a (F ▹ p)⟩,
   one fun p => ⟨[.le p I,.nle a (F ▹ p)],.le (p ▹ I) BOT⟩,
   one fun p => ⟨[.le p I],.le (tail ▹ p) I⟩,
   one fun p => ⟨[.le p I],.eq (F ▹ (tail ▹ p)) (Term.join E (tail ▹ (F ▹ p)))⟩]

theorem access_ok : Certified access := by
  unfold access
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ h; simp only [one,List.Forall,Claim.True,value_app,join_value,floor_exact,
    DataTerms.value_bot,show v(I) = ic from rfl] at h ⊢
  · exact (read_zero h.1).mpr h.2
  · exact (read_zero h.1).mp h.2
  · exact fun e => (read_zero h.1).mp e h.2
  · exact Classical.byContradiction fun n => h.2 ((read_zero h.1).mpr n)
  · exact next_le h
  exact read_tail h

end Center

end Hstar.Observation.Completion.Reflection.Work
