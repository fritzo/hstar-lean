module

public import Hstar.Oracle.FunctionTailOrbit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.UniqueFix
public import Hstar.Oracle.ForcedPoints
public import Hstar.Oracle.RelabelRestriction
import Hstar.Oracle.ForcedObserver

/-! # The infinite tape evades every collection of valid equations on finite tapes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "P" => embed (Algebra.denote Term.pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

namespace Tape
def finite := Set.range (encode BOT)
def forever := Y •ₐ (P •ₐ TOP)

theorem approximants (n : ℕ) : iter (P •ₐ TOP) n = count n := by
  induction n with
  | zero =>
    change BOT = K •ₐ BOT
    exact ext_app fun z => by rw [bot_apply,k_apply]
  | succ n ih =>
    rw [iter,ih,count,count,List.replicate_succ,encode]
    rfl

theorem forced : forever ∈ hull finite := by
  apply limit
  intro n
  rw [approximants]
  exact ⟨_,rfl⟩

theorem limitless (n : ℕ) : forever •ₐ position n = TOP := by
  have u : forever = pair TOP forever := UniqueFix.unfold _
  induction n with
  | zero => rw [u,position,Horn.pair_at,k_apply]
  | succ n ih => rw [u,position,Horn.pair_at,advance_at,ih]

theorem missing : forever ∉ finite := by
  rintro ⟨xs,k⟩
  have v := limitless xs.length
  rw [← k,get,List.getElem?_eq_none (by omega)] at v
  exact Behavior.bot_ne_top (embedding.injective v)

theorem not_equalizer (a b : Completion) : finite ≠ Equalizer a b := by
  intro h
  have i := forced
  rw [h,guarded,← h] at i
  exact missing i
end Tape

end Hstar.Observation.Completion.Relabel
