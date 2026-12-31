module

public import Hstar.Oracle.CantorCode
public import Hstar.Oracle.SignedSearch
import Hstar.Oracle.CompletedOrder

/-! # Finite signed queries suffice to recognize success on every binary stream -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "BOT" => embed (⊥ : Behavior)

namespace Cantor
open Relabel.Cover (Query)
open Streams (stream)
open DataTerms (value)

def live (f : Completion) := ∀ s, f •ₐ stream s ≠ BOT

def check : List Term → Query
  | [] => .le BOT BOT
  | t :: ts => .and (.neg (.le (C •ₐ I •ₐ value t) BOT)) (check ts)

theorem check_iff (ts : List Term) (f : Completion) :
    (check ts).holds f ↔ ∀ t ∈ ts, f •ₐ value t ≠ BOT := by
  induction ts with
  | nil => simp [check,Query.holds]
  | cons t ts h =>
    simp only [check,Query.holds,tran_apply,identity_apply,bot_apply,h,List.forall_mem_cons]
    exact and_congr_left' ⟨fun k z => k z.le,fun k z => k (le_antisymm z (embed_bot_le _))⟩

def depth (n : ℕ) := check ((Finset.univ : Finset (Fin n → Bool)).toList.map word)

theorem exists_depth (f : Completion) : live f ↔ ∃ n, (depth n).holds f := by
  unfold live
  rw [certificate]
  apply exists_congr
  intro n
  simp [depth,check_iff]

end Cantor

end Hstar.Observation.Completion.Discovery
