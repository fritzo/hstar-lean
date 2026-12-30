module

public import Hstar.Oracle.SequentEquality
import Hstar.Oracle.SequentLogic

/-! # Witness discharge as a single unconditional sequent
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U] {r : Cell U → Cell U → Prop}
local notation "B" => basis U
local notation "tl" => (Basis.tl B)
local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "pack" => repack U
local notation "Q" => Cell U

def reject (a : Q) : Q := ⟨(layout U).bind a.rank,(B).ap (B).unc a.body⟩

theorem Core.reject_iff (c : Core r) (p a : Q) :
    r p (reject a) ↔ r (a.pull pack) (p.neg.pull tl) := by
  rw [reject,c.fresh,neg_pull,c.negation,challenge,Frame.beta]
  exact ⟨fun b => c.exchange b,fun b => c.exchange b⟩

theorem Core.use_existence (c : Core r) (a : Q) (h : r (reject a) fail) : Covers r a := by
  intro p b
  have k : r p.neg (reject a) := by
    apply (c.reject_iff _ _).mpr
    rw [neg_pull,neg_pull]
    exact c.trans b (c.twice _)
  exact c.reductio (c.trans (c.right _ _) (c.trans k h))

theorem Logic.existence_iff (c : Logic r) (a : Q) :
    Covers r a ↔ r (reject a) fail := by
  refine ⟨fun h => ?_,c.use_existence a⟩
  have w := h _ ((c.reject_iff (reject a) a).mp (c.refl _))
  exact c.trans (c.pair (c.trans (c.truth _) w) (c.refl _)) (c.clash _)

end Hstar.Observation.Completion.Reflection.Sequent
