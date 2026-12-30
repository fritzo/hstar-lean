module

public import Hstar.Oracle.FixRespect
public import Hstar.Oracle.FlatRules

/-! # Fixed point induction directly on programs without labels
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent Shallow Flat
variable {U : Type}

/-- The program rejects a counterexample to agreement at a selected input. -/
def test (b : Basis U) (p u v : U) :=
  let call (w : U) := b.sub b.tl (b.dot w b.hd)
  b.all (b.push (b.dot p b.hd) (b.all (b.dot (b.atom (call u) (call v)) b.tl)))

def Plain (b : Basis U) (r : U → U → Prop) (y : U) :=
  ∀ p u v f, r (test b p u v) (b.dot (test b p u v) f) →
    r p (b.atom (b.dot (b.ap y f) u) (b.dot (b.ap y f) v))

variable [Frame U]
local notation "B" => Sequent.basis U
local notation "Q" => Cell (Bare U)

theorem erase_reject (p : Q) : erase (reject p) = (B).all (erase p) := by
  change emit (.reject (tree p)) ((B).ap (B).unc (fields p)) = _
  rw [emit,Frame.beta]
  change (B).all (emit _ ((B).dot _ (repack U))) = _
  rw [← emit_pull]
  have h := (B).all_dot (erase p) (B).i
  rw [(B).right,Basis.lift,(B).left] at h
  exact h.symm

theorem erase_respects (p : Q) (u v : U) :
    erase (respects p u v) = test B (erase p) u v := by
  unfold respects across
  rw [erase_reject,erase_meet,erase_neg]
  erw [erase_pull (U := U) p (B).hd,erase_eq (U := U)]
  rfl

theorem plain_rule {r : U → U → Prop} {y : U} (h : Plain B r y) : Rule (entail r) y := by
  intro p u v f d
  change r (erase (respects p u v)) (erase ((respects p u v).pull f)) at d
  erw [erase_pull (U := U) _ f,erase_respects (U := U) p u v] at d
  rw [entail]
  erw [erase_eq (U := U)]
  exact h _ _ _ _ d

end Hstar.Observation.Completion.Reflection.FixRespect
