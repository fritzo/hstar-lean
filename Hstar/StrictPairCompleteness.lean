module

public import Hstar.Head.Exposure
public import Hstar.Pair.Enumeration
import Hstar.AdjointPairs
import Hstar.Div
import Hstar.Head.Readback
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Completeness with DIV as retraction

Continuity forces every section paired admissibly with DIV to be bottom.
The proof uses the proper finite unfoldings of `fixed J`, whose supremum is
TOP. Together with adjoint maximality this handles both fixed-component
completeness cases for every elementary seed.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem div_eq_top_of_ne_bot {x : Behavior} (hx : x ≠ ⊥) : app div x = ⊤ := by
  rcases div_range x with h | h
  · exact (hx (((le_div x).trans_eq h).antisymm _root_.bot_le)).elim
  · exact h

/-- Joining a fresh argument at each unfolding eventually observes every probe. -/
theorem fixed_join_eq_top : fixed (Algebra.denote .j) = ⊤ := by
  let b := fixed (Algebra.denote (.j : Term))
  have hb (x : Behavior) : app b x = b ⊔ x := by
    change app (fixed (Algebra.denote .j)) x = _
    rw [fixed_unfold, j_apply]
  have hi : Algebra.denote (.identity : Term) ≤ b := by
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.denote .identity) x ≤ app b x
    rw [identity_apply, hb]
    exact le_sup_right
  have hk : app (Algebra.denote .k) b ≤ b := by
    apply Algebra.le_of_app_le
    intro x
    change app (app (Algebra.denote .k) b) x ≤ app b x
    rw [k_apply, hb]
    exact le_sup_left
  have hine : (Algebra.denote (.identity : Term) : Behavior) ≠ ⊥ := by
    intro he
    have ht := congrArg (fun f : Behavior => app f ⊤) he
    rw [identity_apply, bot_apply] at ht
    exact _root_.top_ne_bot ht
  have hdiv : app div (Algebra.denote .identity) ≤ b :=
    closure_le (Algebra.denote .k) hi hk
  rw [div_eq_top_of_ne_bot hine] at hdiv
  exact _root_.le_top.antisymm hdiv

/-- Each finite unfolding still has a failing all-bottom probe. -/
theorem unfold_join_bots (n : Nat) :
    applyList (unfold (Algebra.denote .j) n) (List.replicate n ⊥) = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unfold, List.replicate_succ, applyList, j_apply, sup_bot_eq]
    exact ih

theorem unfold_join_ne_top (n : Nat) : unfold (Algebra.denote .j) n ≠ ⊤ := by
  intro he
  have ht := congrArg (fun f => applyList f (List.replicate n (⊥ : Behavior))) he
  rw [unfold_join_bots, applyList_top] at ht
  exact _root_.bot_ne_top ht

/-- A definable section cannot output only TOP and BOT except by being BOT:
the proper unfoldings of `fixed J = TOP` detect any nonbottom section. -/
theorem admissible_div_iff_bot (t : Behavior) : Algebra.Admissible div t ↔ t = ⊥ := by
  constructor
  · intro hadm
    induction t using Quotient.inductionOn with | h t
    change Algebra.Admissible div (ofCode t) at hadm
    change ofCode t = ⊥
    by_contra ht
    have htop : Converges (.app t .top) :=
      (converges_app_top t).mpr ((converges_iff_ne_bot t).mpr ht)
    have hfixed : Equiv (.fixed .j) .top := by
      apply equiv_of_eq
      change fixed (ofCode .j) = ⊤
      exact fixed_join_eq_top
    have hc := hfixed.2 (.appRight t .hole) htop
    obtain ⟨n, hn⟩ := (fixed_context_iff .j (.appRight t .hole)).mp hc
    have hval : app (ofCode t) (unfold (Algebra.denote .j) n) ≠ ⊥ := by
      rw [show (Algebra.denote (.j : Term) : Behavior) = ofCode .j from rfl,
        unfold_ofCode]
      exact (converges_iff_ne_bot _).mp hn
    have hbound := (Algebra.admissible_iff div (ofCode t)).mp hadm
      (unfold (Algebra.denote .j) n)
    change app div (app (ofCode t) (unfold (Algebra.denote .j) n)) ≤ _ at hbound
    rw [div_eq_top_of_ne_bot hval] at hbound
    exact unfold_join_ne_top n (_root_.le_top.antisymm hbound)
  · rintro rfl
    exact strictness_generated.admissible

theorem admissible_div_pair_le_generated {t : Behavior} (h : Algebra.Admissible div t) :
    Algebra.pair div t ≤ generatedPairs := by
  rw [(admissible_div_iff_bot t).mp h]
  exact strictness_generated.le_generatedPairs

end Hstar.Observation.Behavior
