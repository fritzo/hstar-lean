module

public import Hstar.AApplications
public import Hstar.ContinuationPairs
public import Hstar.PolynomialShape
import Hstar.AReduction
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.CallbackObservations
import Hstar.ExactStrictness
import Hstar.PolynomialCasts
import Hstar.ZeroCompositeDensity
import Mathlib.Order.CompleteLattice.Basic

/-! Box pairs are exact and approximate a specific two-field binder, but
their completed supremum is strictly below A. -/

public section

namespace Hstar.Term

/-- λr s. ⟨r TOP, s BOT⟩. -/
def boxPairCallback : Term := Expr.closeFin
  ((.app (.app (.const .pair) (.app (.var 1) (.const .top)))
    (.app (.var 0) (.const .bottom)) : Expr (Fin 2)).bindFin.bindFin)

/-- λr s. r (K (s TOP)) BOT, a test that separates A from the box family. -/
def boxFamilyTest : Term := Expr.closeFin
  ((.app (.app (.var 1) (.app (.const .k) (.app (.var 0) (.const .top))))
    (.const .bottom) : Expr (Fin 2)).bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

/-- Width `n + 1`: `λb. b TOP … TOP I` and `λx z₀ … zₙ. zₙ x`. -/
def boxPair (n : Nat) : Behavior × Behavior :=
  (Algebra.comp (evalAt (Algebra.denote .identity)) (lowerRaiseIter n).1,
    Algebra.comp (Algebra.denote (Polynomial.constantTerm n)) continuation)

theorem boxPair_retract (n : Nat) (b : Behavior) :
    app (boxPair n).1 b = app (applyList b (List.replicate n ⊤)) (Algebra.denote .identity) := by
  simp only [boxPair, comp_apply, evalAt_apply, lowerRaiseIter_apply]

theorem boxPair_section (n : Nat) (x : Behavior) :
    app (boxPair n).2 x = Polynomial.constant n (app continuation x) := by
  simp only [boxPair, comp_apply, Polynomial.constantTerm_apply]

theorem boxPair_exact (n : Nat) :
    Algebra.comp (boxPair n).1 (boxPair n).2 = (Algebra.denote .identity : Behavior) := by
  apply ext
  intro x
  rw [comp_apply, identity_apply, boxPair_retract, boxPair_section]
  have h := Polynomial.apply_constant_prefix n (app continuation x) (List.replicate n ⊤) []
    List.length_replicate
  simp only [List.append_nil, applyList] at h
  rw [h, continuation_apply, identity_apply]

theorem boxPair_retract_top (n : Nat) : app (boxPair n).1 ⊤ = ⊤ := by
  rw [boxPair_retract, applyList_top, top_apply]

private theorem boxSection_ne_bot (n : Nat) (xs : List Behavior) (hlen : xs.length ≤ n) :
    applyList (app (boxPair n).2 ⊥) xs ≠ ⊥ := by
  intro hb
  rw [boxPair_section] at hb
  let padding := List.replicate (n - xs.length) (⊤ : Behavior)
  have h := Polynomial.apply_constant_prefix n (app continuation (⊥ : Behavior))
    (xs ++ padding) [⊤] (by simp [padding, Nat.add_sub_of_le hlen])
  rw [applyList_append, applyList_append, hb, applyList_bot, applyList_bot] at h
  change (⊥ : Behavior) = app (app continuation ⊥) ⊤ at h
  rw [continuation_apply, top_apply] at h
  exact bot_ne_top h

/-- Replacing TOP by a box of BOT retains any given successful unary callback.
Replay reaches the first use of the section with a finite pending stack. -/
theorem boxSection_observation (f : Behavior) (h : app f ⊤ ≠ ⊥) :
    ∃ n, app f (app (boxPair n).2 ⊥) ≠ ⊥ := by
  induction f using Quotient.inductionOn with | h f
  have hc : Converges (.app f .top) := (converges_iff_ne_bot _).mpr h
  obtain ⟨k, hk⟩ := hc
  obtain ⟨fuel, hfuel⟩ := hk.bounded
  let term : HeadExpr Unit := .app (.const f) (.var ())
  let args : List (HeadExpr Unit) := List.replicate k (.const .top)
  have hreplay : Within fuel (term.instantiate (fun _ => .top))
      (args.map (HeadExpr.instantiate (fun _ => .top))) := by
    simpa only [term, args, HeadExpr.instantiate, List.map_replicate] using hfuel
  obtain ⟨result, _, hexp, _, _, _⟩ := HeadExposure.replay _ _ term args hreplay
  have useExposure (n : Nat) (hn : result.eval (fun _ => app (boxPair n).2 ⊥) ≠ ⊥) :
      app (ofCode f) (app (boxPair n).2 ⊥) ≠ ⊥ := by
    intro hz
    apply hn
    apply le_antisymm ?_ _root_.bot_le
    have hle := hexp.sound (fun _ => app (boxPair n).2 ⊥)
    rw [HeadExpr.evalStack, HeadExpr.eval, HeadExpr.eval, HeadExpr.eval, hz, applyList_bot] at hle
    exact hle
  cases result with
  | top => exact ⟨0, useExposure 0 _root_.top_ne_bot⟩
  | var v rest =>
    refine ⟨rest.length, useExposure rest.length ?_⟩
    exact boxSection_ne_bot _ _ (by simp)

theorem boxPairCallback_apply (r s : Behavior) :
    app (app (Algebra.denote .boxPairCallback) r) s = Algebra.pair (app r ⊤) (app s ⊥) := by
  simp only [Term.boxPairCallback, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_top, denote_bottom]
  rfl

theorem aBind_boxPairCallback : app aConstructor (Algebra.denote .boxPairCallback) =
    Algebra.pair (⊤ : Behavior) ⊤ := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    rw [applyList, boxPairCallback_apply]
    exact pair_mono _root_.le_top _root_.le_top
  · apply le_of_context_ne_bot
    intro c h
    obtain ⟨g, hg⟩ := c.represent
    let f := Algebra.comp g (app (Algebra.denote .pair) (⊤ : Behavior))
    have hf (s : Behavior) : app f s = c.act (Algebra.pair (⊤ : Behavior) s) := by
      rw [comp_apply, hg]
      rfl
    obtain ⟨n, hn⟩ := boxSection_observation f (by rwa [hf])
    rw [hf] at hn
    have hle := aBind_instance_le (Algebra.denote .boxPairCallback) [] (boxPair_exact n).le
    rw [applyList, applyList, boxPairCallback_apply, boxPair_retract_top] at hle
    intro hb
    exact hn (((c.act_mono hle).trans_eq hb).antisymm _root_.bot_le)

theorem boxFamilyTest_apply (r s : Behavior) :
    app (app (Algebra.denote .boxFamilyTest) r) s =
      app (app r (app (Algebra.denote .k) (app s ⊤))) ⊥ := by
  simp only [Term.boxFamilyTest, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_top, denote_bottom]
  rfl

theorem boxFamilyTest_boxPair (n : Nat) :
    app (Algebra.pair (boxPair n).1 (boxPair n).2) (Algebra.denote .boxFamilyTest) = ⊥ := by
  rw [pair_apply, boxFamilyTest_apply, boxPair_retract, boxPair_section]
  cases n with
  | zero =>
    rw [List.replicate_zero, applyList, k_apply]
    exact continuation_apply ⊤ ⊥ |>.trans (bot_apply ⊤)
  | succ n =>
    rw [List.replicate_succ, applyList, k_apply]
    have h := Polynomial.apply_constant_prefix (n + 1) (app continuation (⊤ : Behavior))
      (List.replicate n ⊤ ++ [Algebra.denote .identity]) [⊥] (by simp)
    rw [applyList_append, applyList_append] at h
    change app (app (applyList (Polynomial.constant (n + 1) (app continuation ⊤))
      (List.replicate n ⊤)) (Algebra.denote .identity)) ⊥ = app (app continuation ⊤) ⊥ at h
    rw [h, continuation_apply, bot_apply]

theorem boxFamilyTest_aConstructor : app aConstructor (Algebra.denote .boxFamilyTest) = ⊤ := by
  apply aBind_top_of_instance _ [] lower_raise_pair.le
  rw [applyList, boxFamilyTest_apply, lower_apply, k_apply]
  exact k_apply _ _

end Hstar.Observation.Behavior

namespace Hstar.Observation.Completion

def boxPairs : Completion := ⨆ n : Nat,
  embed (Algebra.pair (Behavior.boxPair n).1 (Behavior.boxPair n).2)

theorem boxPairs_le_A : boxPairs ≤ A := by
  apply iSup_le
  intro n
  exact le_sSup ⟨_, _, (Behavior.boxPair_exact n).le, rfl⟩

theorem boxPairs_lt_A : boxPairs < A := by
  let test := [Code.ofTerm .boxFamilyTest]
  have htest (p : Behavior) : test ∈ p.traces ↔
      Behavior.app p (Algebra.denote .boxFamilyTest) ≠ ⊥ := by
    rw [Behavior.trace_iff_applyList_ne_bot]
    change Behavior.app p (Behavior.ofCode (Code.ofTerm .boxFamilyTest)) ≠ ⊥ ↔ _
    rfl
  apply lt_of_le_not_ge boxPairs_le_A
  intro h
  have ha : test ∈ A.carrier := by
    rw [← aConstructor_eq_A]
    change test ∈ Behavior.aConstructor.traces
    exact (htest _).mpr (Behavior.boxFamilyTest_aConstructor.symm ▸ _root_.top_ne_bot)
  have hb := h ha
  change ∃ c ∈ Set.range (fun n => embed (Algebra.pair (Behavior.boxPair n).1
    (Behavior.boxPair n).2)), test ∈ c.carrier at hb
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hb
  exact (htest _).mp hn (Behavior.boxFamilyTest_boxPair n)

end Hstar.Observation.Completion
