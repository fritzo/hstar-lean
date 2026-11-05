module

public import Hstar.ExactCallbacks
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.PermutationReconstruction
import Hstar.StrictPairCompleteness
import Hstar.TypeClashes

/-!
# Exact approximation of DIV/BOT in finite callbacks

One shared arity suffices for every occurrence of the pair in a finite
normal callback. The retraction applies its input to n TOPs, and its exact
section is a stack of n K's. The section is bounded below by BOT, so its
additional behavior cannot invalidate a successful observation.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def lowerRaiseIter : Nat → PairData
  | 0 => (Algebra.denote .identity, Algebra.denote .identity)
  | n + 1 => composePair (lower, raise) (lowerRaiseIter n)

theorem lowerRaiseIter_generated (n : Nat) : GeneratedPair (lowerRaiseIter n) := by
  induction n with
  | zero => exact identity_pair_generated
  | succ n ih => exact lower_raise_generated.comp ih

theorem lowerRaiseIter_exact (n : Nat) :
    Algebra.comp (lowerRaiseIter n).1 (lowerRaiseIter n).2 = Algebra.denote .identity := by
  induction n with
  | zero => exact Algebra.identity_comp _
  | succ n ih => exact exact_composePair _ _ lower_raise_pair ih

theorem lowerRaiseIter_apply (n : Nat) (x : Behavior) :
    app (lowerRaiseIter n).1 x = applyList x (List.replicate n ⊤) := by
  induction n with
  | zero => exact identity_apply x
  | succ n ih =>
    change app (Algebra.comp lower (lowerRaiseIter n).1) x = _
    rw [comp_apply, lower_apply, ih, List.replicate_succ', applyList_append]
    rfl

theorem app_top_ne_bot {f : Behavior} (hf : f ≠ ⊥) : app f ⊤ ≠ ⊥ := by
  intro hb
  apply hf
  apply le_antisymm ?_ _root_.bot_le
  apply Algebra.le_of_app_le
  intro x
  change app f x ≤ app (⊥ : Behavior) x
  rw [bot_apply]
  exact (app_mono le_rfl (_root_.le_top : x ≤ ⊤)).trans_eq hb

inductive StrictAtom where
  | bot
  | retraction
  | top

def strictAtomValue (r : Behavior) : StrictAtom → Behavior
  | .bot => ⊥
  | .retraction => r
  | .top => ⊤

def strictAtomEnv {m : Nat} (labels : Fin m → StrictAtom) (r : Behavior) : Fin m → Behavior :=
  fun i => strictAtomValue r (labels i)

theorem strictAtomEnv_extend {m : Nat} (labels : Fin m → StrictAtom) (r : Behavior) :
    strictAtomEnv (Fin.cases .top labels) r = Fin.cases ⊤ (strictAtomEnv labels r) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Both arity budgets are uniform over the entire callback tree. -/
theorem strict_callback_approx (fuel : Nat) {m : Nat} (b : Bohm m)
    (hw : b.weight ≤ fuel) (labels : Fin m → StrictAtom)
    (hobs : b.denote (strictAtomEnv labels div) ≠ ⊥)
    (n k : Nat) (hn : fuel ≤ n) (hk : fuel ≤ k) :
    applyList (b.denote (strictAtomEnv labels (lowerRaiseIter n).1)) (List.replicate k ⊤) = ⊤ := by
  induction fuel generalizing m b k with
  | zero => have hp := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => exact False.elim (hobs (Bohm.denote_bot _))
    | top => rw [Bohm.denote_top, applyList_top]
    | join a b =>
      have hwa : a.weight ≤ fuel := by change a.weight + b.weight + 1 ≤ fuel + 1 at hw; omega
      have hwb : b.weight ≤ fuel := by change a.weight + b.weight + 1 ≤ fuel + 1 at hw; omega
      by_cases ha : a.denote (strictAtomEnv labels div) = ⊥
      · have hb : b.denote (strictAtomEnv labels div) ≠ ⊥ := by
          simpa only [Bohm.denote_join, ha, bot_sup_eq] using hobs
        have hh := ih b hwb labels hb k (by omega) (by omega)
        apply _root_.le_top.antisymm
        exact hh.symm.le.trans (applyList_mono
          (by rw [Bohm.denote_join]; exact le_sup_right) _)
      · have hh := ih a hwa labels ha k (by omega) (by omega)
        apply _root_.le_top.antisymm
        exact hh.symm.le.trans (applyList_mono
          (by rw [Bohm.denote_join]; exact le_sup_left) _)
    | lam b =>
      have hb := app_top_ne_bot hobs
      rw [Bohm.denote_lam_apply, ← strictAtomEnv_extend] at hb
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, applyList, Bohm.denote_lam_apply, ← strictAtomEnv_extend]
        exact ih b (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
          (Fin.cases .top labels) hb k (by omega) (by omega)
    | kon b =>
      have hb := app_top_ne_bot hobs
      rw [Bohm.denote_kon_apply] at hb
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, applyList, Bohm.denote_kon_apply]
        exact ih b (by change b.weight + 1 ≤ fuel + 1 at hw; omega) labels hb k (by omega) (by omega)
    | head v bs =>
      rw [Bohm.denote_head_values] at hobs ⊢
      cases hv : labels v with
      | bot =>
        have he : strictAtomEnv labels div v = ⊥ := by simp only [strictAtomEnv, hv, strictAtomValue]
        rw [he, applyList_bot] at hobs
        exact False.elim (hobs rfl)
      | top =>
        have he : strictAtomEnv labels (lowerRaiseIter n).1 v = ⊤ := by
          simp only [strictAtomEnv, hv, strictAtomValue]
        rw [he, applyList_top, applyList_top]
      | retraction =>
        have hes : strictAtomEnv labels div v = div := by simp only [strictAtomEnv, hv, strictAtomValue]
        have het : strictAtomEnv labels (lowerRaiseIter n).1 v = (lowerRaiseIter n).1 := by
          simp only [strictAtomEnv, hv, strictAtomValue]
        rw [hes] at hobs
        rw [het]
        cases bs with
        | nil =>
          cases k with
          | zero => have hp := (Bohm.head v BohmArgs.nil).weight_pos; omega
          | succ k =>
            change applyList (app (lowerRaiseIter n).1 ⊤) (List.replicate k ⊤) = ⊤
            rw [lowerRaiseIter_apply, applyList_top, applyList_top]
        | cons a as =>
          have ha : a.denote (strictAtomEnv labels div) ≠ ⊥ := by
            intro hb
            apply hobs
            change applyList (app div (a.denote (strictAtomEnv labels div))) (as.values _) = ⊥
            rw [hb, div_bot, applyList_bot]
          have hwa : a.weight ≤ fuel := by
            change a.weight + as.weight + 1 + 1 ≤ fuel + 1 at hw
            omega
          have hh := ih a hwa labels ha n (by omega) (by omega)
          change applyList (applyList (app (lowerRaiseIter n).1 (a.denote _)) (as.values _))
            (List.replicate k ⊤) = ⊤
          rw [lowerRaiseIter_apply, hh, applyList_top, applyList_top]

/-- A finite callback succeeding at DIV/BOT has a literal exact generated witness. -/
theorem div_bot_exact_callback (b : Bohm 2) (hobs : b.denote (pairEnv div ⊥) ≠ ⊥) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      b.denote (pairEnv p.1 p.2) ≠ ⊥ := by
  let labels : Fin 2 → StrictAtom := Fin.cases .bot (Fin.cases .retraction Fin.elim0)
  have he : strictAtomEnv labels div = pairEnv div ⊥ := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  let p := lowerRaiseIter b.weight
  have hh := strict_callback_approx b.weight b le_rfl labels (he ▸ hobs) b.weight b.weight le_rfl le_rfl
  have hpos : b.denote (strictAtomEnv labels p.1) ≠ ⊥ := by
    intro hb
    rw [hb, applyList_bot] at hh
    exact bot_ne_top hh
  refine ⟨p, lowerRaiseIter_generated _, lowerRaiseIter_exact _, ?_⟩
  intro hb
  apply hpos
  apply le_antisymm ?_ _root_.bot_le
  apply (LambdaKappa.denote_mono_env b.toLambda ?_).trans_eq hb
  intro i
  refine Fin.cases _root_.bot_le (fun j => ?_) i
  exact Fin.cases le_rfl (fun k => Fin.elim0 k) j

theorem exactMayCovered_retraction_head {b : Bohm 2} (bs : BohmArgs 2)
    (hb : b.denote (pairEnv div ⊥) ≠ ⊥) :
    ExactMayCovered (fun r s => (Bohm.head 1 (.cons b bs)).denote (pairEnv r s)) := by
  intro _ _ _ _
  apply div_bot_exact_callback
  rw [Bohm.denote_head_values]
  change applyList (app div (b.denote (pairEnv div ⊥))) _ ≠ ⊥
  rw [div_eq_top_of_ne_bot hb, applyList_top]
  exact _root_.top_ne_bot

theorem exactMayCovered_retraction_value :
    ExactMayCovered (fun r s => (Bohm.head 1 .nil).denote (pairEnv r s)) := by
  intro _ _ _ _
  refine ⟨(Algebra.denote .identity, Algebra.denote .identity), identity_pair_generated,
    Algebra.identity_comp _, ?_⟩
  change (Algebra.denote .identity : Behavior) ≠ ⊥
  intro h
  have hh := congrArg (fun f : Behavior => app f ⊤) h
  rw [identity_apply, bot_apply] at hh
  exact bot_ne_top hh.symm

end Hstar.Observation.Behavior
