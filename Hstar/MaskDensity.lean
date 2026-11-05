module

public import Hstar.PairHeadState
public import Hstar.MaskRank
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.CallbackObservations
import Hstar.MaskObservation
import Hstar.PairApproximation
import Hstar.ZeroCompositeDensity

/-!
# Joint observation density of finite hereditary eta masks

Masking both fields retains every whole Church-pair observation at all
sufficient depths and preserves admissibility. This is a quantitative
context-density result, not generated-pair completeness. Normalization of
the masked compositions remains a separate, unproved obligation.
-/

@[expose] public section

namespace Hstar

def Term.etaMask : Nat → Term
  | 0 => .comp .k .push
  | n + 1 => .comp (.app .b (etaMask n)) (.app .cb (etaMask n))

namespace Observation.Behavior

theorem denote_etaMask (n : Nat) : (Algebra.denote (Term.etaMask n) : Behavior) = etaMask n := by
  induction n with
  | zero =>
    change Algebra.comp (Algebra.denote .k) push = (constantMaskPair 1).2
    apply ext
    intro f
    apply ext
    intro x
    rw [comp_apply, k_apply, push_apply, constantMaskPair_section_succ]
    exact (identity_apply _).symm
  | succ n ih =>
    change Algebra.comp (app (Algebra.denote .b) (Algebra.denote (Term.etaMask n)))
      (app (Algebra.denote .cb) (Algebra.denote (Term.etaMask n))) = etaMask (n + 1)
    rw [ih]
    rfl

theorem etaMask_apply_le (n : Nat) (f : Behavior) : app (etaMask n) f ≤ f := by
  simpa only [identity_apply] using app_mono (etaMask_rank n).le_identity (le_rfl : f ≤ f)

theorem etaMask_pair_admissible (n : Nat) {r sec : Behavior} (h : Algebra.Admissible r sec) :
    Algebra.Admissible (app (etaMask n) r) (app (etaMask n) sec) :=
  Algebra.admissible_mono h (etaMask_apply_le n r) (etaMask_apply_le n sec)

end Behavior

theorem Within.rankedMask_state {fuel : Nat} (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (r sec : Code)
    (hsource : Within fuel (t.instantiate (pairCodeEnv r sec))
      (args.map (HeadExpr.instantiate (pairCodeEnv r sec))))
    (p : Behavior) (hp : Behavior.MaskRank (3 * fuel) p) :
    t.evalStack (Behavior.pairEnv (Behavior.app p (Behavior.ofCode r))
      (Behavior.app p (Behavior.ofCode sec))) args = ⊤ := by
  let env : Fin 2 → Behavior := fun i => Behavior.app p (Behavior.ofCode (pairCodeEnv r sec i))
  have he (i : Fin 2) : MaskReplace (3 * fuel) (pairCodeEnv r sec i) (env i) :=
    .mask hp (.refl _)
  have hs : List.Forall₂ (MaskReplace (3 * fuel))
      (args.map (HeadExpr.instantiate (pairCodeEnv r sec))) (args.map (HeadExpr.eval env)) := by
    clear hsource
    induction args with
    | nil => exact .nil
    | cons a args ih => exact .cons (MaskReplace.eval he a) ih
  have hh := Within.mask_observe fuel hsource (MaskReplace.eval he t) hs
  have henv : env = Behavior.pairEnv (Behavior.app p (Behavior.ofCode r))
      (Behavior.app p (Behavior.ofCode sec)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rwa [henv] at hh

theorem Within.etaMask_state {fuel : Nat} (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (r sec : Code)
    (hsource : Within fuel (t.instantiate (pairCodeEnv r sec))
      (args.map (HeadExpr.instantiate (pairCodeEnv r sec))))
    (n : Nat) (hn : 3 * fuel ≤ n) :
    t.evalStack (Behavior.pairEnv (Behavior.app (Behavior.etaMask n) (Behavior.ofCode r))
      (Behavior.app (Behavior.etaMask n) (Behavior.ofCode sec))) args = ⊤ :=
  Within.rankedMask_state t args r sec hsource (Behavior.etaMask n)
    ((Behavior.etaMask_rank n).antitone hn)

namespace Behavior

/-- Every duplicated observation is retained at every sufficiently large
depth, with the same mask used at every occurrence of both fields. -/
theorem rankedMask_pair_context {r sec : Behavior} (c : Context)
    (hsource : c.act (Algebra.pair r sec) ≠ ⊥) :
    ∃ N : Nat, ∀ p : Behavior, MaskRank N p →
      c.act (Algebra.pair (app p r) (app p sec)) ≠ ⊥ := by
  obtain ⟨f, hf⟩ := c.pair_callback
  have hpos : app (app f r) sec ≠ ⊥ := by rwa [hf]
  induction f using Quotient.inductionOn with | h code
  induction r using Quotient.inductionOn with | h r
  induction sec using Quotient.inductionOn with | h sec
  have hn : ofCode (.app (.app code r) sec) ≠ ⊥ := hpos
  obtain ⟨arity, ha⟩ := (converges_iff_ne_bot _).mpr hn
  obtain ⟨fuel, hobs⟩ := ha.bounded
  let t : HeadExpr (Fin 2) := .app (.app (.const code) (.var 1)) (.var 0)
  let args : List (HeadExpr (Fin 2)) := List.replicate arity (.const .top)
  have hargs : args.map (HeadExpr.instantiate (pairCodeEnv r sec)) = List.replicate arity .top := by
    simp only [args, List.map_replicate, HeadExpr.instantiate]
  refine ⟨3 * fuel, ?_⟩
  intro p hp
  have he := Within.rankedMask_state t args r sec (by simpa only [t, HeadExpr.instantiate,
    pairCodeEnv_zero, pairCodeEnv_one, hargs] using hobs) p hp
  have ht : t.eval (pairEnv (app p (ofCode r)) (app p (ofCode sec))) =
      c.act (Algebra.pair (app p (ofCode r)) (app p (ofCode sec))) := by
    change app (app (ofCode code) _) _ = _
    exact hf _ _
  intro hz
  change c.act (Algebra.pair (app p (ofCode r)) (app p (ofCode sec))) = ⊥ at hz
  change applyList (t.eval _) _ = ⊤ at he
  rw [ht, hz, applyList_bot] at he
  exact bot_ne_top he

theorem etaMask_pair_context {r sec : Behavior} (c : Context)
    (hsource : c.act (Algebra.pair r sec) ≠ ⊥) :
    ∃ N : Nat, ∀ n, N ≤ n → c.act (Algebra.pair (app (etaMask n) r) (app (etaMask n) sec)) ≠ ⊥ := by
  obtain ⟨N, hN⟩ := rankedMask_pair_context c hsource
  exact ⟨N, fun n hn => hN (etaMask n) ((etaMask_rank n).antitone hn)⟩

theorem etaMask_pair_context_iff {r sec : Behavior} (c : Context) :
    c.act (Algebra.pair r sec) ≠ ⊥ ↔
      ∃ n : Nat, c.act (Algebra.pair (app (etaMask n) r) (app (etaMask n) sec)) ≠ ⊥ := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := etaMask_pair_context c h
    exact ⟨N, hN N le_rfl⟩
  · rintro ⟨n, hn⟩
    intro hz
    have hb := c.act_mono (pair_mono (etaMask_apply_le n r) (etaMask_apply_le n sec))
    exact hn ((hb.trans_eq hz).antisymm _root_.bot_le)

end Behavior

theorem Context.fold_appLeft_act (args : List Code) (c : Context) (f : Behavior) :
    (args.foldl Context.appLeft c).act f = Behavior.applyList (c.act f) (args.map Behavior.ofCode) := by
  induction args generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change (xs.foldl Context.appLeft (.appLeft c x)).act f = _
    rw [ih]
    rfl

namespace Completion

/-- Arbitrarily deep masks suffice for the specified completed supremum.
The remaining admissibility condition is semantic; this is not an effective
enumeration or a finite witness for A. -/
theorem A_eq_sSup_etaMasked (depth : Nat) : A = sSup {c | ∃ (r sec : Behavior) (n : Nat),
    Algebra.Admissible r sec ∧ depth ≤ n ∧
      c = embed (Algebra.pair (Behavior.app (Behavior.etaMask n) r) (Behavior.app (Behavior.etaMask n) sec))} := by
  apply le_antisymm
  · intro args ha
    obtain ⟨r, sec, hadm, hp⟩ := (mem_A args).mp ha
    let c : Context := args.foldl Context.appLeft .hole
    have hc (f : Behavior) : c.act f = Behavior.applyList f (args.map Behavior.ofCode) :=
      Context.fold_appLeft_act args .hole f
    have hn : c.act (Algebra.pair r sec) ≠ ⊥ := by
      rw [hc]
      exact (Behavior.trace_iff_applyList_ne_bot _ args).mp hp
    obtain ⟨N, hN⟩ := Behavior.etaMask_pair_context c hn
    let n := N + depth
    have hpos := hN n (by omega)
    have htrace : args ∈ (Algebra.pair (Behavior.app (Behavior.etaMask n) r)
        (Behavior.app (Behavior.etaMask n) sec)).traces := by
      apply (Behavior.trace_iff_applyList_ne_bot _ args).mpr
      rwa [hc] at hpos
    exact ⟨embed _, ⟨r, sec, n, hadm, by omega, rfl⟩, htrace⟩
  · apply sSup_le
    rintro _ ⟨r, sec, n, hadm, _, rfl⟩
    exact le_sSup ⟨_, _, Behavior.etaMask_pair_admissible n hadm, rfl⟩

end Completion
end Observation
end Hstar
