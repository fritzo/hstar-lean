module

import Hstar.GenericABindProjection
import Hstar.GenericABindRelabel
import Hstar.GenericABindApproximation
import Hstar.BohmStrictness
import Hstar.GenericABindAssignedOrder
import Hstar.GenericABindFullAdequacy
import Hstar.GenericABindRetractionOrder
import Hstar.PairJoinObstruction
public import Hstar.GenericABindCounterexamples
public import Mathlib.Tactic.ToAdditive
import Hstar.GenericABindFastPaths

/-! A recursive matching operand can require infinitely many head
responses. The example has no ambient head and opens no local pair. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

def delay {n : Nat} (p : Expr n) : Expr n := (.code .k : Expr n).app p

def delayed : Nat → Expr 0
  | 0 => .code .ident
  | n + 1 => delay (delayed n)

def enumerationStep (a : Nat) : Expr 0 :=
  .lam (.lam (((Expr.atom (.sec a)).app (.var 0)).join
    (((Expr.var 1).app (.var 1)).app (delay (.var 0)))))

private def enumerationBody (a : Nat) : Expr 1 :=
  ((Expr.atom (.sec a)).app (.var 0)).join
    (((enumerationStep a).rename Fin.elim0 |>.app ((enumerationStep a).rename Fin.elim0)).app (delay (.var 0)))

def enumerationAt (a i : Nat) : Expr 0 :=
  ((enumerationStep a).app (enumerationStep a)).app (delayed i)

/-- This operand produces only matching spines, with unboundedly many
different finite payloads. -/
def matchingEnumeration (a : Nat) : Expr 0 := enumerationAt a 0

private theorem enumeration_beta (a : Nat) :
    (show Expr 1 from .lam (((Expr.atom (.sec a)).app (.var 0)).join
      (((Expr.var 1).app (.var 1)).app (delay (.var 0))))).beta (enumerationStep a) =
      (enumerationBody a).lam := by
  rw [enumerationBody]
  rfl

private theorem enumeration_body_beta (a i : Nat) :
    (enumerationBody a).beta (delayed i) =
      ((Expr.atom (.sec a)).app (delayed i)).join (enumerationAt a (i + 1)) := by
  simp only [enumerationBody, Expr.beta, Expr.subst, Expr.subst_closed,
    delay, delayed, enumerationAt]
  rfl

private inductive EnumerationState (a : Nat) : Expr 0 → List (Expr 0) → Prop where
  | start (i : Nat) : EnumerationState a (enumerationAt a i) []
  | peel (i : Nat) : EnumerationState a ((enumerationStep a).app (enumerationStep a)) [delayed i]
  | call (i : Nat) : EnumerationState a (enumerationStep a) [enumerationStep a, delayed i]
  | recur (i : Nat) : EnumerationState a (enumerationBody a).lam [delayed i]
  | choice (i : Nat) : EnumerationState a
      (((Expr.atom (.sec a)).app (delayed i)).join (enumerationAt a (i + 1))) []
  | emit (i : Nat) : EnumerationState a ((Expr.atom (.sec a)).app (delayed i)) []
  | sectionHead (i : Nat) : EnumerationState a (.atom (.sec a)) [delayed i]

private theorem enumeration_exposure {a next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (state : EnumerationState a t xs) :
    ∃ i, last = next ∧ h = ⟨[], some (.sec a), [delayed i]⟩ := by
  revert state
  refine Exposes.rec (motive_1 := fun next t xs last h _ => EnumerationState a t xs →
    ∃ i, last = next ∧ h = ⟨[], some (.sec a), [delayed i]⟩)
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ hs
    cases hs
  · intro _ _ _ _ hs
    cases hs with
    | sectionHead i => exact ⟨i, rfl, rfl⟩
  · intro _ _ _ _ _ _ _ ih hs
    cases hs with
    | start i => exact ih (.peel i)
    | peel i => exact ih (.call i)
    | emit i => exact ih (.sectionHead i)
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ ih hs
    cases hs with
    | choice i => exact ih (.emit i)
  · intro _ _ _ _ _ _ _ ih hs
    cases hs with
    | choice i => exact ih (.start (i + 1))
  · intro _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ ih hs
    cases hs with
    | call i => exact ih ((enumeration_beta a).symm ▸ EnumerationState.recur i)
    | recur i => exact ih ((enumeration_body_beta a i).symm ▸ EnumerationState.choice i)
  · intro _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    cases hs
  · intros
    trivial
  · intros
    trivial

private theorem enumeration_step_exposes {next a i last : Nat} {h : Head}
    (run : Exposes next (((Expr.atom (.sec a)).app (delayed i)).join (enumerationAt a (i + 1))) [] last h) :
    Exposes next (enumerationAt a i) [] last h := by
  apply Exposes.app
  apply Exposes.app
  refine Exposes.beta (x := enumerationStep a) ?_
  rw [enumeration_beta]
  apply Exposes.beta
  rwa [enumeration_body_beta]

private theorem enumeration_reaches (a next start i : Nat) :
    Exposes next (enumerationAt a start) [] next ⟨[], some (.sec a), [delayed (start + i)]⟩ := by
  induction i generalizing start with
  | zero =>
    exact enumeration_step_exposes (.joinLeft (.app (.atom (by intro b h; cases h))))
  | succ i ih =>
    apply enumeration_step_exposes
    apply Exposes.joinRight
    simpa only [Nat.add_right_comm, Nat.add_assoc] using ih (start + 1)

private theorem delayed_apply (atoms : Atom → Behavior) (n : Nat) (x : Behavior) :
    app ((delayed (n + 1)).evalClosed atoms) x = (delayed n).evalClosed atoms := by
  exact Behavior.k_apply _ _

private theorem enumeration_denote (atoms : Atom → Behavior) (a i : Nat) :
    (enumerationAt a i).evalClosed atoms =
      app (atoms (.sec a)) ((delayed i).evalClosed atoms) ⊔ (enumerationAt a (i + 1)).evalClosed atoms := by
  change (((enumerationStep a).app (enumerationStep a)).app (delayed i)).denote atoms Fin.elim0 = _
  have hb : ((enumerationStep a).app (enumerationStep a)).denote atoms Fin.elim0 =
      (enumerationBody a).lam.denote atoms Fin.elim0 := by
    have h := congrArg (Expr.denote atoms Fin.elim0) (enumeration_beta a)
    rw [Expr.denote_beta] at h
    exact h
  rw [Expr.denote_app, hb, ← Expr.denote_beta, enumeration_body_beta, Expr.denote_join,
    Expr.denote_app, Expr.denote_atom]
  rfl

private theorem enumeration_denote_branch (atoms : Atom → Behavior) (a start i : Nat) :
    app (atoms (.sec a)) ((delayed (start + i)).evalClosed atoms) ≤
      (enumerationAt a start).evalClosed atoms := by
  induction i generalizing start with
  | zero =>
    rw [Nat.add_zero, enumeration_denote]
    exact le_sup_left
  | succ i ih =>
    rw [enumeration_denote, show start + (i + 1) = start + 1 + i by omega]
    exact (ih (start + 1)).trans le_sup_right

private theorem delayed_exact_stack (atoms : Atom → Behavior) (args : List Behavior) :
    applyList ((delayed args.length).evalClosed atoms) args = Algebra.denote .identity := by
  induction args with
  | nil =>
    rw [List.length_nil, delayed, Expr.evalClosed, Expr.denote_code, applyList]
    exact primitive_i_eq
  | cons x xs ih =>
    rw [List.length_cons, applyList, delayed_apply]
    exact ih

/-- The entire recursive operand has TOP as its contextual retraction.
This is a semantic readback of this example, including observations of
arbitrarily delayed responses. -/
theorem matchingEnumeration_retract_top (a : Nat) :
    Less (retract a (matchingEnumeration a)) (.code .top) ∧
      Less (.code .top) (retract a (matchingEnumeration a)) := by
  refine ⟨contextual_le_top _, ?_⟩
  apply less_of_exact_assignment assigned_dominance
  intro atoms h env
  have e : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  rw [Expr.denote_code]
  change (⊤ : Behavior) ≤ app (atoms (.retract a)) ((matchingEnumeration a).evalClosed atoms)
  apply (traces_le_iff _ _).mp
  intro args _
  apply (trace_iff_applyList_ne_bot _ _).mpr
  have dom := app_mono (le_refl (atoms (.retract a)))
    (enumeration_denote_branch atoms a 0 (args.map ofCode).length)
  rw [Nat.zero_add, ← Behavior.comp_apply, h a, Behavior.identity_apply] at dom
  have hs := applyList_mono dom (args.map ofCode)
  rw [delayed_exact_stack] at hs
  intro hz
  exact identity_ne_bot ((hs.trans_eq hz).antisymm _root_.bot_le)

private theorem delayed_fails (atoms : Atom → Behavior) (i count : Nat) (h : i < count) :
    applyList ((delayed i).evalClosed atoms) (List.replicate count ⊥) = ⊥ := by
  induction i generalizing count with
  | zero =>
    cases count with
    | zero => omega
    | succ count =>
      simp only [delayed, List.replicate_succ, applyList, Expr.evalClosed, Expr.denote_code, primitive_i_eq,
        Behavior.identity_apply, applyList_bot]
  | succ i ih =>
    cases count with
    | zero => omega
    | succ count =>
      rw [List.replicate_succ, applyList, delayed_apply]
      exact ih count (by omega)

private theorem delayed_survives (next i : Nat) :
    Exposes next (delayed i) (List.replicate i (.code .bot) ++ [.code .top]) next .top := by
  induction i with
  | zero => exact .i .top
  | succ i ih => exact .app (.k ih)

private theorem delayed_round_nil (i : Nat) : (delayed i).round [] = delayed i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [delayed, delay, Expr.round, ih]

/-- Every head is a matching section with no binders, so its response is its
payload. Any finite collection of these responses loses an observation of
the retraction, even with the same live name throughout. -/
theorem matching_readback_no_finite_cover (a : Nat) :
    (∀ last h, Exposes (a + 1) (matchingEnumeration a) [] last h → h.matches a ∧ h.binders = []) ∧
    ∀ (responses : List (Expr 0)),
      (∀ p ∈ responses, ∃ last, Exposes (a + 1) (matchingEnumeration a) [] last ⟨[], some (.sec a), [p]⟩) →
      ¬ Less (retract a (matchingEnumeration a))
        (responses.foldr Expr.join (.code .bot)) := by
  constructor
  · intro last h hr
    obtain ⟨i, _, rfl⟩ := enumeration_exposure hr (.start 0)
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · intro responses hresp hle
    have bound : ∃ count, ∀ p ∈ responses, ∃ i < count, p = delayed i := by
      clear hle
      induction responses with
      | nil => exact ⟨0, by simp⟩
      | cons p ps ih =>
        obtain ⟨last, hp⟩ := hresp p (by simp)
        obtain ⟨i, _, he⟩ := enumeration_exposure hp (.start 0)
        have hp' : p = delayed i := List.cons.inj (congrArg Head.args he) |>.1
        obtain ⟨count, hc⟩ := ih (fun q hq => hresp q (by simp [hq]))
        refine ⟨max (i + 1) count, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨i, by omega, hp'⟩
        · obtain ⟨j, hj, rfl⟩ := hc q hq
          exact ⟨j, by omega, rfl⟩
    obtain ⟨count, hc⟩ := bound
    let args : List (Expr 0) := List.replicate count (.code .bot) ++ [.code .top]
    have hgood : Exposes (a + 1) (retract a (matchingEnumeration a)) args (a + 1) .top := by
      apply Exposes.app
      apply Exposes.payload
        (by simpa only [matchingEnumeration, Nat.zero_add] using enumeration_reaches a (a + 1) 0 count) rfl
      rw [delayed_round_nil]
      exact delayed_survives (a + 1) count
    have live : LiveAt (a + 1) (args.foldl Expr.app (retract a (matchingEnumeration a))) := by
      have initial : LiveAt (a + 1) (retract a (matchingEnumeration a)) := by
        apply LiveAt.of_bound
        simp [retract, matchingEnumeration, enumerationAt, enumerationStep, delayed, delay, Expr.nameBound]
      have hs : LiveStack (a + 1) args := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        · rw [List.eq_of_mem_replicate h]
          exact .code _
        · rw [List.mem_singleton.mp h]
          exact .code _
      generalize hargs : args = xs at hs ⊢
      clear hargs
      suffices ∀ t : Expr 0, LiveAt (a + 1) t → LiveAt (a + 1) (xs.foldl Expr.app t) by
        exact this _ initial
      induction xs with
      | nil => exact fun _ h => h
      | cons x xs ih => exact fun t h => ih hs.tail (t.app x) (.app h hs.head)
    have hobs := converges_rebase live (LiveAt.of_bound le_rfl)
      ⟨_, _, (exposes_foldl_app _ _ [] _).mpr (by simpa only [List.append_nil] using hgood)⟩
    have hzero (atoms : Atom → Behavior) :
        (args.foldl Expr.app (responses.foldr Expr.join (.code .bot))).evalClosed atoms = ⊥ := by
      simp only [Expr.evalClosed, Expr.denote_foldl_app, args, List.map_append, List.map_replicate,
        List.map_cons, List.map_nil, Expr.denote_code, applyList_append]
      change app (applyList ((responses.foldr Expr.join (.code .bot)).evalClosed atoms)
        (List.replicate count ⊥)) ⊤ = ⊥
      have killed : applyList ((responses.foldr Expr.join (.code .bot)).evalClosed atoms)
          (List.replicate count ⊥) = ⊥ := by
        clear hresp hle hobs
        induction responses with
        | nil =>
          rw [List.foldr_nil, Expr.evalClosed, Expr.denote_code]
          exact applyList_bot _
        | cons p ps ih =>
          obtain ⟨i, hi, rfl⟩ := hc p (by simp)
          rw [List.foldr_cons, Expr.evalClosed, Expr.denote_join, applyList_sup]
          change applyList ((delayed i).evalClosed atoms) _ ⊔
            applyList ((ps.foldr Expr.join (.code .bot)).evalClosed atoms) _ = _
          rw [delayed_fails atoms i count hi, ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)), sup_idem]
      rw [killed, bot_apply]
    obtain ⟨last, head, run⟩ := hle.applicative args hobs
    obtain ⟨budget, tests, _, success⟩ := run.realized (fun _ _ h => pair_le_aConstructor h)
      (LiveAt.of_bound le_rfl) (.nil _)
    exact success (hzero (atomValue budget (tests.realize budget) (fun _ => false)))

end Hstar.GenericABind
