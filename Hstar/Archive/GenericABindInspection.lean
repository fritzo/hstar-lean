module

public import Hstar.GenericABind.Reducer
import Hstar.GenericABind.Approximation
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.ContextualLaws
public import Hstar.GenericABind.Counterexamples
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.RetractionOrder

/-! Publishing an open inspection's rejection, and the scope and arity
needed when reading back a head exposure. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

/-- During a rejection search, an ambient head can be blocked by supplying
BOT. A successful TOP derivation in this instance suffices for the equation
at every ambient depth. -/
theorem contextual_retract_top_of_bottom_instance {n next last : Nat}
    (a : Nat) (m : Expr n)
    (live : LiveAt next ((.atom (.retract a) : Expr 0).app
      (m.subst (fun _ => .code .bot))))
    (run : Exposes next ((.atom (.retract a) : Expr 0).app
      (m.subst (fun _ => .code .bot))) [] last .top) :
    let t := Expr.app (.atom (.retract a)) m
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  classical
  refine ⟨contextual_le_top _, ?_⟩
  obtain ⟨lower, plan⟩ := run.field_plan (fun _ _ h => pair_le_aConstructor h) live (.nil _)
  let tests : Nat → Tests := fun budget =>
    if h : lower ≤ budget then (plan budget h (fun _ => false)).choose else []
  have safe (budget : Nat) (h : lower ≤ budget) : (tests budget).Safe budget := by
    simpa only [tests, dite_eq_left h] using (plan budget h (fun _ => false)).choose_spec.1.safe
  apply less_of_enlarged_realizations assigned_dominance lower tests safe
  intro budget ts h hs env
  let r := (ts ++ tests budget).realize budget
  let atoms := atomValue budget r (fun _ => false)
  have hfit := (Tests.realize_fits hs).right
  have replay : Replay aConstructor budget (tests budget) (fun _ => false)
      ((Expr.atom (.retract a)).app (m.subst (fun _ => .code .bot))) [] .top := by
    simpa only [tests, dite_eq_left h] using (plan budget h (fun _ => false)).choose_spec.2
  have htop := replay r hfit []
  change (⊤ : Behavior) ≤ ((Expr.atom (.retract a)).app
    (m.subst (fun _ => .code .bot))).denote atoms Fin.elim0 at htop
  dsimp only
  rw [Expr.denote_code]
  refine htop.trans ?_
  rw [Expr.denote_app, Expr.denote_app, Expr.denote_atom, Expr.denote_atom, Expr.denote_subst]
  apply app_mono le_rfl
  apply Expr.denote_mono_env
  intro i
  rw [Expr.denote_code]
  exact _root_.bot_le

theorem contextual_retract_reject_open {n next last : Nat} (a : Nat) (m : Expr n)
    (ha : a < next) (hm : LiveAt next m) {h : Head}
    (run : Exposes next (m.subst (fun _ => .code .bot)) [] last h)
    (reject : ¬ h.matches a) :
    let t := Expr.app (.atom (.retract a)) m
    Less t (.code .top) ∧ Less (.code .top) t :=
  contextual_retract_top_of_bottom_instance a m
    (.app (.atom _ ha) (hm.subst _ (fun _ => .code _))) (.app (.mismatch run reject))

/-- Finite matching alternatives with pair scopes retained in both readbacks. -/
inductive MatchingAlternatives (a : Nat) : Nat → Type where
  | bottom {n : Nat} : MatchingAlternatives a n
  | spine {n k : Nat} (payload : Expr (n + k)) (fields : Fin k → Expr (n + k)) :
      MatchingAlternatives a n
  | join {n : Nat} (left right : MatchingAlternatives a n) : MatchingAlternatives a n
  | bind {n : Nat} (body : MatchingAlternatives a (n + 2)) : MatchingAlternatives a n

def MatchingAlternatives.operand {a n : Nat} : MatchingAlternatives a n → Expr n
  | .bottom => .code (.ofTerm .bottom)
  | .spine payload fields => sectionSpine a payload fields
  | .join left right => left.operand.join right.operand
  | .bind body => body.operand.bind

def MatchingAlternatives.result {a n : Nat} : MatchingAlternatives a n → Expr n
  | .bottom => .code (.ofTerm .bottom)
  | .spine payload fields => spineResult payload fields
  | .join left right => left.result.join right.result
  | .bind body => body.result.bind

theorem MatchingAlternatives.correct {a n : Nat} (alternatives : MatchingAlternatives a n) :
    let source := Expr.app (.atom (.retract a)) alternatives.operand
    Less source alternatives.result ∧ Less alternatives.result source := by
  dsimp only
  induction alternatives with
  | bottom => exact contextual_retraction_bottom a
  | spine payload fields => exact contextual_retract_sectionSpine a payload fields
  | join left right hl hr =>
    have h := contextual_retraction_join a left.operand right.operand
    exact ⟨h.1.trans (hl.1.join hr.1), (hl.2.join hr.2).trans h.2⟩
  | bind body ih =>
    have h := contextual_retract_bind a body.operand
    exact ⟨h.1.trans ih.1.bind, ih.2.bind.trans h.2⟩

def scopedInspectionOperand : Expr 1 :=
  .bind (.app (.atom (.sec 0)) (.app (.var 0) (.var 2)))

theorem scopedInspection_retract_eq_top :
    let t := Expr.app (.atom (.retract 0)) scopedInspectionOperand
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  let payload : Expr 3 := .app (.var 0) (.var 2)
  have hfloat := contextual_retract_bind 0 ((Expr.atom (.sec 0)).app payload)
  have hc := contextual_cancellation 0 payload
  have ht := contextual_bind_section_head (n := 1) [.var 2]
  exact ⟨contextual_le_top _, ht.2.trans (hc.2.bind.trans hfloat.2)⟩

/-- With an ambient variable occurring only in the payload, the single
matching alternative opens a local pair. Reading the payload back with the
local section as a live atom instead of retaining its binder changes the
result, even at the BOT closing instance. -/
theorem open_inspection_unscoped_payload_false :
    let m := scopedInspectionOperand.subst (fun _ => .code .bot)
    (∀ x : Expr 0,
      let operand := scopedInspectionOperand.subst (fun _ => x)
      let h : Head := ⟨[], some (.sec 0), [(.atom (.sec 2) : Expr 0).app x]⟩
      Exposes 2 operand [] 3 h ∧
        ∀ last q, Exposes 2 operand [] last q → last = 3 ∧ q = h) ∧
      ¬ Less (retract 0 m) (sectionBot 2) := by
  dsimp only
  constructor
  · intro x
    have he : ((x.rename Fin.succ).rename Fin.succ).openPair 2 = x := by
      simp only [Expr.openPair, Expr.subst_after_rename]
      have h : (fun i : Fin 0 => Fin.cases (.atom (.sec 2)) (fun _ => .atom (.retract 2))
          (i.succ.succ)) = Expr.var := funext (fun i => Fin.elim0 i)
      rw [h, Expr.subst_identity]
    have exposure {last : Nat} {head : Head} :
        Exposes 2 (scopedInspectionOperand.subst (fun _ => x)) [] last head ↔
          Exposes 3 (.app (.atom (.sec 0)) (.app (.atom (.sec 2)) x)) [] last head := by
      change Exposes 2 (.bind _) [] last head ↔ _
      constructor
      · intro run
        cases run with
        | bind run =>
          change Exposes 3 (.app (.atom (.sec 0))
            (.app (.atom (.sec 2)) (((x.rename Fin.succ).rename Fin.succ).openPair 2))) [] last head at run
          rwa [he] at run
      · intro run
        apply Exposes.bind
        change Exposes 3 (.app (.atom (.sec 0))
          (.app (.atom (.sec 2)) (((x.rename Fin.succ).rename Fin.succ).openPair 2))) [] last head
        rwa [he]
    refine ⟨exposure.mpr (.app (.atom (by intro i hi; cases hi))), ?_⟩
    intro last q run
    have run := exposure.mp run
    cases run with
    | app run =>
      cases run
      exact ⟨rfl, rfl⟩
  · intro h
    exact (local_context_lemma_false 2).2
      ((scopedInspection_retract_eq_top.2.closing_subst (fun _ => .code .bot)).trans h)

def freshSectionArityBody : Expr 1 :=
  (.lam (.var 0) : Expr 1).app
    (.lam (((Expr.atom (.sec 0)).app (.code .bot)).app (.var 1) |>.app (.var 0)))

/-- Counting the arguments of the fresh-section readback alone gives a
false rejection when that readback retains a lambda. -/
theorem fresh_section_arity_without_lambdas_false :
    let b := freshSectionArityBody
    let opened := b.subst (fun _ => sectionBot 1)
    let readback := ((ReducerState.start opened).reduce 12).state.readback
    let spine := splitSpine (exprSize readback) 0 readback
    readback =
      .lam (((Expr.atom (.sec 0)).app (.code .bot)).app ((sectionBot 1).rename Fin.elim0)
        |>.app (.var 0)) ∧
    spine.binders = 1 ∧ spine.head = .atom (.sec 0) ∧ spine.args.length = 3 ∧
    ¬ Observes (retract 0 b.lam) ∧
    ¬ Less (.code .top) (retract 0 b.lam) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have heta : Less freshSectionArityBody.lam (sectionBot 0) ∧
      Less (sectionBot 0) freshSectionArityBody.lam := by
    apply contextual_eq_of_denote assigned_dominance
    intro atoms env
    apply Behavior.ext
    intro x
    apply Behavior.ext
    intro y
    simp only [freshSectionArityBody, sectionBot, Expr.denote_lam_apply, Expr.denote_app,
      Expr.denote_atom, Expr.denote_code, Expr.denote_var, Fin.cases_zero]
    rfl
  have hbot : ¬ Observes (retract 0 freshSectionArityBody.lam) := fun h =>
    retract_sectionBot_not_converges 0 _ (((Less.refl (.atom (.retract 0))).app heta.1).observes h)
  exact ⟨hbot, fun h => hbot (h.observes ⟨0, .top, .top⟩)⟩

/-- The explicitly peeled lambdas receive consecutive, fresh sections of
BOT. Any lambdas exposed later are still present in the head witness. -/
inductive SealedLambdas : Nat → Expr 0 → Nat → Nat → Expr 0 → Prop where
  | nil (next : Nat) (t : Expr 0) : SealedLambdas next t 0 next t
  | cons {next count supply : Nat} {b : Expr 1} {sealed : Expr 0} :
      SealedLambdas (next + 1) (b.beta (.testSection next)) count supply sealed →
      SealedLambdas next b.lam (count + 1) supply sealed

private def Head.matchesWith (h : Head) (extra a : Nat) : Prop :=
  h.atom = some (.sec a) ∧ h.args.length = extra + h.binders.length + 1

theorem SealedLambdas.unseal {next count supply last : Nat} {t sealed : Expr 0} {h : Head}
    (steps : SealedLambdas next t count supply sealed) (live : LiveAt next t)
    (run : Exposes supply sealed [] last h) (a : Nat) (ha : a < next) :
    ∃ original, Exposes next t [] last original ∧
      original.binders.length = count + h.binders.length ∧
      (original.matches a ↔ h.atom = some (.sec a) ∧ h.args.length = count + h.binders.length + 1) := by
  suffices result : ∀ extra,
      ∃ original, Exposes next t [] last original ∧
        original.binders.length = count + h.binders.length ∧
        (original.matchesWith extra a ↔ h.matchesWith (extra + count) a) by
    simpa only [Head.matchesWith, Head.matches, Nat.zero_add] using result 0
  induction steps with
  | nil => exact fun _ => ⟨h, run, by simp, by simp⟩
  | @cons next count supply b sealed _ ih =>
    cases live with
    | lam hb =>
      have hsection : LiveAt (next + 1) (Expr.testSection next : Expr 0) :=
        .app (.atom _ (Nat.lt_succ_self _)) (.code _)
      intro extra
      obtain ⟨inner, hi, hbcount, halign⟩ :=
        ih ((hb.weaken (Nat.le_succ _)).beta hsection) run (ha.trans (Nat.lt_succ_self _)) (extra + 1)
      obtain ⟨original, ho, hinj⟩ := hi.unseal hb
      have hlen : original.binders.length = inner.binders.length := by
        rw [← hinj, Head.injectRigid_binders]
      refine ⟨original.withBinder next, .lambda ho, ?_, ?_⟩
      · simp only [Head.withBinder, List.length_cons, hlen, hbcount]
        omega
      · have hagree : original.matchesWith (extra + 1) a ↔ inner.matchesWith (extra + 1) a := by
          rw [← hinj]
          unfold Head.matchesWith Head.injectRigid
          split
          · rename_i hr
            simp [hr, Nat.ne_of_gt ha]
          · simp
        have hi' : (original.withBinder next).matchesWith extra a ↔
            original.matchesWith (extra + 1) a := by
          simp only [Head.matchesWith, Head.withBinder, List.length_cons]
          rw [show extra + (original.binders.length + 1) = extra + 1 + original.binders.length by omega]
        rw [hi', hagree, halign, show extra + 1 + count = extra + (count + 1) by omega]

/-- A mismatch after sealing is a reusable rejection. The arity check
counts the sealed lambdas and the residual nominal binders. -/
theorem contextual_retract_reject_sealed {n next count supply last : Nat} {sealed : Expr 0}
    (a : Nat) (m : Expr n) (ha : a < next) (hm : LiveAt next m) {h : Head}
    (steps : SealedLambdas next (m.subst (fun _ => .code .bot)) count supply sealed)
    (run : Exposes supply sealed [] last h)
    (reject : h.atom ≠ some (.sec a) ∨ h.args.length ≠ count + h.binders.length + 1) :
    let t := Expr.app (.atom (.retract a)) m
    Less t (.code .top) ∧ Less (.code .top) t := by
  obtain ⟨original, hr, _, he⟩ := steps.unseal (hm.subst _ (fun _ => .code _)) run a ha
  exact contextual_retract_reject_open a m ha hm hr (fun hs =>
    reject.elim (fun hn => hn (he.mp hs).1) (fun hn => hn (he.mp hs).2))

end Hstar.GenericABind
