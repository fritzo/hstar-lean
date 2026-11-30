module

public import Hstar.GenericABind.RetractionOrder
import Hstar.GenericABind.Complete
import Hstar.GenericABind.PayloadScope
import Hstar.GenericABind.ProjectionDenote
import Hstar.GenericABind.Approximation
public import Hstar.GenericABind.Dominance
import Hstar.GenericABind.Relabel
import Hstar.GenericABind.SectionTop
import Hstar.GenericABind.ContextualLaws

/-! Contextual greatest-lower-bound characterization of the live
retraction. A balanced input can be replaced by the section of its
retraction inside any closing context. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code Within HeadExpr)
open Observation.Behavior

private def retractInput (a : Nat) (m : Expr 0) : Expr 0 :=
  (.atom (.retract a) : Expr 0).app m

private def sectionRetraction (a : Nat) (m : Expr 0) : Expr 0 :=
  (.atom (.sec a) : Expr 0).app (retractInput a m)

private theorem projectedPayloads_change {ps : List PairChoice} {env env' : CodeAssignment}
    {base a : Nat} {m : Expr 0} {p : Code}
    (hp : p ∈ projectedPayloads ps env base a m)
    (he : ∀ atom, atom.index < base → env' atom = env atom) :
    p ∈ projectedPayloads ps env' base a m := by
  obtain ⟨mid, bs, payload, fields, world, hr, hl, hadm, hagree, hp⟩ := hp
  exact ⟨mid, bs, payload, fields, world, hr, hl, hadm,
    fun atom ha => (hagree atom ha).trans (he atom ha).symm, hp⟩

private inductive Reconstruction (base a : Nat) (m : Expr 0) (ps : List PairChoice)
    (env : CodeAssignment) : Expr 0 → Code → Prop where
  | rebuild {c} : AssignedCode ps env m c → Reconstruction base a m ps env (sectionRetraction a m) c
  | payload {c} : c ∈ projectedPayloads ps env base a m → Reconstruction base a m ps env (retractInput a m) c

private def reconstructionExtension (base a : Nat) (m : Expr 0)
    (hm : LiveAt base m) (ha : a < base) : ProjectionExtension where
  base := base
  project := Reconstruction base a m
  live := by
    intro ps env t c h
    cases h with
    | rebuild => exact .app (.atom _ ha) (.app (.atom _ ha) hm)
    | payload => exact .app (.atom _ ha) hm
  change := by
    intro ps env env' t c h agree
    cases h with
    | rebuild hp => exact .rebuild (hp.change (Nat.zero_le _) hm agree)
    | payload hp => exact .payload (projectedPayloads_change hp agree)

private theorem reconstruction_replay {base a : Nat} {m : Expr 0}
    (hm : LiveAt base m) (ha : a < base) (hbal : BalancedInputAt a base m)
    (fuel : Nat) (ordinary : OrdinaryReplayAt (reconstructionExtension base a m hm ha) fuel) :
    PrimitiveReplayAt (reconstructionExtension base a m hm ha) fuel := by
  intro ps env hadm next t c args cs pad hbase ht hargs hp hs hw
  change base ≤ next at hbase
  change Reconstruction base a m ps env t c at hp
  cases hp with
  | rebuild hmCode =>
    obtain ⟨p, hp, k, hk, hr⟩ := (replay_and_forwarding fuel).2.2 ps env hadm base a m c
      (cs ++ pad) (Nat.zero_le _) ha hm hmCode hbal hw
    cases hr with
    | app hr =>
      have hp' : ScopedAssignedCode (reconstructionExtension base a m hm ha) ps env (retractInput a m) p :=
        .primitive (Reconstruction.payload hp)
      refine ⟨next, ⟨[], some (.sec a), retractInput a m :: args⟩, ?_, Or.inr ?_⟩
      · exact .app (.atom (by intro i hi; cases hi))
      · exact ⟨⟨.sec a, rfl, env, hadm, fun _ _ => rfl, [], pad, rfl, .nil, p :: cs,
          .cons hp' hs, _, le_replayLimit_of_lt (by omega) _ _, hr⟩⟩
  | payload hp =>
    obtain ⟨mid, bs, payload, fields, world, hr, hl, hadm', agree, hproj⟩ :=
      projectedPayloads_weaken hp hadm hm ha hbase
    have hscope := hr.live (hm.weaken hbase) (.nil _)
    have hhead : HeadProjection (reconstructionExtension base a m hm ha) ps world (payload.round bs) c := by
      rcases hproj.head with h | h
      · exact h.embed
      · exact h.elim
    obtain ⟨last, h, he, replay⟩ := ordinary ps world hadm' mid _ c args cs pad
      (hbase.trans hscope.advance) (hscope.args.head.round _) (hargs.weaken hscope.advance) hhead
      (ScopedAssignedCode.change_stack hs hbase hargs agree) hw
    exact ⟨last, h, .app (.payload hr hl he), replay.lower hscope.advance agree⟩

private theorem Context.reconstruction_templates {base a : Nat} {m : Expr 0}
    (hm : LiveAt base m) (ha : a < base) (ps : List PairChoice) (env : CodeAssignment)
    {n : Nat} (c : Context 0 n) :
    ∃ p, CodeProjection ps env (c.fill m) p ∧
      ScopedCodeProjection (reconstructionExtension base a m hm ha) ps env
        (c.fill (sectionRetraction a m)) p := by
  induction c with
  | hole =>
    obtain ⟨p, hp⟩ := CodeProjection.exists_template ps env m
    let ext := reconstructionExtension base a m hm ha
    have ht : ScopedCodeProjection ext ps env ((sectionRetraction a m).rename (Fin.elim0 : Fin 0 → Fin 0))
        (.const (p.instantiate Fin.elim0)) :=
      .primitive (Reconstruction.rebuild (.ofProjection hp))
    have hsrc := ScopedCodeProjection.frozen (extra := ProjectionExtension.empty) (n := 0) hp
    rw [Expr.rename_closed_zero] at ht hsrc
    exact ⟨_, hsrc, ht⟩
  | appLeft c x ih =>
    obtain ⟨p, hs, ht⟩ := ih
    obtain ⟨q, hq⟩ := CodeProjection.exists_template ps env x
    exact ⟨_, .app hs hq, .app ht hq.embed⟩
  | appRight x c ih =>
    obtain ⟨p, hs, ht⟩ := ih
    obtain ⟨q, hq⟩ := CodeProjection.exists_template ps env x
    exact ⟨_, .app hq hs, .app hq.embed ht⟩
  | joinLeft c x ih =>
    obtain ⟨p, hs, ht⟩ := ih
    obtain ⟨q, hq⟩ := CodeProjection.exists_template ps env x
    exact ⟨_, .join hs hq, .join ht hq.embed⟩
  | joinRight x c ih =>
    obtain ⟨p, hs, ht⟩ := ih
    obtain ⟨q, hq⟩ := CodeProjection.exists_template ps env x
    exact ⟨_, .join hq hs, .join hq.embed ht⟩
  | lam c ih =>
    obtain ⟨p, hs, ht⟩ := ih
    exact ⟨_, .lam hs, .lam ht⟩
  | bind c ih =>
    obtain ⟨p, hs, ht⟩ := ih
    exact ⟨_, .bind hs, .bind ht⟩

theorem contextual_retraction_unit_of_balanced {base a : Nat} {m : Expr 0}
    (hm : LiveAt base m) (ha : a < base) (hbal : BalancedInputAt a base m) :
    Less m ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app m)) := by
  rintro c ⟨last, head, run⟩
  obtain ⟨b, ts, hs, hpos⟩ := run.realized (fun _ _ h => pair_le_aConstructor h) (LiveAt.of_bound le_rfl) (.nil _)
  let atoms := atomValue b (ts.realize b) (fun _ => false)
  obtain ⟨ps, hchoice⟩ := (c.fill m).denote_finite_choice atoms Fin.elim0 hpos
  classical
  have repr (a : Atom) : ∃ c : Code, ofCode c = atoms a :=
    Quotient.inductionOn (atoms a) (fun c => ⟨c, rfl⟩)
  choose env henv using repr
  have hadm : CodeAssignment.Admissible env := by
    intro a
    rw [henv, henv]
    exact (ts.realize_exact hs a).le
  obtain ⟨p, hp, hp'⟩ := c.reconstruction_templates hm ha ps env
  have hvalue : ofCode (p.instantiate Fin.elim0) = (c.fill m).denoteWith (PairChoice.joinValue ps) atoms Fin.elim0 := by
    have he : (fun i : Fin 0 => ofCode (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [← HeadExpr.eval_instantiate, he, hp.eval]
    congr 1
    exact funext henv
  have hconv := (converges_iff_ne_bot _).mpr (hvalue ▸ hchoice)
  obtain ⟨pad, hpad⟩ := hconv
  obtain ⟨fuel, hw⟩ := hpad.bounded
  let t := c.fill (sectionRetraction a m)
  let next := max base t.nameBound
  have ht : LiveAt next t := LiveAt.of_bound (Nat.le_max_right _ _)
  obtain ⟨last, head, hr, _⟩ := (scoped_replay_and_forwarding _ (reconstruction_replay hm ha hbal) fuel).1
    ps env hadm next t _ [] [] (List.replicate pad .top) (Nat.le_max_left _ _) ht (.nil _)
    (.ofProjection hp') .nil hw
  exact converges_rebase ht (LiveAt.of_bound le_rfl) ⟨last, head, hr⟩

/-- The section of the live retraction dominates every closed input,
including inputs that use live names. -/
theorem contextual_retraction_unit_closed (a : Nat) (m : Expr 0) :
    Less m ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app m)) := by
  classical
  by_cases hz : ¬ Observes m
  · exact (contextual_le_bot_of_diverges hz).trans (contextual_bot_le _)
  let next := max (a + 1) m.nameBound
  have ha : a < next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hm : LiveAt next m := LiveAt.of_bound (Nat.le_max_right _ _)
  have ht : LiveAt next (retractInput a m) := .app (.atom _ ha) hm
  by_cases htop : ∃ last, Exposes next (retractInput a m) [] last .top
  · obtain ⟨last, hr⟩ := htop
    exact (contextual_le_top m).trans ((contextual_section_top a).2.trans
      ((Less.refl _).app (top_le_of_exposes ht hr)))
  have hbal : BalancedInputAt a next m := by
    refine ⟨converges_rebase (LiveAt.of_bound le_rfl) hm (not_not.mp hz), ?_, ?_⟩
    · intro last h hr
      by_contra hmis
      exact htop ⟨last, .app (.mismatch hr hmis)⟩
    · rintro mid bs payload fields i arg name hr hl hf hn ⟨last, hb⟩
      exact htop ⟨last, .app (.forwarding hr hl hf hn hb)⟩
  exact contextual_retraction_unit_of_balanced hm ha hbal

theorem contextual_retraction_adjunction (a : Nat) (m x : Expr 0) :
    Less ((Expr.atom (.retract a)).app m) x ↔ Less m ((Expr.atom (.sec a)).app x) :=
  ⟨fun h => (contextual_retraction_unit_closed a m).trans ((Less.refl _).app h),
    contextual_retraction_lower_bound⟩

theorem retractionInfimum (a : Nat) (m : Expr 0) : RetractionInfimum a m :=
  retractionInfimum_of_unit (contextual_retraction_unit_closed a m)

theorem retraction_top_of_no_section_upper_bound {a : Nat} {m : Expr 0}
    (h : ¬ ∃ x : Expr 0, Less m ((Expr.atom (.sec a)).app x)) :
    Less ((Expr.atom (.retract a)).app m) (.code .top) ∧
      Less (.code .top) ((Expr.atom (.retract a)).app m) :=
  ⟨contextual_le_top _, (retractionInfimum a m).2 _ (fun x hx => (h ⟨x, hx⟩).elim)⟩

theorem greatest_left_inverse_pointwise (a : Nat) (f : Expr 0)
    (hf : ∀ x : Expr 0, Less (f.app ((Expr.atom (.sec a)).app x)) x) (m : Expr 0) :
    Less (f.app m) ((Expr.atom (.retract a)).app m) :=
  (retractionInfimum a m).2 _ (fun x hx => ((Less.refl f).app hx).trans (hf x))

end Hstar.GenericABind
