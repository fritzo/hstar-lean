module

public import Hstar.GenericABindReplayFields
import Hstar.GenericABindApproximation
import Hstar.UnionProjection
import Hstar.GenericABindChoiceClock
import Hstar.ClockedStrictness
import Mathlib.Data.List.Forall2

/-! Concrete-to-generic replay. At a balanced retraction, smaller
input probes produce a pointwise cover by sections of nominal
payloads. The union projection retains the original continuation. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

private theorem pad_replay {extra : ProjectionExtension} {ps : List PairChoice} (fuel : Nat)
    (c : Code) (full : List Code) (hfull : arity c ≤ full.length)
    (saturated : ∀ (env : CodeAssignment) (next : Nat) (args : List (Expr 0)) (cs pad : List Code),
      env.Admissible → extra.base ≤ next → LiveStack next args → List.Forall₂ (ScopedAssignedCode extra ps env) args cs →
      arity c ≤ args.length → full = cs ++ pad →
      ∃ last h, Exposes next (.code c) args last h ∧ ReplayResult extra ps env next (fuel - 1) pad h)
    (env : CodeAssignment) (hadm : env.Admissible) (next : Nat)
    (args : List (Expr 0)) (cs pad : List Code) (hbase : extra.base ≤ next) (ht : LiveStack next args)
    (hs : List.Forall₂ (ScopedAssignedCode extra ps env) args cs) (he : full = cs ++ pad) :
    ∃ last h, Exposes next (.code c) args last h ∧ ReplayResult extra ps env next (fuel - 1) pad h := by
  induction pad generalizing next env args cs with
  | nil =>
    apply saturated env next args cs [] hadm hbase ht hs ?_ he
    simpa only [he, List.append_nil, hs.length_eq] using hfull
  | cons x pad ih =>
    by_cases henough : arity c ≤ args.length
    · exact saturated env next args cs (x :: pad) hadm hbase ht hs henough he
    · let env' := env.rigid next x
      have agree := env.rigid_agree next x
      have ht' := (ht.weaken (Nat.le_succ next)).append
        (.cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _))
      have hp : ScopedAssignedCode extra ps env' (.atom (.rigid next)) x := by
        simpa only [env', CodeAssignment.rigid, ite_true] using
          ScopedAssignedCode.atom (ps := ps) (env := env') (.rigid next)
      have hs' := List.rel_append (ScopedAssignedCode.change_stack hs hbase ht agree) (.cons hp .nil)
      obtain ⟨last, h, hr, hr'⟩ := ih env' (env.rigid_admissible hadm next x) (next + 1)
        (args ++ [.atom (.rigid next)]) (cs ++ [x]) (hbase.trans (Nat.le_succ _)) ht' hs'
        (by simpa only [List.append_assoc, List.singleton_append] using he)
      exact ⟨last, h.withBinder next, .etaCode (Nat.lt_of_not_ge henough) hr, hr'.withBinder⟩

private theorem atom_replay {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} (hadm : env.Admissible)
    {next fuel : Nat} {a : Atom} {args : List (Expr 0)} {cs pad : List Code}
    (hbare : ∀ i, a = .retract i → args = [])
    (hs : List.Forall₂ (ScopedAssignedCode extra ps env) args cs)
    (run : Within fuel (env a) (cs ++ pad)) :
    ∃ last h, Exposes next (.atom a) args last h ∧
      ReplayResult extra ps env next (replayLimit args h fuel) pad h := by
  refine ⟨next, ⟨[], some a, args⟩, .atom hbare, Or.inr ?_⟩
  exact ⟨⟨a, rfl, env, hadm, fun _ _ => rfl, [], pad, rfl, .nil, cs, hs, fuel, by cases args <;> simp [replayLimit], run⟩⟩

private theorem head_replay_ordinary {extra : ProjectionExtension} (fuel : Nat)
    (smaller : ∀ k < fuel, ReplayAt extra k)
    (sections : ∀ k < fuel, SectionReplayAt extra k) : OrdinaryReplayAt extra fuel := by
  intro ps env hadm next t c args cs pad hbase ht hargs hp hs hw
  have lift_pad (hr : ∃ last h, Exposes next t args last h ∧ ReplayResult extra ps env next (fuel - 1) pad h) :
      ∃ last h, Exposes next t args last h ∧ ReplayResult extra ps env next (replayLimit args h fuel) pad h := by
    obtain ⟨last, h, he, hr⟩ := hr
    exact ⟨last, h, he, hr.weaken (sub_le_replayLimit _ _ _)⟩
  cases hp with
  | atom a =>
    cases a with
    | rigid a => exact atom_replay hadm (by intro i he; cases he) hs hw
    | sec a => exact atom_replay hadm (by intro i he; cases he) hs hw
    | retract a =>
      cases hs with
      | nil => exact atom_replay hadm (by intros; rfl) .nil hw
      | @cons x c xs cs hx hxs =>
        change Within fuel (env (.retract a)) (c :: (cs ++ pad)) at hw
        classical
        by_cases hmis : ∃ mid h, Exposes next x [] mid h ∧ ¬ h.matches a
        · obtain ⟨mid, h, he, hn⟩ := hmis
          exact ⟨mid, .top, .mismatch he hn, Or.inl (Or.inl rfl)⟩
        by_cases hbad : ∃ (mid : Nat) (z : List Nat) (payload : Expr 0)
            (fields : List (Expr 0)) (i : Nat) (arg : Expr 0) (name last : Nat),
            Exposes next x [] mid ⟨z, some (.sec a), payload :: fields⟩ ∧
            fields.length = z.length ∧ fields[i]? = some arg ∧ z[i]? = some name ∧
            BadForward mid (arg.round (z.filter (· != name))) name last
        · obtain ⟨mid, z, payload, fields, i, arg, name, last, he, hl, hf, hn, hb⟩ := hbad
          exact ⟨last, .top, .forwarding he hl hf hn hb, Or.inl (Or.inl rfl)⟩
        obtain ⟨arity, cost, hlt, hrun⟩ := admissible_head_argument_cost _ _ (hadm a) hw
        obtain ⟨last, head, hexp, _⟩ := smaller cost hlt ps env hadm next x c [] []
          (List.replicate arity .top) hbase hargs.head (.nil _) hx .nil hrun
        have hbal : BalancedInputAt a next x := by
          refine ⟨⟨last, head, hexp⟩, ?_, ?_⟩
          · intro last h he
            by_contra hn
            exact hmis ⟨last, h, he, hn⟩
          · rintro mid z payload fields i arg name he hl hf hn ⟨last, hb⟩
            exact hbad ⟨mid, z, payload, fields, i, arg, name, last, he, hl, hf, hn, hb⟩
        have ha : a < next := by cases ht with | atom _ h => exact h
        obtain ⟨pCode, hp, pCost, hcost, hrun⟩ := admissible_section_profile_cost
          (payloads := scopedProjectedPayloads extra ps env next a x) (hadm a)
          (fun k hk probes hr => sections k hk ps env hadm next a x c probes hbase ha hargs.head hx hbal hr)
          hw
        obtain ⟨mid, bs, payload, fields, world, he, hl, ha', agree, hp'⟩ := hp
        have hscope := he.live hargs.head (.nil _)
        obtain ⟨last, head, hr, hr'⟩ := smaller pCost hcost ps world ha' mid (payload.round bs)
          pCode xs cs pad (hbase.trans hscope.advance) (hscope.args.head.round _) (hargs.tail.weaken hscope.advance) hp'
          (ScopedAssignedCode.change_stack hxs hbase hargs.tail agree) hrun
        have hh := (hr'.lower hscope.advance agree).weaken
          (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt hcost (x :: xs) head))
        exact ⟨last, head, .payload he hl hr, hh⟩
  | constructorCode =>
    cases hs with
    | nil =>
      refine ⟨_, _, genericA_head next, Or.inl (Or.inr ⟨next, le_rfl, rfl⟩)⟩
    | @cons x c xs cs hx hxs =>
      change Within fuel (.ofTerm (PairChoice.joinTerm ps)) (c :: (cs ++ pad)) at hw
      obtain ⟨choice, _, cost, hcost, hr⟩ := pair_choice_head_cost ps hw
      let env' := env.choose next choice
      have hworld := env.choose_agree next choice
      have hretract : ScopedAssignedCode extra ps env' (.atom (.retract next)) (.ofTerm choice.retractionTerm) := by
        simpa only [env', CodeAssignment.choose, ite_true, PairChoice.codes] using
          ScopedAssignedCode.atom (ps := ps) (env := env') (.retract next)
      have hsec : ScopedAssignedCode extra ps env' (.atom (.sec next)) (.ofTerm choice.sectionTerm) := by
        simpa only [env', CodeAssignment.choose, ite_true, PairChoice.codes] using
          ScopedAssignedCode.atom (ps := ps) (env := env') (.sec next)
      have hscope : LiveStack (next + 1) (.atom (.retract next) :: .atom (.sec next) :: xs) :=
        .cons (.atom _ (Nat.lt_succ_self _))
          (.cons (.atom _ (Nat.lt_succ_self _)) (hargs.tail.weaken (Nat.le_succ _)))
      obtain ⟨last, head, he, he'⟩ := smaller cost hcost ps env'
        (env.choose_admissible hadm next choice) (next + 1) x c _ _ pad
        (hbase.trans (Nat.le_succ _)) (hargs.head.weaken (Nat.le_succ _)) hscope (hx.change hbase hargs.head hworld)
        (.cons hretract (.cons hsec (ScopedAssignedCode.change_stack hxs hbase hargs.tail hworld))) hr
      have hh := (he'.lower (Nat.le_succ next) hworld).weaken
        (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt hcost (x :: xs) head))
      exact ⟨last, head, genericA_apply_head he, hh⟩
  | app hf hx =>
    cases ht with
    | app htf htx =>
      cases hw with
      | app h =>
        obtain ⟨last, head, hr, hr'⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
          hbase htf (.cons htx hargs) hf (.cons hx hs) h
        exact ⟨last, head, .app hr, hr'.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (Nat.lt_succ_self _) _ _))⟩
  | join hf hx =>
    cases ht with
    | join htf htx =>
      cases hw with
      | app hw =>
        cases hw with
        | app hw =>
          cases hw with
          | j_left hw =>
            obtain ⟨last, head, hr, hr'⟩ := smaller _ (by omega) ps env hadm next _ _ _ _ pad
              hbase htf hargs hf hs hw
            exact ⟨last, head, .joinLeft hr, hr'.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (by omega) _ _))⟩
          | j_right hw =>
            obtain ⟨last, head, hr, hr'⟩ := smaller _ (by omega) ps env hadm next _ _ _ _ pad
              hbase htx hargs hx hs hw
            exact ⟨last, head, .joinRight hr, hr'.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (by omega) _ _))⟩
  | @lam body p hp =>
    cases ht with
    | lam hb =>
      cases hs with
      | nil =>
        cases pad with
        | nil => exact (p.abstract_no_head Fin.elim0 hw).elim
        | cons x pad =>
          obtain ⟨k, hk, hr⟩ := p.abstract_head_cost Fin.elim0 x hw
          let env' := env.rigid next x
          have agree := env.rigid_agree next x
          have hpx : ScopedAssignedCode extra ps env' (.atom (.rigid next)) x := by
            simpa only [env', CodeAssignment.rigid, ite_true] using
              ScopedAssignedCode.atom (ps := ps) (env := env') (.rigid next)
          obtain ⟨last, head, he, hres⟩ := smaller k hk ps env' (env.rigid_admissible hadm next x)
            (next + 1) _ _ [] [] pad (hbase.trans (Nat.le_succ _)) ((hb.weaken (Nat.le_succ _)).beta (.atom _ (Nat.lt_succ_self _)))
            (.nil _) ((hp.change hbase hb agree).beta hpx) .nil hr
          exact ⟨last, head.withBinder next, .lambda he,
            hres.withBinder.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (by omega) _ _))⟩
      | @cons x c xs cs hx hxs =>
        obtain ⟨k, hk, hr⟩ := p.abstract_head_cost Fin.elim0 c hw
        obtain ⟨last, head, he, hres⟩ := smaller k hk ps env hadm next _ _ _ _ pad
          hbase (hb.beta hargs.head) hargs.tail (hp.beta hx) hxs hr
        exact ⟨last, head, .beta he, hres.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (by omega) _ _))⟩
  | @bind body p hp =>
    cases ht with
    | bind hb =>
      cases hw with
      | app hw =>
        obtain ⟨choice, _, cost, hcost, hr⟩ := pair_choice_head_cost ps hw
        obtain ⟨k, hk, hr⟩ := p.abstract.abstract_head_cost Fin.elim0 (.ofTerm choice.retractionTerm) hr
        obtain ⟨l, hl, hr⟩ := p.abstract_head_cost (Fin.cases (.ofTerm choice.retractionTerm) Fin.elim0)
          (.ofTerm choice.sectionTerm) hr
        let env' := env.choose next choice
        have agree := env.choose_agree next choice
        have hb' := (hp.change hbase hb agree).openPair next
        simp only [CodeAssignment.choose, ite_true, PairChoice.codes] at hb'
        obtain ⟨last, head, he, hres⟩ := smaller l (by omega) ps env' (env.choose_admissible hadm next choice)
          (next + 1) _ _ _ _ pad (hbase.trans (Nat.le_succ _)) hb.openPair (hargs.weaken (Nat.le_succ _)) hb'
          (ScopedAssignedCode.change_stack hs hbase hargs agree) hr
        exact ⟨last, head, .bind he, (hres.lower (Nat.le_succ _) agree).weaken
          (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (by omega) _ _))⟩
  | code c =>
    generalize hfull : cs ++ pad = full at hw
    have he := hfull.symm
    clear hfull
    cases hw with
    | top => exact ⟨next, .top, .top, Or.inl (Or.inl rfl)⟩
    | app h =>
      obtain ⟨last, head, hr, hr'⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase (.code _) (.cons (.code _) hargs) (.code _) (.cons (.code _) hs)
        (by simpa only [he, List.cons_append] using h)
      exact ⟨last, head, .codeApp hr, hr'.weaken (Nat.le_trans (replayLimit_le _ _ _) (le_replayLimit_of_lt (Nat.lt_succ_self _) _ _))⟩
    | s h =>
      refine lift_pad (pad_replay _ .s _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase (.app (.app hargs.head hargs.tail.tail.head) (.app hargs.tail.head hargs.tail.tail.head)) hargs.tail.tail.tail
         (.app (.app hf hx) (.app hg hx)) hs (by simpa only [he] using h)
      exact ⟨last, h, .s hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | k h =>
      refine lift_pad (pad_replay _ .k _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase hargs.head hargs.tail.tail
         hx hs (by simpa only [he] using h)
      exact ⟨last, h, .k hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | i h =>
      refine lift_pad (pad_replay _ .ident _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hx, hs⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase hargs.head hargs.tail
         hx hs (by simpa only [he] using h)
      exact ⟨last, h, .i hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | b h =>
      refine lift_pad (pad_replay _ .compose _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase (.app hargs.head (.app hargs.tail.head hargs.tail.tail.head)) hargs.tail.tail.tail
         (.app hf (.app hg hx)) hs (by simpa only [he] using h)
      exact ⟨last, h, .b hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | w h =>
      refine lift_pad (pad_replay _ .copy _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase (.app (.app hargs.head hargs.tail.head) hargs.tail.head) hargs.tail.tail
         (.app (.app hf hx) hx) hs (by simpa only [he] using h)
      exact ⟨last, h, .w hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | j_left h =>
      refine lift_pad (pad_replay _ .j _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase hargs.head hargs.tail.tail
         hx hs (by simpa only [he] using h)
      exact ⟨last, h, .jLeft hrun, hr.weaken (replayLimit_le _ _ _)⟩
    | j_right h =>
      refine lift_pad (pad_replay _ .j _ (by simp [arity]) ?_ env hadm next args cs pad hbase hargs hs he)
      intro env next args cs pad hadm hbase hargs hs hlen he
      rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩ <;> try (simp [arity] at hlen)
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      obtain ⟨last, h, hrun, hr⟩ := smaller _ (Nat.lt_succ_self _) ps env hadm next _ _ _ _ pad
        hbase hargs.tail.head hargs.tail.tail
         hy hs (by simpa only [he] using h)
      exact ⟨last, h, .jRight hrun, hr.weaken (replayLimit_le _ _ _)⟩

theorem scoped_replay_and_forwarding (extra : ProjectionExtension)
    (primitive : ∀ fuel, OrdinaryReplayAt extra fuel → PrimitiveReplayAt extra fuel)
    (fuel : Nat) : ReplayAt extra fuel ∧ ForwardReplayAt extra fuel ∧ SectionReplayAt extra fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    have ordinary := head_replay_ordinary fuel (fun k hk => (ih k hk).1)
      (fun k hk => (ih k hk).2.2)
    have hreplay : ReplayAt extra fuel := by
      intro ps env hadm next t c args cs pad hbase ht hargs hp hs hw
      rcases hp.head with hp | hp
      · exact ordinary ps env hadm next t c args cs pad hbase ht hargs hp hs hw
      · exact primitive fuel ordinary ps env hadm next t c args cs pad hbase ht hargs hp hs hw
    have hforward := forward_replay_of_head_replay fuel (fun k hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | h
      · exact hreplay
      · exact (ih k h).1) (fun k hk => (ih k hk).2.1)
    have hsection := section_replay_of_head_replay fuel hreplay (fun k hk => (ih k hk).2.1)
    exact ⟨hreplay, hforward, hsection⟩

theorem replay_and_forwarding (fuel : Nat) :
    ReplayAt ProjectionExtension.empty fuel ∧ ForwardReplayAt ProjectionExtension.empty fuel ∧
      SectionReplayAt ProjectionExtension.empty fuel :=
  scoped_replay_and_forwarding .empty (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim) fuel

private def pairAssignment (world : PairCodes) : CodeAssignment
  | .retract a => (world a).1
  | .sec a => (world a).2
  | .rigid _ => .top

private theorem ChoiceCode.assigned {ps : List PairChoice} {world : PairCodes}
    {t : Expr 0} {c : Code} (h : ChoiceCode ps world t c) :
    AssignedCode ps (pairAssignment world) t c := by
  induction h with
  | code c => exact .code c
  | rigid a => exact .atom (.rigid a)
  | retract a => exact .atom (.retract a)
  | sectionCode a => exact .atom (.sec a)
  | constructorCode => exact .constructorCode
  | app _ _ hf hx => exact .app hf hx

theorem dynamic_balanced_retraction : DynamicBalancedRetractionStep := by
  intro ps fuel _ world hadm next a x c xs cs pad ha hx hxs hc hcs _ _ hw
  obtain ⟨last, h, hr, _⟩ := (replay_and_forwarding fuel).1 ps (pairAssignment world)
    hadm next (.atom (.retract a)) (world a).1 (x :: xs) (c :: cs) (List.replicate pad .top)
    (Nat.zero_le _) (.atom _ ha) (.cons hx hxs) (.atom _) (.cons hc.assigned (hcs.imp (fun _ _ h => h.assigned))) hw
  exact ⟨last, h, hr⟩

theorem dominance : Dominance := dominance_of_dynamic_retraction dynamic_balanced_retraction

theorem callback_adequacy (f : Term) (xs : List Term) :
    CallbackConverges f xs ↔
      applyList (app aConstructor (Algebra.denote f)) (xs.map Algebra.denote) ≠ ⊥ :=
  single_binder_adequacy dominance approximation f xs

theorem closed_adequacy (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) :=
  closed_adequacy_of_dynamic_retraction dynamic_balanced_retraction m

end Hstar.GenericABind
