module

public import Hstar.GenericABind.HeadReplay
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-! Forwarding and balanced section replay reduce to comparisons of
smaller computations on the retained fields. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation

def ForwardReplayAt (extra : ProjectionExtension) (fuel : Nat) : Prop :=
  ∀ (ps : List PairChoice) (env : CodeAssignment), env.Admissible →
    ∀ (next target : Nat) (t : Expr 0) (c : Code),
      extra.base ≤ next → target < next → LiveAt next t → ScopedAssignedCode extra ps env t c →
      (¬ ∃ last, BadForward next t target last) →
      CostDemand fuel c (env (.rigid target))

def scopedProjectedPayloads (extra : ProjectionExtension) (ps : List PairChoice) (env : CodeAssignment)
    (next a : Nat) (t : Expr 0) : Set Code :=
  { c | ∃ (mid : Nat) (binders : List Nat) (p : Expr 0) (fs : List (Expr 0)) (world : CodeAssignment),
      Exposes next t [] mid ⟨binders, some (.sec a), p :: fs⟩ ∧ fs.length = binders.length ∧
      world.Admissible ∧ (∀ atom, atom.index < next → world atom = env atom) ∧
      ScopedAssignedCode extra ps world (p.round binders) c }

abbrev projectedPayloads := scopedProjectedPayloads ProjectionExtension.empty

def SectionReplayAt (extra : ProjectionExtension) (fuel : Nat) : Prop :=
  ∀ (ps : List PairChoice) (env : CodeAssignment), env.Admissible →
    ∀ (next a : Nat) (t : Expr 0) (c : Code) (probes : List Code),
      extra.base ≤ next → a < next → LiveAt next t → ScopedAssignedCode extra ps env t c → BalancedInputAt a next t →
      Within fuel c probes →
      ∃ p ∈ scopedProjectedPayloads extra ps env next a t,
        ∃ cost, cost ≤ fuel ∧ Within cost (.app (env (.sec a)) p) probes

private theorem retained_fields_cost {extra : ProjectionExtension} (fuel : Nat) (small : ForwardReplayAt extra fuel)
    {ps : List PairChoice} {env : CodeAssignment} (hadm : env.Admissible)
    {next : Nat} {terms : List (Expr 0)} {codes values : List Code} {names : List Nat}
    (hscope : LiveStack next terms) (hname : ∀ name ∈ names, extra.base ≤ name ∧ name < next)
    (hbase : extra.base ≤ next) (hlen : terms.length = names.length)
    (hcodes : List.Forall₂ (ScopedAssignedCode extra ps env) terms codes)
    (hvalues : List.Forall₂ (fun a c => env (.rigid a) = c) names values)
    (hno : ∀ (i : Nat) (field : Expr 0) (name : Nat),
      terms[i]? = some field → names[i]? = some name →
        ¬ ∃ last, BadForward next (field.round (names.filter (· != name))) name last) :
    List.Forall₂ (CostDemand fuel) codes values := by
  apply List.forall₂_of_length_eq_of_get
  · exact hcodes.length_eq.symm.trans (hlen.trans hvalues.length_eq)
  intro i hc hv
  have ht : i < terms.length := by rw [hcodes.length_eq]; exact hc
  have hn : i < names.length := by rw [hvalues.length_eq]; exact hv
  let field := terms[i]
  let name := names[i]
  have hf : terms[i]? = some field := List.getElem?_eq_getElem ht
  have hg : names[i]? = some name := List.getElem?_eq_getElem hn
  have hcode := hcodes.get ht hc
  have hvalue := hvalues.get hn hv
  change ScopedAssignedCode extra ps env field codes[i] at hcode
  change env (.rigid name) = values[i] at hvalue
  obtain ⟨d, hd, hcost⟩ := hcode.round (names.filter (· != name))
    (fun a ha => (hname a (List.mem_filter.mp ha).1).1) fuel
  have hproj := small ps env hadm next name _ d hbase (hname name (List.mem_of_getElem? hg)).2
    ((hscope field (List.mem_of_getElem? hf)).round _) hd (hno i field name hf hg)
  rw [hvalue] at hproj
  exact hcost.trans hproj

private theorem match_rigid_of_no_defect {next last target : Nat} {t : Expr 0} {h : Head}
    (hr : Exposes next t [] last h) (hno : ¬ ∃ k, BadForward next t target k) :
    h.atom = some (.rigid target) ∧ h.args.length = h.binders.length := by
  classical
  by_contra hn
  exact hno ⟨last, .mismatch hr (not_and_or.mp hn)⟩

theorem forward_replay_of_head_replay {extra : ProjectionExtension} (fuel : Nat) (replay : ∀ k ≤ fuel, ReplayAt extra k)
    (small : ∀ k < fuel, ForwardReplayAt extra k) : ForwardReplayAt extra fuel := by
  intro ps env hadm next target t c hbase ha ht hc hno
  apply CostDemand.of_observe
  intro m hm xs ys hargs hw
  obtain ⟨last, h, he, hr⟩ := replay m hm ps env hadm next t c [] [] xs
    hbase ht (.nil _) hc .nil hw
  obtain ⟨hatom, hlen⟩ := match_rigid_of_no_defect he hno
  unfold ReplayResult at hr
  rcases hr with (hz | ⟨a, ha', hz⟩) | hr
  · rw [hatom] at hz
    cases hz
  · have h := Atom.rigid.inj (Option.some.inj (hatom.symm.trans hz))
    omega
  · obtain ⟨r⟩ := hr
    have hlabel : r.atom = .rigid target := Option.some.inj (r.atom_eq.symm.trans hatom)
    have hscope := he.live ht (.nil _)
    have hbound := Nat.le_trans r.cost_le (replayLimit_le [] h m)
    have hpositive := r.run.cost_pos
    have hfields := retained_fields_cost (r.cost - 1) (small _ (by omega)) r.admissible
      hscope.args (fun a ha => ⟨hbase.trans (hscope.fresh a ha).1, (hscope.fresh a ha).2⟩)
      (hbase.trans hscope.advance) hlen r.projected r.binders
      (fun i field name hi hn => by
        rintro ⟨k, hb⟩
        exact hno ⟨k, .field he hatom hlen hi hn hb⟩)
    have hs : List.Forall₂ (CostDemand (r.cost - 1)) (r.fields ++ r.rest) xs := by
      have hb := List.rel_append hfields (CostDemand.list_refl (r.cost - 1) r.rest)
      exact Eq.mp (congrArg (List.Forall₂ (CostDemand (r.cost - 1)) (r.fields ++ r.rest))
        r.pad_eq.symm) hb
    have hy := hargs.imp (fun _ _ h => h.antitone (Nat.sub_le_sub_right hbound 1))
    have hrun := r.run
    rw [hlabel, r.agrees (.rigid target) ha] at hrun
    obtain ⟨k, hk, hh⟩ := (CostDemand.refl r.cost _).observe (CostDemand.list_trans hs hy) hrun
    exact ⟨k, Nat.le_trans hk hbound, hh⟩

theorem section_replay_of_head_replay {extra : ProjectionExtension} (fuel : Nat) (replay : ReplayAt extra fuel)
    (small : ∀ k < fuel, ForwardReplayAt extra k) : SectionReplayAt extra fuel := by
  intro ps env hadm next a t c probes hbase ha ht hc hbal hw
  obtain ⟨last, h, he, hr⟩ := replay ps env hadm next t c [] [] probes
    hbase ht (.nil _) hc .nil hw
  have hm := hbal.2.1 _ _ he
  have hscope := he.live ht (.nil _)
  unfold ReplayResult at hr
  rcases hr with (hz | ⟨name, _, hz⟩) | hr
  · rw [hm.1] at hz
    cases hz
  · rw [hm.1] at hz
    cases hz
  · obtain ⟨r⟩ := hr
    have hlabel : r.atom = .sec a := Option.some.inj (r.atom_eq.symm.trans hm.1)
    have hnonempty : h.args.isEmpty = false := by
      cases hh : h.args with
      | nil =>
        have hl := hm.2
        rw [hh] at hl
        exact Nat.noConfusion hl
      | cons => rfl
    have hclock : replayLimit [] h fuel = fuel - 1 := by simp [replayLimit, hnonempty]
    have hcost := Nat.le_trans r.cost_le (Nat.le_of_eq hclock)
    have hpositive := r.run.cost_pos
    have hargs := r.projected
    cases hshape : h.args with
    | nil =>
      have hh := hm.2
      rw [hshape] at hh
      exact Nat.noConfusion hh
    | cons payload fields =>
      have hatom := hm.1
      have hhead : h = ⟨h.binders, some (.sec a), payload :: fields⟩ := by
        cases h
        simp_all
      have hlen : fields.length = h.binders.length := by
        have hh := hm.2
        rw [hshape, List.length_cons] at hh
        exact Nat.succ.inj hh
      have he' : Exposes next t [] last ⟨h.binders, some (.sec a), payload :: fields⟩ := hhead ▸ he
      rw [hshape] at hargs
      obtain ⟨pCode, fieldCodes, hp, hf, heq⟩ := List.forall₂_cons_left_iff.mp hargs
      have hfields_run : Within r.cost (r.target r.atom) ((pCode :: fieldCodes) ++ r.rest) :=
        Eq.mp (congrArg (fun xs => Within r.cost (r.target r.atom) (xs ++ r.rest)) heq) r.run
      ·
        have hsc : LiveStack last (payload :: fields) := by
          have hh := hscope.args
          rwa [hshape] at hh
        have hfields := retained_fields_cost (r.cost - 1) (small _ (by omega)) r.admissible
          hsc.tail (fun a ha => ⟨hbase.trans (hscope.fresh a ha).1, (hscope.fresh a ha).2⟩)
          (hbase.trans hscope.advance) hlen hf r.binders
          (fun i field name hi hn => hbal.2.2 _ _ _ _ _ _ _ he' hlen hi hn)
        obtain ⟨p, hp', hpcost⟩ := hp.round h.binders (fun a ha => hbase.trans (hscope.fresh a ha).1) (r.cost - 1)
        have hs : List.Forall₂ (CostDemand (r.cost - 1)) (pCode :: (fieldCodes ++ r.rest)) (p :: probes) := by
          have hb := List.rel_append hfields (CostDemand.list_refl (r.cost - 1) r.rest)
          exact .cons hpcost (Eq.mp (congrArg
            (List.Forall₂ (CostDemand (r.cost - 1)) (fieldCodes ++ r.rest)) r.pad_eq.symm) hb)
        have hrun := hfields_run
        rw [hlabel, r.agrees (.sec a) ha] at hrun
        obtain ⟨k, hk, hr'⟩ := (CostDemand.refl r.cost _).observe hs hrun
        exact ⟨p, ⟨last, h.binders, payload, fields, r.target, he', hlen, r.admissible, r.agrees, hp'⟩,
          k + 1, by omega, .app hr'⟩

end Hstar.GenericABind
