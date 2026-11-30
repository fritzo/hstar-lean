module

public import Hstar.GenericABind.Denote
public import Hstar.GenericABind.EtaEnvironment
public import Hstar.GenericABind.Dominance
import Hstar.GenericABind.Approximation
import Mathlib.Data.List.Forall2

/-! Retraction-free forwarding terms that have no finite defect
can be replaced by their target variable without increasing cost. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation

private def ForwardCostAt (fuel : Nat) : Prop :=
  ∀ (next a : Nat) (t : HeadExpr Atom), HeadExpr.retractionFree t →
    LiveAt next (HeadExpr.toNominal t) → a < next →
    (¬ ∃ last, BadForward next (HeadExpr.toNominal t) a last) →
    ∀ env : Atom → Code, CostDemand fuel (t.instantiate env) (env (.rigid a))

private theorem var_of_nominal_rigid {t : HeadExpr Atom} {a : Nat}
    (h : HeadExpr.toNominal t = .atom (.rigid a)) : t = .var (.rigid a) := by
  cases t <;> cases h
  rfl

private theorem forwarding_args_cost (fuel n : Nat) (hn : n < fuel)
    (ih : ∀ k < fuel, ForwardCostAt k)
    {next used rest : Nat} {binders : List Nat} {nominalFields : List (Expr 0)}
    {fields : List (HeadExpr Atom)} (hscope : LiveStack (next + used) nominalFields)
    (hlen : nominalFields.length = binders.length) (hbind : binders = etaNames next used)
    (hnobad : ∀ (i : Nat) (field : Expr 0) (name : Nat),
      nominalFields[i]? = some field → binders[i]? = some name →
      ¬ ∃ last, BadForward (next + used) (field.round (binders.filter (· != name))) name last)
    (hfields : ∀ x ∈ fields, HeadExpr.retractionFree x)
    (hmap : fields.map HeadExpr.toNominal =
      nominalFields ++ (etaArgs (next + used) rest).map HeadExpr.toNominal)
    (env : Atom → Code) (args : List Code) (hpad : args.length = used + rest) :
    List.Forall₂ (CostDemand n) (fields.map (HeadExpr.instantiate (etaEnvironment env next args))) args := by
  let probeEnv := etaEnvironment env next args
  have hlength : nominalFields.length = used := by rw [hlen, hbind, etaNames_length]
  have hslen : fields.length = args.length := by
    have h := congrArg List.length hmap
    simpa only [List.length_map, List.length_append, hlength, etaArgs_length, hpad] using h
  apply List.forall₂_of_length_eq_of_get
  · simpa only [List.length_map] using hslen
  intro i hfi hai
  have hif : i < fields.length := by simpa only [List.length_map] using hfi
  let field := fields[i]
  have hget : (fields.map HeadExpr.toNominal)[i]? = some (HeadExpr.toNominal field) := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem hif, Option.map_some, field]
  rw [hmap] at hget
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
  change CostDemand n (field.instantiate probeEnv) args[i]
  by_cases hi : i < used
  · have harg : nominalFields[i]? = some (HeadExpr.toNominal field) := by
      rwa [List.getElem?_append_left (by simpa only [hlength] using hi)] at hget
    have hname : binders[i]? = some (next + i) := by
      rw [hbind, etaNames_getElem? hi]
    let ns := binders.filter (· != next + i)
    have hbad := hnobad i _ _ harg hname
    have hf : LiveAt (next + used) (HeadExpr.toNominal (HeadExpr.roundAtoms ns field)) := by
      rw [HeadExpr.roundAtoms_nominal]
      exact (hscope _ (List.mem_of_getElem? harg)).round ns
    have hg := HeadExpr.roundAtoms_free (hfields field (List.mem_of_getElem (rfl : fields[i] = field))) ns
    have hc := ih n hn (next + used) (next + i) (HeadExpr.roundAtoms ns field) hg hf (by omega)
      (by rwa [HeadExpr.roundAtoms_nominal]) probeEnv
    rw [show probeEnv (.rigid (next + i)) = args[i] from etaEnvironment_rigid env next args i hai] at hc
    exact (HeadExpr.roundAtoms_cost n ns field probeEnv).trans hc
  · have hi' : nominalFields.length ≤ i := by omega
    rw [List.getElem?_append_right hi', List.getElem?_map] at hget
    have hr : i - nominalFields.length < rest := by omega
    rw [etaArgs_getElem? hr, Option.map_some, Option.some.injEq] at hget
    have hindex : next + used + (i - nominalFields.length) = next + i := by omega
    rw [hindex] at hget
    have hf : field = .var (.rigid (next + i)) := var_of_nominal_rigid hget.symm
    rw [hf]
    change CostDemand n (probeEnv (.rigid (next + i))) args[i]
    rw [show probeEnv (.rigid (next + i)) = args[i] from etaEnvironment_rigid env next args i hai]
    exact CostDemand.refl _ _

private theorem forwarding_cost_at (fuel : Nat) : ForwardCostAt fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro next a t hfree ht ha hnobad env
    classical
    by_cases hvar : ∃ label, t = .var label
    · obtain ⟨label, rfl⟩ := hvar
      have hr : Exposes next (.atom label) [] next ⟨[], some label, []⟩ :=
        .atom (fun _ _ => rfl)
      have hl : label = .rigid a := by
        by_contra hn
        exact hnobad ⟨_, .mismatch hr (Or.inl (fun he => hn (Option.some.inj he)))⟩
      subst label
      exact CostDemand.refl _ _
    apply CostDemand.of_observe
    intro m hm args ys hargs hw
    let probeEnv := etaEnvironment env next args
    have ht' : t.instantiate probeEnv = t.instantiate env :=
      HeadExpr.instantiate_congr_live ht (etaEnvironment_agree env next args)
    have hw' : Within m (t.instantiate probeEnv)
        ((etaArgs next args.length).map (HeadExpr.instantiate probeEnv)) := by
      rw [ht', show (etaArgs next args.length).map (HeadExpr.instantiate probeEnv) = args from
        etaArgs_instantiate env next args]
      exact hw
    obtain ⟨result, cost, hreplay, hcost, hle, halt⟩ :=
      HeadExposure.replay probeEnv m t (etaArgs next args.length) hw'
    have hresult := HeadExposure.retractionFree hreplay hfree (etaArgs_retractionFree next args.length)
    have hgood := HeadResult.retractionFree_canExpose hresult
    obtain ⟨fields, rfl, _⟩ := HeadExposure.forwarding_spine hreplay hgood hnobad
    have hstrict : cost < m := by
      rcases halt with hlt | ht | hv
      · exact hlt
      · cases ht
      · exact (hvar hv).elim
    obtain ⟨used, rest, head, hp, hb, he, hagree⟩ :=
      HeadExposure.eta_replay hreplay hgood next [] args.length rfl
    have hlen : head.args.length = head.binders.length := by
      by_contra hn
      exact hnobad ⟨_, .mismatch he (Or.inr hn)⟩
    have hscope := he.live ht (.nil _)
    have hnoField (i : Nat) (field : Expr 0) (name : Nat)
        (hi : head.args[i]? = some field) (hn : head.binders[i]? = some name) :
        ¬ ∃ last, BadForward (next + used) (field.round (head.binders.filter (· != name))) name last := by
      rintro ⟨last, hr⟩
      exact hnobad ⟨last, .field he hagree.1 hlen hi hn hr⟩
    have hfields := forwarding_args_cost fuel (cost - 1) (by omega) ih hscope.args hlen hb
      hnoField hresult.2 hagree.2 env args hp
    have hargs' := hargs.imp (fun _ _ h => h.antitone (Nat.sub_le_sub_right hle 1))
    change Within cost (probeEnv (.rigid a)) (fields.map (HeadExpr.instantiate probeEnv)) at hcost
    rw [show probeEnv (.rigid a) = env (.rigid a) from
      etaEnvironment_agree env next args (.rigid a) ha] at hcost
    obtain ⟨k, hk, hrun⟩ := (CostDemand.refl cost _).observe (CostDemand.list_trans hfields hargs') hcost
    exact ⟨k, Nat.le_trans hk hle, hrun⟩

theorem retraction_free_forwarding_cost {next a : Nat} {t : HeadExpr Atom}
    (hfree : HeadExpr.retractionFree t) (ht : LiveAt next (HeadExpr.toNominal t))
    (ha : a < next) (hnobad : ¬ ∃ last, BadForward next (HeadExpr.toNominal t) a last)
    (fuel : Nat) (env : Atom → Code) :
    CostDemand fuel (t.instantiate env) (env (.rigid a)) :=
  forwarding_cost_at fuel next a t hfree ht ha hnobad env

theorem HeadExpr.nominal_evalClosed (t : HeadExpr Atom) (env : Atom → Behavior) :
    (HeadExpr.toNominal t).evalClosed env = t.eval env := by
  induction t with
  | const c => exact Expr.denote_code _ _ _
  | var a => rfl
  | app f x hf hx =>
    change Behavior.app ((HeadExpr.toNominal f).evalClosed env)
      ((HeadExpr.toNominal x).evalClosed env) = _
    rw [hf, hx]
    rfl

theorem retraction_free_forwarding_iff {next a : Nat} {t : HeadExpr Atom}
    (hfree : HeadExpr.retractionFree t) (ht : LiveAt next (HeadExpr.toNominal t))
    (ha : a < next) :
    (∀ env : Atom → Behavior, t.eval env ≤ env (.rigid a)) ↔
      ¬ ∃ last, BadForward next (HeadExpr.toNominal t) a last := by
  constructor
  · rintro h ⟨last, hb⟩
    obtain ⟨budget, tests, d, hs, hbot, htop⟩ := hb.exact_discriminator (fun _ _ h => Behavior.pair_le_aConstructor h) ht ha
    let env := atomValue budget (tests.realize budget) (fun i => i == a)
    have hle := Behavior.app_mono (le_rfl : d ≤ d) (h env)
    rw [← HeadExpr.nominal_evalClosed] at hle
    change Behavior.app d (exprValue Behavior.aConstructor budget (tests.realize budget) (fun i => i == a)
      (HeadExpr.toNominal t)) ≤ Behavior.app d (rigidValue budget (fun i => i == a) a) at hle
    rw [htop, hbot] at hle
    exact not_le_of_gt bot_lt_top hle
  · intro h env
    classical
    have repr (a : Atom) : ∃ c : Code, Behavior.ofCode c = env a :=
      Quotient.inductionOn (env a) (fun c => ⟨c, rfl⟩)
    choose codes he using repr
    have hcost := CostDemand.complete (fun n =>
      retraction_free_forwarding_cost hfree ht ha h n codes)
    change Behavior.ofCode (t.instantiate codes) ≤ Behavior.ofCode (codes (.rigid a)) at hcost
    rw [← HeadExpr.eval_instantiate, show (fun v => Behavior.ofCode (codes v)) = env from funext he,
      he] at hcost
    exact hcost

/-- Each successful concrete probe of a balanced retraction-free input
is retained by one matching section of a rounded nominal payload. The
same probe stack is retained, with no increase in concrete head cost. -/
theorem retraction_free_section_cost {next a fuel : Nat} {t : HeadExpr Atom}
    (hfree : HeadExpr.retractionFree t) (ht : LiveAt next (HeadExpr.toNominal t))
    (hbal : BalancedInputAt a next (HeadExpr.toNominal t))
    (env : Atom → Code) (args : List Code) (hw : Within fuel (t.instantiate env) args) :
    ∃ (mid : Nat) (bs : List Nat) (p : HeadExpr Atom) (fs : List (Expr 0)) (cost : Nat),
      Exposes next (HeadExpr.toNominal t) [] mid ⟨bs, some (.sec a), HeadExpr.toNominal p :: fs⟩ ∧
      fs.length = bs.length ∧ HeadExpr.retractionFree p ∧ cost ≤ fuel ∧
        Within cost (.app (env (.sec a)) ((HeadExpr.roundAtoms bs p).instantiate env)) args := by
  have hvar : ∀ label, t ≠ .var label := by
    intro label he
    subst t
    have hr : Exposes next (.atom label) [] next ⟨[], some label, []⟩ :=
      .atom (fun _ _ => rfl)
    have hh := (hbal.2.1 next _ hr).2
    exact (Nat.zero_ne_one hh).elim
  let probeEnv := etaEnvironment env next args
  have he' : t.instantiate probeEnv = t.instantiate env :=
    HeadExpr.instantiate_congr_live ht (etaEnvironment_agree env next args)
  have hw' : Within fuel (t.instantiate probeEnv)
      ((etaArgs next args.length).map (HeadExpr.instantiate probeEnv)) := by
    rw [he', show (etaArgs next args.length).map (HeadExpr.instantiate probeEnv) = args from
      etaArgs_instantiate env next args]
    exact hw
  obtain ⟨result, cost, hreplay, hcost, hle, halt⟩ :=
    HeadExposure.replay probeEnv fuel t (etaArgs next args.length) hw'
  have hresult := HeadExposure.retractionFree hreplay hfree (etaArgs_retractionFree next args.length)
  have hgood := HeadResult.retractionFree_canExpose hresult
  obtain ⟨payload, fields, rfl, _⟩ := HeadExposure.balanced_section_spine hreplay hgood hbal.2.1
  have hstrict : cost < fuel := by
    rcases halt with hl | ht | ⟨label, h⟩
    · exact hl
    · cases ht
    · exact (hvar label h).elim
  obtain ⟨used, rest, head, hp, hbs, he, hagree⟩ :=
    HeadExposure.eta_replay hreplay hgood next [] args.length rfl
  have hlen := (hbal.2.1 _ _ he).2
  have hscope := he.live ht (.nil _)
  cases hfields : head.args with
  | nil =>
    simp only [hfields, List.length_nil] at hlen
    omega
  | cons p fs =>
    have heq := hagree.2
    simp only [hfields, List.map_cons, List.cons_append, List.cons.injEq] at heq
    obtain ⟨hpval, htail⟩ := heq
    have hatom : head.atom = some (.sec a) := hagree.1
    have hshape : head = ⟨head.binders, some (.sec a), HeadExpr.toNominal payload :: fs⟩ := by
      cases head
      simp_all
    have hlen' : fs.length = head.binders.length := by
      rw [hfields, List.length_cons] at hlen
      exact Nat.succ.inj hlen
    have hscopeFields : LiveStack (next + used) (HeadExpr.toNominal payload :: fs) := by
      have hargs := hscope.args
      rw [hfields, ← hpval] at hargs
      exact hargs
    have hno (i : Nat) (field : Expr 0) (name : Nat)
        (hi : fs[i]? = some field) (hn : head.binders[i]? = some name) :
        ¬ ∃ last, BadForward (next + used) (field.round (head.binders.filter (· != name))) name last :=
      hbal.2.2 _ _ _ _ _ _ _ (hshape ▸ he) hlen' hi hn
    have hargs := forwarding_args_cost (cost + 1) (cost - 1) (by omega)
      (fun k _ => forwarding_cost_at k) hscopeFields.tail hlen' hbs hno
      (fun t ht => hresult.2 t (List.mem_cons_of_mem _ ht)) htail env args hp
    have hpCost := HeadExpr.roundAtoms_cost (cost - 1) head.binders payload probeEnv
    have hpEnv : (HeadExpr.roundAtoms head.binders payload).instantiate probeEnv =
        (HeadExpr.roundAtoms head.binders payload).instantiate env := by
      rw [hbs]
      exact HeadExpr.roundAtoms_instantiate_eta hscopeFields.head env args
    rw [hpEnv] at hpCost
    change Within cost (env (.sec a)) (payload.instantiate probeEnv ::
      fields.map (HeadExpr.instantiate probeEnv)) at hcost
    obtain ⟨k, hk, hr⟩ := (CostDemand.refl cost (env (.sec a))).observe (.cons hpCost hargs) hcost
    exact ⟨next + used, head.binders, payload, fs, k + 1, hshape ▸ he, hlen',
      hresult.2 payload List.mem_cons_self, by omega, .app hr⟩

end Hstar.GenericABind
