module

public import Hstar.BasicTypes
import Hstar.AdjointPairs
import Hstar.MaskDensity
import Hstar.ObservationContinuity
import Hstar.ZeroCompositeDensity
import Hstar.Semi
import Hstar.AReduction

/-! Concrete discharge and the upper bound for a balanced head.
The forwarding terms may be arbitrary concrete programs. -/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem aBind_unused_retraction (f g : Behavior)
    (h : ∀ r s, app (app f r) s = app g s) :
    app aConstructor f = app g ⊤ := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [] _).mpr
    intro r s _
    change app (app f r) s ≤ _
    rw [h]
    exact app_mono le_rfl _root_.le_top
  · have hi := aBind_instance_le f [] safety_generated.admissible
    simpa only [applyList, h] using hi

theorem aBind_unused_section (f g : Behavior)
    (h : ∀ r s, app (app f r) s = app g r) :
    app aConstructor f = app g div := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [] _).mpr
    intro r s hadm
    change app (app f r) s ≤ _
    rw [h]
    exact app_mono le_rfl ((le_div_iff_strict r).mpr (admissible_strict hadm))
  · have hi := aBind_instance_le f [] strictness_generated.admissible
    simpa only [applyList, h] using hi

/-- The balanced head is uniformly bounded by the rounded payload and the
SEMI forwarding checks. The readback law applies at all binder arguments. -/
theorem retraction_balanced_upper {n : Nat} {r s m z : Behavior}
    (hadm : Algebra.Admissible r s)
    (payload : (Fin n → Behavior) → Behavior)
    (fields : (Fin n → Behavior) → Fin n → Behavior)
    (tests : Fin n → Behavior)
    (hspine : ∀ env : Fin n → Behavior, applyList m (List.ofFn env).reverse =
      applyList (app s (payload env)) (List.ofFn (fields env)).reverse)
    (hpayload : ∀ env, payload env ≤ payload (fun _ => ⊤))
    (hfield : ∀ env i, fields env i ≤ app (tests i) (env i))
    (hz : payload (fun _ => ⊤) ≤ z)
    (hcheck : ∀ i, app (app rawSemi (tests i)) ⊥ ≤ z) :
    app r m ≤ z := by
  by_cases hpass : ∀ i, tests i ≤ (Algebra.denote .identity : Behavior)
  · have hm : m ≤ app s (payload (fun _ => ⊤)) := by
      apply le_of_applyList_fin n
      intro env
      rw [hspine]
      apply applyList_mono₂ (app_mono le_rfl (hpayload env))
      apply (ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr
      intro i
      exact (hfield env i).trans ((app_mono (hpass i) le_rfl).trans_eq (identity_apply _))
    exact (app_mono le_rfl hm).trans (((Algebra.admissible_iff r s).mp hadm _).trans hz)
  · obtain ⟨i, hi⟩ := not_forall.mp hpass
    have h := hcheck i
    rw [rawSemi_eq_semiCandidate, semiCandidate_raise hi, top_apply] at h
    exact _root_.le_top.trans h

/-- To bound the retraction of a finite join at one trace, it suffices
that each member lies below a section of some value failing that trace.
The retraction may be nonlinear. -/
theorem retraction_join_trace_bound {r s : Behavior} (hadm : Algebra.Admissible r s)
    (terms : List (Behavior × Behavior)) (args : List Code)
    (h : ∀ p ∈ terms, p.1 ≤ app s p.2 ∧ args ∉ p.2.traces) :
    args ∉ (app r ((terms.map Prod.fst).foldr (· ⊔ ·) ⊥)).traces := by
  let values := (terms.map Prod.snd).foldr (· ⊔ ·) ⊥
  have join_bound : (terms.map Prod.fst).foldr (· ⊔ ·) ⊥ ≤ app s values := by
    dsimp [values]
    induction terms with
    | nil => exact _root_.bot_le
    | cons p ps ih =>
      simp only [List.map_cons, List.foldr_cons]
      apply sup_le
      · exact (h p List.mem_cons_self).1.trans (app_mono le_rfl le_sup_left)
      · exact (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans (app_mono le_rfl le_sup_right)
  have no_trace : args ∉ values.traces := by
    clear join_bound
    dsimp [values]
    induction terms with
    | nil => simp [traces_bot]
    | cons p ps ih =>
      simp only [List.map_cons, List.foldr_cons, traces_sup, Set.mem_union, not_or]
      exact ⟨(h p List.mem_cons_self).2, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩
  have hb := (app_mono le_rfl join_bound).trans ((Algebra.admissible_iff r s).mp hadm values)
  exact fun ht => no_trace ((traces_le_iff _ _).mpr hb ht)

/-- Every successful output trace of an admissible retraction has a
separating input trace. The sections of values that fail the output trace
form a directed family, even when r and s are nonlinear. -/
theorem retraction_trace_separation {r s input : Behavior} {args : List Code}
    (hadm : Algebra.Admissible r s) (h : args ∈ (app r input).traces) :
    ∃ probe ∈ input.traces, ∀ x : Behavior, probe ∈ (app s x).traces → args ∈ x.traces := by
  classical
  induction input using Quotient.inductionOn with | h input
  induction r using Quotient.inductionOn with | h r
  let family : Set Code := { c | ∃ x : Behavior, args ∉ x.traces ∧ ofCode c = app s x }
  have repr (x : Behavior) : ∃ c : Code, ofCode c = x := by
    induction x using Quotient.inductionOn with | h c => exact ⟨c, rfl⟩
  obtain ⟨base, hbase⟩ := repr (app s ⊥)
  have hne : family.Nonempty := ⟨base, ⊥, by simp [traces_bot], hbase⟩
  have hdir : ∀ b ∈ family, ∀ c ∈ family, ∃ d ∈ family, Less b d ∧ Less c d := by
    rintro b ⟨x, hx, hb⟩ c ⟨y, hy, hc⟩
    obtain ⟨d, hd⟩ := repr (app s (x ⊔ y))
    refine ⟨d, ⟨x ⊔ y, ?_, hd⟩, ?_, ?_⟩
    · simpa only [traces_sup, Set.mem_union, not_or] using And.intro hx hy
    · change ofCode b ≤ ofCode d
      rw [hb, hd]
      exact app_mono le_rfl le_sup_left
    · change ofCode c ≤ ofCode d
      rw [hc, hd]
      exact app_mono le_rfl le_sup_right
  by_contra hn
  have hcover : ∀ probe, Probe input probe → ∃ c ∈ family, Probe c probe := by
    intro probe hp
    by_contra hno
    apply hn
    refine ⟨probe, hp, ?_⟩
    intro x hx
    by_contra hbad
    obtain ⟨c, hc⟩ := repr (app s x)
    apply hno
    refine ⟨c, ⟨x, hbad, hc⟩, ?_⟩
    change probe ∈ (ofCode c).traces
    rwa [hc]
  let c := args.foldl Context.appLeft (.appRight r .hole)
  have hc (b : Behavior) : c.act b = applyList (app (ofCode r) b) (args.map ofCode) := by
    rw [Context.fold_appLeft_act]
    rfl
  have hp : Converges (c.fill input) := by
    apply (converges_iff_ne_bot _).mpr
    rw [← Context.act_ofCode, hc]
    exact (trace_iff_applyList_ne_bot _ args).mp h
  obtain ⟨d, ⟨x, hx, hd⟩, hpos⟩ := context_profile_cover hne hdir hcover c hp
  have htr := (converges_iff_ne_bot _).mp hpos
  rw [← Context.act_ofCode, hc, hd] at htr
  exact hx ((traces_le_iff _ _).mpr ((Algebra.admissible_iff _ _).mp hadm x)
    ((trace_iff_applyList_ne_bot _ args).mpr htr))

end Hstar.Observation.Behavior
