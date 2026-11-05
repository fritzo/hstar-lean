module

public import Hstar.ConjugationCompleteness
public import Hstar.ContinuationPairs
public import Hstar.HeadExposure
public import Hstar.SemiJoin
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.CallbackObservations
import Hstar.Div
import Hstar.EtaProjections
import Hstar.ExactStrictness
import Hstar.HeadReadback
import Hstar.ObservationContinuity
import Hstar.PairJoinObstruction
import Hstar.StrictPairCompleteness

/-!
# Join-preserving pairs cover every zero-composite observation

Every pair with r ∘ s = BOT is bounded by (r,K(s TOP)). Relative to a
constant section KP, Boolean-valued join-preserving retractions killing P
cover every observation. Their finite joins remain admissible, so context
continuity retains all duplicated uses in one witness.

This is a semantic density theorem. The family is selected by a bottom
condition, not an effective enumeration or the original generated family.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem trace_iff_applyList_ne_bot (f : Behavior) (args : List Code) :
    args ∈ f.traces ↔ applyList f (args.map ofCode) ≠ ⊥ := by
  induction f using Quotient.inductionOn with | h f
  change args ∈ (ofCode f).traces ↔ applyList (ofCode f) (args.map ofCode) ≠ ⊥
  rw [← ofCode_applyArgs]
  exact (converges_applyArgs f args).symm.trans (converges_iff_ne_bot _)

def stackMap : List Behavior → Behavior
  | [] => Algebra.denote .identity
  | x :: xs => Algebra.comp (stackMap xs) (evalAt x)

theorem stackMap_apply (xs : List Behavior) (f : Behavior) : app (stackMap xs) f = applyList f xs := by
  induction xs generalizing f with
  | nil => exact identity_apply f
  | cons x xs ih => rw [stackMap, comp_apply, evalAt_apply, ih]; rfl

theorem stackMap_preservesJoin (xs : List Behavior) : PreservesJoin (stackMap xs) := by
  intro f g
  rw [stackMap_apply, applyList_sup, stackMap_apply, stackMap_apply]

def BooleanKernel (p f : Behavior) : Prop :=
  PreservesJoin f ∧ app f p = ⊥ ∧ ∀ x : Behavior, app f x = ⊥ ∨ app f x = ⊤

theorem BooleanKernel.bot (p : Behavior) : BooleanKernel p ⊥ :=
  ⟨bot_preservesJoin, bot_apply p, fun x => Or.inl (bot_apply x)⟩

theorem BooleanKernel.sup {p f g : Behavior} (hf : BooleanKernel p f) (hg : BooleanKernel p g) :
    BooleanKernel p (f ⊔ g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [sup_app, hf.1, hg.1, sup_app, sup_app]
    exact sup_sup_sup_comm _ _ _ _
  · rw [sup_app, hf.2.1, hg.2.1, sup_idem]
  · intro x
    rw [sup_app]
    rcases hf.2.2 x with hx | hx <;> rcases hg.2.2 x with hy | hy <;>
      simp only [hx, hy, sup_idem, bot_sup_eq, sup_bot_eq, or_true, true_or]

/-- A single separating stack gives a Boolean join-preserving retraction. -/
theorem booleanKernel_separate {p x : Behavior} (h : ¬ x ≤ p) :
    ∃ f : Behavior, BooleanKernel p f ∧ app f x = ⊤ := by
  have hn : ¬ x.traces ⊆ p.traces := fun hh => h ((traces_le_iff x p).mp hh)
  obtain ⟨args, hx, hp⟩ := Set.not_subset.mp hn
  have hxn := (trace_iff_applyList_ne_bot x args).mp hx
  have hpz : applyList p (args.map ofCode) = ⊥ := by
    by_contra hh
    exact hp ((trace_iff_applyList_ne_bot p args).mpr hh)
  let f := Algebra.comp div (stackMap (args.map ofCode))
  refine ⟨f, ⟨comp_preservesJoin div_preservesJoin (stackMap_preservesJoin _), ?_, ?_⟩, ?_⟩
  · change app (Algebra.comp div _) p = ⊥
    rw [comp_apply, stackMap_apply, hpz, div_bot]
  · intro y
    change app (Algebra.comp div _) y = ⊥ ∨ app (Algebra.comp div _) y = ⊤
    rw [comp_apply]
    exact div_range (app (stackMap (args.map ofCode)) y)
  · change app (Algebra.comp div _) x = ⊤
    rw [comp_apply, stackMap_apply]
    exact div_eq_top_of_ne_bot hxn

theorem booleanKernel_profile_cover {r p : Behavior} (hkill : app r p = ⊥)
    (args : List Code) (hsource : args ∈ r.traces) :
    ∃ f : Behavior, BooleanKernel p f ∧ args ∈ f.traces := by
  have hn := (trace_iff_applyList_ne_bot r args).mp hsource
  cases args with
  | nil =>
    have hr : r ≠ ⊥ := hn
    have htop : ¬ (⊤ : Behavior) ≤ p := by
      intro hh
      have hp : p = ⊤ := _root_.le_top.antisymm hh
      exact app_top_ne_bot hr (hp ▸ hkill)
    obtain ⟨f, hf, he⟩ := booleanKernel_separate htop
    refine ⟨f, hf, (trace_iff_applyList_ne_bot f []).mpr ?_⟩
    intro hfz
    change f = ⊥ at hfz
    have hz : app f ⊤ = ⊥ := by rw [hfz, bot_apply]
    exact _root_.top_ne_bot (he.symm.trans hz)
  | cons q rest =>
    have hq : ¬ ofCode q ≤ p := by
      intro hh
      have hz : app r (ofCode q) = ⊥ := ((app_mono le_rfl hh).trans_eq hkill).antisymm _root_.bot_le
      exact hn (by change applyList (app r (ofCode q)) _ = ⊥; rw [hz, applyList_bot])
    obtain ⟨f, hf, he⟩ := booleanKernel_separate hq
    refine ⟨f, hf, (trace_iff_applyList_ne_bot f (q :: rest)).mpr ?_⟩
    change applyList (app f (ofCode q)) _ ≠ ⊥
    rw [he, applyList_top]
    exact _root_.top_ne_bot

private theorem exists_code (f : Behavior) : ∃ code : Code, ofCode code = f := by
  induction f using Quotient.inductionOn with | h code => exact ⟨code, rfl⟩

/-- Finite joins combine every demand from a context into one Boolean
retraction. The source retraction itself may be nonlinear. -/
theorem booleanKernel_context_density {r p : Behavior} (hkill : app r p = ⊥)
    (c : Context) (hsource : c.act r ≠ ⊥) :
    ∃ f : Behavior, BooleanKernel p f ∧ c.act f ≠ ⊥ := by
  induction r using Quotient.inductionOn with | h r
  let family : Set Code := {code | BooleanKernel p (ofCode code)}
  have hne : family.Nonempty := ⟨.bot, BooleanKernel.bot p⟩
  have hdir : ∀ b ∈ family, ∀ d ∈ family, ∃ e ∈ family, Less b e ∧ Less d e := by
    intro b hb d hd
    refine ⟨.join b d, hb.sup hd, ?_, ?_⟩
    · change ofCode b ≤ ofCode b ⊔ ofCode d
      exact le_sup_left
    · change ofCode d ≤ ofCode b ⊔ ofCode d
      exact le_sup_right
  have hcover : ∀ args, Probe r args → ∃ f ∈ family, Probe f args := by
    intro args ha
    obtain ⟨f, hf, hh⟩ := booleanKernel_profile_cover hkill args ha
    obtain ⟨code, hc⟩ := exists_code f
    refine ⟨code, ?_, ?_⟩
    · change BooleanKernel p (ofCode code)
      rwa [hc]
    · change args ∈ (ofCode code).traces
      rwa [hc]
  have hs : Converges (c.fill r) := by
    apply (converges_iff_ne_bot _).mpr
    rwa [← Context.act_ofCode]
  obtain ⟨f, hf, hh⟩ := context_profile_cover hne hdir hcover c hs
  refine ⟨ofCode f, hf, ?_⟩
  rw [Context.act_ofCode]
  exact (converges_iff_ne_bot _).mp hh

theorem comp_eq_bot_iff_top (r sec : Behavior) :
    Algebra.comp r sec = ⊥ ↔ app r (app sec ⊤) = ⊥ := by
  constructor
  · intro h
    have hh := congrArg (fun f : Behavior => app f ⊤) h
    simpa only [comp_apply, bot_apply] using hh
  · intro h
    apply ext
    intro x
    rw [comp_apply, bot_apply]
    exact ((app_mono le_rfl (app_mono le_rfl _root_.le_top)).trans_eq h).antisymm _root_.bot_le

theorem section_le_constant_top (sec : Behavior) :
    sec ≤ app (Algebra.denote .k) (app sec ⊤) := by
  apply Algebra.le_of_app_le
  intro x
  change app sec x ≤ app (app (Algebra.denote .k) (app sec ⊤)) x
  rw [k_apply]
  exact app_mono le_rfl _root_.le_top

theorem booleanKernel_callback_density {r p : Behavior} (hkill : app r p = ⊥)
    (f : Behavior) (hsource : app f r ≠ ⊥) :
    ∃ g : Behavior, BooleanKernel p g ∧ app f g ≠ ⊥ := by
  induction f using Quotient.inductionOn with | h code
  exact booleanKernel_context_density hkill (.appRight code .hole) hsource

theorem constant_section_preservesJoin (p : Behavior) :
    PreservesJoin (app (Algebra.denote .k) p) := by
  intro x y
  rw [k_apply, k_apply, k_apply, sup_idem]

/-- A whole duplicated Church-pair observation has one admissible witness
whose retraction and section both preserve binary joins. -/
theorem zero_composite_join_preserving_witness {r sec : Behavior}
    (hzero : Algebra.comp r sec = ⊥) (c : Context)
    (hsource : c.act (Algebra.pair r sec) ≠ ⊥) :
    ∃ q : PairData, Algebra.Admissible q.1 q.2 ∧ PreservesJoin q.1 ∧ PreservesJoin q.2 ∧
      c.act (Algebra.pair q.1 q.2) ≠ ⊥ := by
  let p := app sec ⊤
  let constSec := app (Algebra.denote .k) p
  have hkill : app r p = ⊥ := (comp_eq_bot_iff_top r sec).mp hzero
  have hn : c.act (Algebra.pair r constSec) ≠ ⊥ := by
    intro hz
    exact hsource (((c.act_mono (pair_mono le_rfl (section_le_constant_top sec))).trans_eq hz).antisymm
      _root_.bot_le)
  obtain ⟨f, hf⟩ := c.pair_callback
  let g := app (app (Algebra.denote .c) f) constSec
  have hg (x : Behavior) : app g x = c.act (Algebra.pair x constSec) := by
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c) f) constSec) x = _
    rw [Algebra.c_apply]
    exact hf x constSec
  have hgr : app g r ≠ ⊥ := by rwa [hg]
  obtain ⟨q, hq, hpos⟩ := booleanKernel_callback_density hkill g hgr
  refine ⟨(q, constSec), ?_, hq.1, constant_section_preservesJoin p, ?_⟩
  · exact (admissible_constant_iff q p).mpr hq.2.1
  · rwa [hg] at hpos

end Hstar.Observation.Behavior
