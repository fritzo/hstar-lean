module

public import Hstar.Bohm.NaryEta
public import Hstar.ExtendedPairs
public import Hstar.ConjugationCompleteness
import Hstar.AdjointPairs
import Hstar.Bohm.Cover
import Hstar.PermutationReconstruction
import Hstar.StrictPairCompleteness

/-!
# Reconstruction by finite normal callbacks

This is a second, equivalent finite frontier for A: normalize the callback
while retaining one admissible pair for all of its occurrences. BOT, TOP,
joins, section-headed callbacks, and retraction-headed callbacks exposed by
the DIV/BOT probe are covered. No induction rule for the remaining
retraction-headed case is assumed.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation

namespace Context

theorem act_le_of_bohm {f z : Behavior} (c : Context)
    (h : ∀ b : Bohm 0, b.denote Fin.elim0 ≤ f → c.act (b.denote Fin.elim0) ≤ z) :
    c.act f ≤ z := by
  induction f using Quotient.inductionOn with | h f
  induction z using Quotient.inductionOn with | h z
  change c.act (Behavior.ofCode f) ≤ Behavior.ofCode z
  rw [act_ofCode]
  change Less (c.fill f) z
  intro d hd
  obtain ⟨b, hb, hobs⟩ := context_bohm_approx f (d.compose c)
    (by simpa only [Context.fill_compose] using hd)
  have he := h b hb
  rw [← code_compile_bohm, act_ofCode] at he
  exact he d (by simpa only [Context.fill_compose] using hobs)

end Context

namespace Behavior

def pairEnv (r s : Behavior) : Fin 2 → Behavior :=
  Fin.cases s (Fin.cases r Fin.elim0)

theorem pairEnv_zero (r s : Behavior) : pairEnv r s 0 = s := rfl

theorem pairEnv_one (r s : Behavior) : pairEnv r s 1 = r := rfl

def normalCallback (b : Bohm 2) : Behavior := b.bindAll.denote Fin.elim0

theorem normalCallback_apply (b : Bohm 2) (r s : Behavior) :
    app (app (normalCallback b) r) s = b.denote (pairEnv r s) := by
  change app (app ((Bohm.lam (Bohm.lam b)).denote Fin.elim0) r) s = _
  rw [Bohm.denote_lam_apply, Bohm.denote_lam_apply]
  rfl

theorem normalCallback_le {b c : Bohm 2}
    (h : ∀ r s : Behavior, b.denote (pairEnv r s) ≤ c.denote (pairEnv r s)) :
    normalCallback b ≤ normalCallback c := by
  apply Algebra.le_of_app_le
  intro r
  apply Algebra.le_of_app_le
  intro s
  change app (app (normalCallback b) r) s ≤ app (app (normalCallback c) r) s
  rw [normalCallback_apply, normalCallback_apply]
  exact h r s

def CallbackCovered (z : Behavior) (b : Bohm 2) : Prop :=
  ∀ r s : Behavior, Algebra.Admissible r s →
    b.denote (pairEnv r s) ≤ app z (normalCallback b)

theorem callbackCovered_of_pair_bound {z : Behavior}
    (h : ∀ r s : Behavior, Algebra.Admissible r s → Algebra.pair r s ≤ z)
    (b : Bohm 2) : CallbackCovered z b := by
  intro r s hadm
  have hh := app_mono (h r s hadm) (le_rfl : normalCallback b ≤ _)
  rw [pair_apply, normalCallback_apply] at hh
  exact hh

/-- Finite callbacks suffice even when the source pair and callback are arbitrary. -/
theorem pair_bound_iff_normal_callbacks (z : Behavior) :
    (∀ r s : Behavior, Algebra.Admissible r s → Algebra.pair r s ≤ z) ↔
      ∀ b : Bohm 2, CallbackCovered z b := by
  constructor
  · exact callbackCovered_of_pair_bound
  · intro h r s hadm
    apply Algebra.le_of_app_le
    intro f
    change app (Algebra.pair r s) f ≤ app z f
    rw [pair_apply]
    induction r using Quotient.inductionOn with | h r
    induction s using Quotient.inductionOn with | h sec
    let c : Context := .appLeft (.appLeft .hole r) sec
    change c.act f ≤ app z f
    apply c.act_le_of_bohm
    intro b hb
    have hh := h (b.etaBody 2) (ofCode r) (ofCode sec) hadm
    have he : normalCallback (b.etaBody 2) = b.denote Fin.elim0 := Bohm.denote_etaNary b 2
    rw [he, Bohm.denote_etaBody] at hh
    change app (app (b.denote Fin.elim0) (ofCode r)) (ofCode sec) ≤ app z (b.denote Fin.elim0) at hh
    exact hh.trans (app_mono le_rfl hb)

theorem callbackCovered_bot (z : Behavior) : CallbackCovered z .bot := by
  intro r s _
  rw [Bohm.denote_bot]
  exact _root_.bot_le

theorem CallbackCovered.join {z : Behavior} {a b : Bohm 2}
    (ha : CallbackCovered z a) (hb : CallbackCovered z b) : CallbackCovered z (.join a b) := by
  intro r s hadm
  rw [Bohm.denote_join]
  apply sup_le
  · exact (ha r s hadm).trans (app_mono le_rfl
      (normalCallback_le (fun _ _ => by rw [Bohm.denote_join]; exact le_sup_left)))
  · exact (hb r s hadm).trans (app_mono le_rfl
      (normalCallback_le (fun _ _ => by rw [Bohm.denote_join]; exact le_sup_right)))

theorem ExtendedPair.callback_le {p : PairData} (hp : ExtendedPair p) (b : Bohm 2) :
    b.denote (pairEnv p.1 p.2) ≤ app extendedPairs (normalCallback b) := by
  have hh := app_mono hp.le_extendedPairs (le_rfl : normalCallback b ≤ _)
  rwa [pair_apply, normalCallback_apply] at hh

theorem callbackCovered_of_top_witness {b : Bohm 2} {p : PairData} (hp : ExtendedPair p)
    (h : b.denote (pairEnv p.1 p.2) = ⊤) : CallbackCovered extendedPairs b := by
  intro r s _
  exact _root_.le_top.trans ((h ▸ hp.callback_le b))

theorem callbackCovered_top : CallbackCovered extendedPairs .top :=
  callbackCovered_of_top_witness identity_pair_generated.extended (Bohm.denote_top _)

/-- A section-headed normal callback is witnessed by the original safety seed. -/
theorem callbackCovered_section_head (bs : BohmArgs 2) :
    CallbackCovered extendedPairs (.head 0 bs) := by
  apply callbackCovered_of_top_witness safety_generated.extended
  rw [Bohm.denote_head_values]
  change applyList ⊤ _ = ⊤
  exact applyList_top _

theorem callbackCovered_retraction_value :
    CallbackCovered extendedPairs (.head 1 .nil) := by
  intro r s hadm
  change r ≤ app extendedPairs (normalCallback (.head 1 .nil))
  have hh := strictness_generated.extended.callback_le (.head 1 .nil)
  change div ≤ app extendedPairs (normalCallback (.head 1 .nil)) at hh
  exact ((le_div_iff_strict r).mpr (admissible_strict hadm)).trans hh

/-- The DIV/BOT seed covers an entire head branch as soon as it exposes
the first argument. All later arguments may still use both variables. -/
theorem callbackCovered_retraction_head {b : Bohm 2} (bs : BohmArgs 2)
    (hb : b.denote (pairEnv div ⊥) ≠ ⊥) :
    CallbackCovered extendedPairs (.head 1 (.cons b bs)) := by
  apply callbackCovered_of_top_witness strictness_generated.extended
  rw [Bohm.denote_head_values]
  change applyList (app div (b.denote (pairEnv div ⊥))) _ = ⊤
  rw [div_eq_top_of_ne_bot hb, applyList_top]

end Behavior

theorem Completion.ADefinable_of_callback_reconstruction
    (h : ∀ b : Bohm 2, Behavior.CallbackCovered Behavior.extendedPairs b) :
    Completion.ADefinable :=
  Completion.ADefinable_of_extended_complete ((Behavior.pair_bound_iff_normal_callbacks _).mpr h)

end Hstar.Observation
