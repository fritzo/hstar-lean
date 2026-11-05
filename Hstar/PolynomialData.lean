module

public import Hstar.AlgebraicTypes
public import Hstar.ConjugationCompleteness
import Hstar.AApplications
import Hstar.CallbackObservations
import Hstar.MaskDensity
import Hstar.ObservationContinuity
import Hstar.ZeroCompositeDensity

/-!
# Constructor joins retain arbitrary observations of raw polynomial casts

Finite rounding gives actual constructor joins below each raw output. The
exact A trace rule supplies a profile cover, and directed finite joins then
transfer that cover through arbitrary contexts. In particular, one shared
constructor join witnesses all demands from duplicated uses of the output.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar

open Observation Observation.Behavior

namespace Polynomial

/-- Actual trace coverage is stronger than leastness among definable bounds. -/
def Cast.TraceCover {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) (f : Behavior) : Prop :=
  ∀ args, args ∈ (app cast.raw f).traces ↔ ∃ r s, Algebra.Admissible r s ∧
    args ∈ (app (cast.transport r s) f).traces

private theorem exists_code (f : Behavior) : ∃ code : Code, ofCode code = f := by
  induction f using Quotient.inductionOn with | h code => exact ⟨code, rfl⟩

theorem constructor_join_profile_cover {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    {f : Behavior} (ht : cast.TraceCover f) (hf : Valid arity f)
    (args : List Code) (ha : args ∈ (app cast.raw f).traces) :
    ∃ v, ConstructorJoin arity v ∧ v ≤ app cast.raw f ∧ args ∈ v.traces := by
  obtain ⟨r, s, hadm, ha⟩ := (ht args).mp ha
  obtain ⟨t, ht⟩ := exists_code (cast.transport r s)
  let c : Context := args.foldl Context.appLeft (.appRight t .hole)
  have hc (x : Behavior) : c.act x = applyList (app (cast.transport r s) x) (args.map ofCode) := by
    rw [Context.fold_appLeft_act]
    change applyList (app (ofCode t) x) _ = _
    rw [ht]
  have hn : c.act f ≠ ⊥ := by
    rw [hc]
    exact (trace_iff_applyList_ne_bot _ args).mp ha
  obtain ⟨b, hb, hn⟩ := c.bohm_ne_bot hn
  obtain ⟨v, hv, _, hl, hu⟩ := round_closed_constructed cast b
    (fun z => (applyList_mono hb _).trans (hf z))
  refine ⟨v, hv, hl.trans (app_mono le_rfl hb), (trace_iff_applyList_ne_bot v args).mpr ?_⟩
  intro hz
  apply hn
  rw [hc]
  exact ((applyList_mono (hu r s hadm) _).trans_eq hz).antisymm _root_.bot_le

/-- Directedness combines all demands from a finite observation, including
when the raw value occurs several times after computation. -/
theorem constructor_join_context_density {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    {f : Behavior} (ht : cast.TraceCover f) (hf : Valid arity f)
    (c : Context) (hsource : c.act (app cast.raw f) ≠ ⊥) :
    ∃ v, ConstructorJoin arity v ∧ v ≤ app cast.raw f ∧ c.act v ≠ ⊥ := by
  obtain ⟨source, hs⟩ := exists_code (app cast.raw f)
  let family : Set Code := {code | ConstructorJoin arity (ofCode code) ∧ ofCode code ≤ app cast.raw f}
  have hne : family.Nonempty := ⟨.bot, .bot, _root_.bot_le⟩
  have hdir : ∀ b ∈ family, ∀ d ∈ family, ∃ e ∈ family, Less b e ∧ Less d e := by
    intro b hb d hd
    refine ⟨.join b d, ⟨.sup hb.1 hd.1, sup_le hb.2 hd.2⟩, ?_, ?_⟩
    · change ofCode b ≤ ofCode b ⊔ ofCode d
      exact le_sup_left
    · change ofCode d ≤ ofCode b ⊔ ofCode d
      exact le_sup_right
  have hcover : ∀ args, Probe source args → ∃ v ∈ family, Probe v args := by
    intro args ha
    have htrace : args ∈ (app cast.raw f).traces := by
      rw [← hs]
      exact ha
    obtain ⟨v, hv, hl, ha⟩ := constructor_join_profile_cover cast ht hf args htrace
    obtain ⟨code, hc⟩ := exists_code v
    refine ⟨code, ?_, ?_⟩
    · change ConstructorJoin arity (ofCode code) ∧ ofCode code ≤ app cast.raw f
      rw [hc]
      exact ⟨hv, hl⟩
    · change args ∈ (ofCode code).traces
      rwa [hc]
  have hsobs : Converges (c.fill source) := by
    apply (converges_iff_ne_bot _).mpr
    rwa [← Context.act_ofCode, hs]
  obtain ⟨v, hv, hh⟩ := context_profile_cover hne hdir hcover c hsobs
  refine ⟨ofCode v, hv.1, hv.2, ?_⟩
  rw [Context.act_ofCode]
  exact (converges_iff_ne_bot _).mp hh

private theorem act_compose (c d : Context) (x : Behavior) :
    (c.compose d).act x = c.act (d.act x) := by
  induction c with
  | hole => rfl
  | appLeft c t ih => exact congrArg (fun f => app f (ofCode t)) ih
  | appRight t c ih => exact congrArg (app (ofCode t)) ih

/-- A constructor-join bound can be transported through arbitrary contexts,
without assuming that the context preserves binary joins. -/
theorem context_le_of_constructor_joins {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    {f z : Behavior} (ht : cast.TraceCover f) (hf : Valid arity f) (c : Context)
    (h : ∀ v, ConstructorJoin arity v → v ≤ app cast.raw f → c.act v ≤ z) :
    c.act (app cast.raw f) ≤ z := by
  apply le_of_context_ne_bot
  intro d hd
  have hn : (d.compose c).act (app cast.raw f) ≠ ⊥ := by
    rwa [act_compose]
  obtain ⟨v, hv, hl, hn⟩ := constructor_join_context_density cast ht hf (d.compose c) hn
  rw [act_compose] at hn
  intro hz
  exact hn (((d.act_mono (h v hv hl)).trans_eq hz).antisymm _root_.bot_le)

end Polynomial

namespace Observation.Behavior

theorem maaybe_traceCover (f : Behavior) : Polynomial.Cast.TraceCover maaybeCast f :=
  fun args => aConstructor_head_trace_iff (Algebra.denote .maaybeTransport) [f] args

theorem suum_traceCover (f : Behavior) : Polynomial.Cast.TraceCover suumCast f :=
  fun args => aConstructor_head_trace_iff (Algebra.denote .suumTransport) [f] args

theorem prood_traceCover (f : Behavior) : Polynomial.Cast.TraceCover proodCast f :=
  fun args => aConstructor_head_trace_iff (Algebra.denote .proodTransport) [f] args

end Observation.Behavior
end Hstar
