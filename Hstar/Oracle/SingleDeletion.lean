module

public import Hstar.Oracle.SingleLists
public import Hstar.Oracle.TwinDeletion

/-! # Soundness for all facts and a strict deletion in the twelve-clause list
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Flat Mixed

theorem carrier_sound {p : Mixed.Fact} (i : Derives carrier p) : TrueIn Exchange.meaning p := by
  have h := (Leibniz.carrier_iff p).mp ((carrier_iff p).mp i)
  exact ((Rejection.Feedback.short_iff p).mp h).sound Rejection.Feedback.model

theorem localJoin_sound {p : Mixed.Fact} (i : Derives localJoin p) : TrueIn Exchange.meaning p := by
  have h := (Leibniz.localJoin_iff p).mp ((localJoin_iff p).mp i)
  exact ((LocalJoin.Feedback.short_iff p).mp h).sound LocalJoin.Feedback.model

theorem polar_sound {p : Mixed.Fact} (i : Derives polar p) : TrueIn Exchange.meaning p := by
  have h := (Leibniz.polar_iff p).mp ((polar_iff p).mp i)
  exact ((Double.Feedback.short_iff p).mp h).sound Double.Feedback.model

theorem vanish_sound {p : Mixed.Fact} (i : Derives vanish p) : TrueIn Exchange.meaning p := by
  have h := (Leibniz.vanish_iff p).mp ((vanish_iff p).mp i)
  exact ((Annihilator.Feedback.short_iff p).mp h).sound Annihilator.Feedback.model

def without := Leibniz.extend (core Annihilator.collectRule)

theorem without_iff (p : Mixed.Fact) : Derives without p ↔ Derives Twin.short p := by
  have h := same Annihilator.collectRule [] p
  have i := Leibniz.same Annihilator.collectRule [] p
  simp only [List.append_nil] at h i
  exact h.trans i

theorem deletion :
    vanish = Leibniz.extend (core Annihilator.collectRule ++ [Double.separation]) ∧
    without = Leibniz.extend (core Annihilator.collectRule) ∧
    Derives vanish Twin.goal ∧ ¬ Derives without Twin.goal :=
  ⟨rfl,rfl,(vanish_arithmetic Twin.sentence).1 Twin.proof,
    fun i => Twin.missing ((without_iff _).mp i)⟩

end Single

end Hstar.Observation.Completion.Reflection
