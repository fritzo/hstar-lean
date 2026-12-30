module

public import Hstar.Oracle.ClassicalExchange
public import Hstar.Oracle.ClassicalTransport
public import Hstar.Oracle.MixedExchange
import Hstar.Oracle.ClassicalLogic
import Hstar.Oracle.ShortExchange

/-! # Transport of a ten-clause logic through arbitrary extensions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Leibniz
open Mixed UnaryHorn

theorem profile : compact.length = 10 ∧ ordinary.length = 11 := ⟨rfl,rfl⟩

theorem bounds {k : Clause Unit} (i : k ∈ compact) :
    Raw.restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : compact.all (fun x => Raw.restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

theorem no_eq : noEquations ordinary := by
  have m : ordinary.all (fun x => decide (x.equations = 0)) := rfl
  intro c i
  exact of_decide_eq_true (List.all_eq_true.mp m c i)

theorem exact (r : List Rule) (p : Mixed.Fact) :
    Derives (present compact r) p ↔ Derives (present ordinary r) p :=
  replace_core (fun _ i => (bounds i).2.2.1) no_eq (fun _ => equivalence) r p

def extend (xs : Presentation) :=
  given Audit.Short.law ++ (Exchange.reflect :: (Mixed.base ++ xs.map plain))

theorem extend_iff (xs ys : Presentation) (r : List Rule) (p : Mixed.Fact) :
    Derives (extend (xs ++ ys) ++ r) p ↔
      Derives (present xs (Exchange.reflect :: (ys.map plain ++ r))) p := by
  apply permute
  intro c
  simp only [extend,present,List.map_append,List.mem_append,List.mem_cons]
  tauto

theorem change_logic (xs : Presentation) (r : List Rule) (p : Mixed.Fact) :
    Derives (extend (compact ++ xs) ++ r) p ↔ Derives (extend (ordinary ++ xs) ++ r) p := by
  rw [extend_iff,extend_iff,exact]

theorem arithmetic {xs : Presentation} {ys : List Rule}
    (e : ∀ c, c ∈ extend (ordinary ++ xs) ↔ c ∈ ys) (p : Mixed.Fact) :
    Derives (extend (compact ++ xs)) p ↔ Derives ys p := by
  have i := change_logic xs [] p
  rw [List.append_nil,List.append_nil] at i
  exact i.trans (permute e p)

end Leibniz

end Flat

end Hstar.Observation.Completion.Reflection
