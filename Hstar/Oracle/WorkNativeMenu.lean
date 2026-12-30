module

public import Hstar.Oracle.WorkMenu
public import Hstar.Oracle.WorkSupportRules

/-! # Optional zero-test rules on ordinary program facts
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Menu

def detector : Block := ⟨Support.recursion,Support.recursion_ok⟩
def iteration : Block := ⟨Support.iteration,Support.iteration_ok⟩
def post : Block := ⟨Support.localLaws,Support.local_ok⟩
def signs : Block := ⟨Support.signs,Support.signs_ok⟩
def compare : Block := ⟨Support.compare,Support.compare_ok⟩

end Menu

end Hstar.Observation.Completion.Reflection.Work
