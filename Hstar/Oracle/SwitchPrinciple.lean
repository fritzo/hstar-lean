module

public import Hstar.Oracle.SwitchCases
import Hstar.Oracle.SwitchProof
public import Hstar.Oracle.DiagonalCode
public import Hstar.Oracle.FlatCompile
import Hstar.Oracle.DiagonalPrinciple

/-! # Comprehension using a single equation on an arbitrary carrier
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Native
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)

def Cert (a : Alphabet) (r : Syntax a → Syntax a → Prop) (d w : Syntax a) :=
  let b := basis (Syntax a)
  let row := b.push (b.dot d b.tl) (b.dot d b.hd)
  let m := b.ap (term a Choice.use) w
  r row (b.atom (b.ap (term a Choice.inspect) m) (b.dot b.ci b.hd))

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : ∀ d w, Cert a r d w → Collect r d (member a .j)
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

open Delta (alphabet code red Program)
variable {r : Program → Program → Prop}
local notation "A" => Sequent.basis Program

theorem cert (l : Rules r) (fixed : FixRespect.Plain A r (code .leastFixedPoint)) :
    Cert alphabet r (data alphabet) (code Choice.arms) := by
  have i := Choice.inspect_eq l.logic (Theory.compare_of l fixed red)
  erw [entail,General.erase_two,erase_eq (U := Program)] at i
  exact i

theorem recover (c : Core alphabet r) : Theory alphabet .j r :=
  ⟨c.toRules,c.sets _ _ (cert c.toRules c.fixed),c.fixed⟩

end Native

end Flat

end Hstar.Observation.Completion.Reflection
