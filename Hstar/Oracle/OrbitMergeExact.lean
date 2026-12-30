module

public import Hstar.Oracle.OrbitMergeDerive
public import Hstar.Oracle.MixedExchange
public import Hstar.Oracle.SwitchPrinciple
import Hstar.Oracle.MixedImport
import Hstar.Oracle.NativeRead
import Hstar.Oracle.OrbitMerge

/-! # Derivable guarded equality is exactly a program merge on callback streams
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Exchange
open Mixed
open Delta (alphabet code red Program Plain)
open Loop.Ground (scott scott_decoder conversion)
open Loop (tape)
open Power (Base)
local notation "A" => Sequent.basis Program
local notation "B" => Sequent.basis Plain
local notation "D" => Cell.eq (U := Plain) (Loop.Callback.observer (callback red))
  (Shallow.Basis.ci B)
local infixl:70 " ▹ " => Term.app
variable {r : List Rule} (i : rules ⊆ r)
local notation "rel" => Raw.relation (a := alphabet) (available r)
include i

theorem underlying : lift Native.Bound.theory ⊆ r :=
  fun _ m => i (.tail _ m)

theorem core : Native.Core alphabet rel := by
  apply Native.closed_iff.mp
  rw [← Native.Bound.closed_iff red.computes]
  exact available_closed (underlying i) (a := LocalData.tags alphabet)
    (fun _ _ => (conversion scott_decoder ..).mp)

theorem entails (f g : Term) :
    Derives r (.holds (Formal.push f g)) ↔ rel (code f) (code g) :=
  (available_iff (underlying i) (a := LocalData.tags alphabet)
    (fun _ _ => (conversion scott_decoder ..).mp) _).symm

def guarded (f g : Term) :=
  Formal.push (Spell.guard scott .num) (Spell.atom f g)

theorem orbit (f g : Term) :
    Derives r (.holds (guarded f g)) ↔
      Derives r (.eq (tape scott ▹ f) (tape scott ▹ g)) := by
  rw [← exchange i,key,guarded,entails i,entails i]
  have c := core i
  have w := Theory.compare_of c.toRules c.fixed red
  have e := (callback red).exchange c.toRules.logic w (code f) (code g)
  erw [entail,entail,General.erase_data,erase_eq (U := Program),erase_eq (U := Program),
    erase_eq (U := Program)] at e
  exact e

end Exchange

end Flat

end Hstar.Observation.Completion.Reflection
