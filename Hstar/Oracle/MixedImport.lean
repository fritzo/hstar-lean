module

public import Hstar.Oracle.MixedExchange
import Hstar.Oracle.NativeRead

/-! # Equality imports are admissible, even after arbitrary sound additions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Exchange
open Mixed
open Delta (alphabet code)
local notation "B" => Sequent.basis Delta.Program
local notation "eqn" => Shallow.Basis.atom B
local infixl:70 " ▹ " => Term.app

theorem seed (x : Term) : Native.Bound.theory.Derives () (key x x) := by
  rw [Native.Bound.all_keys,Native.meaning]
  let t := code (.app .k .bottom)
  change UnaryHorn.Least Native.rules () (a := LocalData.tags alphabet)
    ((B).push (eqn t t) (eqn (code x) (code x)))
  rw [Native.least_iff]
  exact fun _ c => c.identity (c.test t t) _

variable {r : List Rule} {f g x y : Term}

theorem push_congr (i : Derives r (.eq f g)) (j : Derives r (.eq x y)) :
    Derives r (.eq (Formal.push f x) (Formal.push g y)) :=
  .ap (.ap (.refl .s) (.ap (.refl (.app .b .pair)) i)) j

theorem atom_congr (i : Derives r (.eq f g)) (j : Derives r (.eq x y)) :
    Derives r (.eq (Spell.atom f x) (Spell.atom g y)) :=
  .ap (.refl (.app .b .k)) (push_congr i j)

theorem key_congr (i : Derives r (.eq x y)) : Derives r (.eq (key x x) (key x y)) :=
  push_congr (.refl _) (atom_congr (.refl _) i)

theorem exchange (u : rules ⊆ r) :
    Derives r (.holds (key x y)) ↔ Derives r (.eq x y) := by
  refine ⟨merge (u (.head _)),fun e => ?_⟩
  have k := of_unary (l := Native.Bound.theory) (seed x)
  exact .convert (k.weaken (fun _ m => u (.tail _ m))) (key_congr e)

theorem exact (x y : Term) :
    Derives rules (.holds (key x y)) ↔ Derives rules (.eq x y) :=
  exchange (List.Subset.refl _)

end Exchange

end Flat

end Hstar.Observation.Completion.Reflection
