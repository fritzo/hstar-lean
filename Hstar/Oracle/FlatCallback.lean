module

public import Hstar.Oracle.LoopRead
public import Hstar.Oracle.FlatShape

/-! # The same observation laws work with either representation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
open LocalData (Syntax term machine tags)
open Reflection.Finite (Alphabet)
open Sequent.Guarded Loop
variable {a : Alphabet}
local notation "U" => Bare (Syntax a)
local notation "T" => term a
local notation "B" => basis (Bare (Syntax a))

def machineOf (a : Alphabet) : Machine (Bare (Syntax a)) where
  decoder := (machine a).decoder
  right := (machine a).right
  fold := (machine a).fold
  iter := ⟨rfl,rfl,Frame.drop⟩
  seed := (machine a).seed
  applyConst := (machine a).applyConst
  branch := (machine a).branch
  unfoldFold := (machine a).unfoldFold

def callback (e : Loop.Reduction a) : Loop.Callback U where
  machine := machineOf a
  observer := T (stream a).observer
  tape := T (tape a)
  branch := T (branch a)
  post := T (post a)
  turn := e.turn
  box := e.box
  kernel := e.callback.kernel
  decode := e.decode
  zeroEq := e.zeroEq
  head := e.beta (observer a)
  tail := e.beta (later a)
  push := e.beta (Loop.advance a)

end Flat

end Hstar.Observation.Completion.Reflection
