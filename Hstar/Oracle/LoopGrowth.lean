module

public import Hstar.Oracle.LoopConversion
import Hstar.Oracle.LoopRead

/-! # Formation from recursive observation and local decoding
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite (Alphabet)
open LocalData (Syntax)
open Sequent
variable {a : Alphabet}
variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop}

theorem Reduction.growth (e : Reduction a) (c : Logic r) :
    Growth r ((stream a).guard a) := e.callback.growth c

end Loop

end Hstar.Observation.Completion.Reflection
