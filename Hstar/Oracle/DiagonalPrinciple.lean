module

public import Hstar.Oracle.FlatCompile
public import Hstar.Oracle.DiagonalCode
import Hstar.Oracle.DiagonalProof

/-! # A datatype-independent collection rule and a syntactic instance
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)

def boxed := Term.comp .j Term.box

/-- At (x,y), compare the results of observing x and y through the test. -/
def Checks (a : Alphabet) (r : Syntax a → Syntax a → Prop) (d t : Syntax a) :=
  let b := basis (Syntax a)
  let row := b.push (b.dot d b.tl) (b.dot d b.hd)
  let z := b.ap b.k b.bot
  let u := b.bin t b.tl b.hd
  let f x := b.bin (term a .b) u (b.dot b.ci x)
  r d (b.atom (b.sub t b.i) (b.ap b.k b.i)) ∧
    r row (b.atom (b.sub u z) z) ∧ r row (b.atom (f b.tl) (f b.hd))

/-- The domain is itself a query, with no label for its datatype. -/
def CollectOn (a : Alphabet) (r : Syntax a → Syntax a → Prop) :=
  ∀ d t, Checks a r d t → Collect r d (member a boxed)

structure General (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : CollectOn a r
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

namespace General
open Delta (alphabet red code Plain Program)
variable {r : Program → Program → Prop}
local notation "A" => Sequent.basis Program
local notation "h1" => Shallow.Basis.hd A
local notation "h2" => Shallow.Basis.tl A
local notation "D" => Cell.eq (U := Plain) (Loop.Callback.observer (callback red))
  (Shallow.Basis.ci (Sequent.basis Plain))
local notation "two" => Cell.meet (Cell.pull D h2) (Cell.pull D h1)

theorem erase_data : erase D = data alphabet := erase_eq (U := Program) _ _

theorem erase_two :
    erase two = (A).push ((A).dot (data alphabet) h2) ((A).dot (data alphabet) h1) := by
  rw [erase_meet]
  erw [erase_pull (U := Program) _ h2,erase_pull (U := Program) _ h1,erase_data]

theorem checks (l : Rules r) (fixed : FixRespect.Plain A r (code .leastFixedPoint)) :
    Checks alphabet r (data alphabet) (code Delta.same) := by
  have w := Theory.compare_of l fixed red
  have i := Delta.diagonal l.logic w
  have j := Delta.strictness l.logic w
  have k := Delta.leibniz l.logic w
  rw [entail,erase_data] at i
  erw [entail,erase_two] at j k
  erw [erase_eq (U := Program)] at i j k
  exact ⟨i,j,k⟩

theorem instanceOf (c : General alphabet r) : Theory alphabet boxed r :=
  ⟨c.toRules,c.sets _ _ (checks c.toRules c.fixed),c.fixed⟩

end General

end Flat

end Hstar.Observation.Completion.Reflection
