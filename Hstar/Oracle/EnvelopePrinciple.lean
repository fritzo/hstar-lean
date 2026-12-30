module

public import Hstar.Oracle.EnvelopeScott
public import Hstar.Oracle.PairInduction
import Hstar.Oracle.GuardedTranslation

/-! # Comprehension and arithmetic from names for arbitrary predicates
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace LocalJoin
open Delta (alphabet code Program Plain red)
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}

def formula (a : Alphabet) (q : Syntax a) :=
  let b := basis (Syntax a)
  let key := b.atom (term a Hull.select) (b.ap b.k b.k)
  let check := b.atom (term a Hull.inspect) (term a Hull.look)
  let m := member a .j
  let allQ (p : Syntax a) := b.all (negative p)
  let x := b.dot q (b.lift b.tl)
  let y := b.dot q (Hull.skip (Syntax a))
  let allY := allQ (implies y check)
  let exposed := allQ (implies key (implies allY (b.dot x b.tl)))
  allQ (b.push (implies x m) (implies m exposed))

def Sets (a : Alphabet) (r : Syntax a → Syntax a → Prop) :=
  let b := basis (Syntax a)
  ∀ q, r q q → r (b.all (formula a q)) (failure (Syntax a))

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Steps r where
  sets : Sets a r
  fixed : Pairs.Induct a r

local notation "B" => basis Program
local notation "hd" => Shallow.Basis.hd (basis Plain)
local notation "tl" => Shallow.Basis.tl (basis Plain)
local notation "M" => Sorts.holds (sorts alphabet Term.j) hd
local notation "L" => sorts alphabet Term.j
local notation "Q" => Cell Plain

theorem erase_formula (q : Q) :
    erase (Hull.names Hull.key Hull.check M q) = formula alphabet (erase q) := by
  simp only [Hull.names,Hull.row,Hull.expose,erase_all,erase_meet,erase_arrow]
  unfold Hull.key Hull.check Sorts.holds
  simp only [sorts]
  erw [erase_pull (U := Program) q,erase_pull (U := Program) q,erase_pull (U := Program)]
  erw [erase_pull (U := Program) q,erase_eq (U := Program),erase_eq (U := Program),
    erase_eq (U := Program)]
  rfl

variable {r : Program → Program → Prop} (c : Core alphabet r)
include c

theorem envelope (q : Q) : Covers (entail r) (Hull.names Hull.key Hull.check M q) := by
  apply c.logic.use_existence
  rw [entail,FixRespect.erase_reject,erase_formula]
  have e : erase (absurdQ Plain) = failure Program := erase_eq (U := Program) _ _
  rw [e]
  exact c.sets _ (c.reflexive q)

theorem names (q : Q) : Covers (entail r) ((L).names q) := by
  have w := Pairs.compare c.toSteps c.fixed red
  intro p h
  apply Hull.covers c.logic w (envelope c) q p
  rw [Sorts.names,Cell.meet_pull] at h
  have t : (((L).sets.pull hd).pull (repack Plain)) = trivialQ Plain := by
    change ((trivialQ Plain).pull _).pull _ = _
    rw [unit_pull,unit_pull]
  erw [t] at h
  exact c.logic.trans (c.logic.pair (c.logic.truth _) (c.logic.refl _)) h

theorem compile {Γ : Power.Ctx} {p : Power.Pred Γ} (i : Power.Deriv .full p) :
    entail r ((L).env Γ) ((L).lang.translate p) :=
  Guarded.Iteration.sorted (s := L) c.logic ((callback red).growth c.logic)
    ((callback red).reads c.logic) ((callback red).equation c.logic
      (Pairs.compare c.toSteps c.fixed red)
      ((B).bin (code .j) hd ((B).dot (B).i tl)) ((B).dot (B).i tl))
    (names c) i
end LocalJoin

end Flat

end Hstar.Observation.Completion.Reflection
