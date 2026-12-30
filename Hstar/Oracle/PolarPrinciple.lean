module

public import Hstar.Oracle.PairInduction
import Hstar.Oracle.GuardedTranslation
public import Hstar.Oracle.DiagonalPrinciple
public import Hstar.Oracle.PolarLogic
import Hstar.Oracle.PolarScott

/-! # Comprehension and arithmetic from biorthogonal closure
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
open Delta (alphabet code Program Plain red)
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}

def formula (a : Alphabet) (q : Syntax a) :=
  let b := basis (Syntax a)
  let allQ (p : Syntax a) := b.all (negative p)
  let x := b.dot b.hd b.tl
  let zero (u v : Syntax a) := b.atom (b.sub u v) (b.ap b.k b.bot)
  let y := b.dot q (Hull.skip (Syntax a))
  let p := allQ (implies (allQ (implies y (zero x b.hd))) (zero b.hd x))
  let m := member a boxed
  allQ (b.push (implies m p) (implies p m))

def premise (a : Alphabet) :=
  let b := basis (Syntax a)
  let x := b.dot b.hd b.tl
  let y := b.dot b.tl b.tl
  let observe u := b.bin (term a .b) b.hd (b.dot b.ci u)
  b.push (b.atom (observe x) (observe y)) (negative (b.atom x y))

def conclusion (a : Alphabet) :=
  let b := basis (Syntax a)
  b.atom (b.sub b.hd (b.ap b.k b.top)) (b.sub b.hd (b.ap b.k b.bot))

def Sets (a : Alphabet) (r : Syntax a → Syntax a → Prop) :=
  let b := basis (Syntax a)
  ∀ q, r q q → r (b.all (formula a q)) (failure (Syntax a))

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Steps r where
  sets : Sets a r
  apart : r (premise a) (conclusion a)
  fixed : Pairs.Induct a r

local notation "B" => basis Program
local notation "hd" => Shallow.Basis.hd (basis Plain)
local notation "tl" => Shallow.Basis.tl (basis Plain)
local notation "M" => Sorts.holds (sorts alphabet boxed) hd
local notation "L" => sorts alphabet boxed
local notation "Q" => Cell Plain

theorem erase_formula (q : Q) :
    erase (Orthogonal.names M q) = formula alphabet (erase q) := by
  simp only [Orthogonal.names,iffQuery,Orthogonal.closed,erase_all,erase_meet,erase_arrow]
  unfold Orthogonal.zero Sorts.holds
  simp only [sorts]
  erw [erase_pull (U := Program) q,erase_eq (U := Program),erase_eq (U := Program),
    erase_eq (U := Program)]
  rfl

variable {r : Program → Program → Prop} (c : Core alphabet r)
include c

theorem envelope (q : Q) : Covers (entail r) (Orthogonal.names M q) := by
  apply c.logic.use_existence
  rw [entail,FixRespect.erase_reject,erase_formula]
  have e : erase (absurdQ Plain) = failure Program := erase_eq (U := Program) _ _
  rw [e]
  exact c.sets _ (c.reflexive q)

theorem names (q : Q) : Covers (entail r) ((L).names q) := by
  have w := Pairs.compare c.toSteps c.fixed red
  intro p h
  have a : entail r Orthogonal.premise Orthogonal.conclusion := by
    rw [entail,Orthogonal.premise,Orthogonal.conclusion,erase_meet,erase_neg]
    erw [erase_eq (U := Program),erase_eq (U := Program),erase_eq (U := Program)]
    exact c.apart
  apply Orthogonal.covers c.logic w a (envelope c) q p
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
      ((B).bin (code boxed) hd ((B).dot (B).i tl)) ((B).dot (B).i tl))
    (names c) i
end Double

end Flat

end Hstar.Observation.Completion.Reflection
