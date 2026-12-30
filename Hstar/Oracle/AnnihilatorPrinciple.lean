module

public import Hstar.Oracle.AnnihilatorLogic
public import Hstar.Oracle.PolarPrinciple
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.GuardedTranslation
public import Hstar.Oracle.PolarScott

/-! # Comprehension and arithmetic from the annihilator of arbitrary predicates
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open Delta (alphabet code Program Plain red)
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}

def formula (a : Alphabet) (q : Syntax a) :=
  let b := basis (Syntax a)
  let allQ (p : Syntax a) := b.all (negative p)
  let x := b.dot b.hd b.tl
  let zero (u v : Syntax a) := b.atom (b.sub u v) (b.ap b.k b.bot)
  let y := b.dot q (Annihil.skip (Syntax a))
  let p := allQ (implies y (zero x b.hd))
  let m := zero x b.hd
  allQ (b.push (implies m p) (implies p m))

def Sets (a : Alphabet) (r : Syntax a → Syntax a → Prop) :=
  let b := basis (Syntax a)
  ∀ q, r q q → r (b.all (formula a q)) (failure (Syntax a))

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Steps r where
  sets : Sets a r
  apart : r (Double.premise a) (Double.conclusion a)
  fixed : Pairs.Induct a r

local notation "B" => basis Program
local notation "hd" => Shallow.Basis.hd (basis Plain)
local notation "tl" => Shallow.Basis.tl (basis Plain)
def zeroSorts (a : Alphabet) :=
  Guarded.unrestricted (sorts a .j).data
local notation "L" => zeroSorts alphabet
local notation "Q" => Cell Plain

theorem erase_formula (q : Q) :
    erase (Annihil.names q) = formula alphabet (erase q) := by
  simp only [Annihil.names,iffQuery,Annihil.tests,erase_all,erase_meet,erase_arrow]
  unfold Orthogonal.zero
  erw [erase_pull (U := Program) q,erase_eq (U := Program)]
  rfl

open Hstar.Algebra Audit
open Formal (first second pointwise)
local infixr:60 " ◆ " => Term.comp
local notation "W" => Orthogonal.bright
def observer := pointwise (Term.b ◆ first) (.app .k W)

theorem compose_eq :
    (B).sub ((B).dot (code observer) tl) hd =
      (B).sub ((B).dot hd tl) ((B).dot (code W) hd) := by
  apply red.beta (x := pointwise (observer ◆ second) first)
    (y := pointwise (first ◆ second) (W ◆ first))
  apply open_base.ext
  intro e
  simp only [observer,shared,compose,act,Algebra.k_apply,Algebra.b_apply]

variable {r : Program → Program → Prop} (c : Core alphabet r)
include c

theorem envelope (q : Q) : Covers (entail r) (Annihil.names q) := by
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
  apply Annihil.collect c.logic (Orthogonal.hit c.logic w) (Orthogonal.miss c.logic w a)
    compose_eq (envelope c) q p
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
      ((B).sub ((B).dot (B).i tl) hd) ((B).ap (B).k (B).bot))
    (names c) i
end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
