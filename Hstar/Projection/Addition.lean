module

public import Hstar.Projection.Computation
public import Hstar.Projection.Transfer

/-! # Addition commutes by dependent elimination

The proof uses the same recursion and conversion rules as general terms.
Its final equation projects to the guarded binary addition query.
-/
@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
variable {n : ℕ}

namespace Raw

def nat : Raw n := .data .nat .nil
def inc : Raw n := .lam nat (.succ (.var 0))
def step : Raw n := .lam nat inc
def add (x y : Raw n) := recur .nat .nil y step x

end Raw

namespace Addition
open Representation
local notation "V" => Exp.var
variable {g : Ctx n} {x y : Exp n}

abbrev Num (g : Ctx n) (x : Exp n) := Derives g (.has x .nat)
abbrev Same (g : Ctx n) (x y : Exp n) := Derives g (proves (.eq x y))

theorem newest : Num (g.ext .nat) (V 0) := .convert .var (.raw Raw.nat.wk)

theorem older {i : Fin n} {a : Exp n} (h : Num g (V i)) : Num (g.ext a) (V i.succ) :=
  .convert (.reduce (.weaken h) (.raw (Raw.var i).wk)) (.raw Raw.nat.wk)

theorem increment : Derives g (.has Raw.inc.emit (.pi .nat .nat)) :=
  .lam (.nat 0) (.nat 0) (.succ newest)

theorem typed (hx : Num g x) (hy : Num g y) : Num g (x.add y) := by
  have s : Derives g (.has Raw.step.emit (.branch .nat .nil .nat)) :=
    .convert (.lam (.nat 0) (.pi (.nat 0) (.nat 0)) increment) (.symm (.raw
      (.pi .nat (.pi .nat (Raw.nat.under.inst (.succ (.var 0))).wk))))
  exact .convert (.recursor (k := .nat) (p := .nat) (.empty 0) (.nat 0)
    (.convert hy (.symm (.plug .nat .nil))) s hx) (.plug .nat x)

theorem zero (hy : Num g y) : Same g (Exp.add .nil y) y :=
  .eqSymm (.eqIntro hy (.symm (.iotaNil .nat .nil y Raw.step.emit)))

theorem next (hx : Num g x) (hy : Num g y) :
    Same g (x.succ.add y) (x.add y).succ := by
  have i : Derives g (.conv (.app Raw.step.emit x) Raw.inc.emit) :=
    .trans (.beta increment hx) (.plug .inc x)
  have j : Derives g (.conv (.app Raw.inc.emit (x.add y)) (x.add y).succ) :=
    .trans (.beta (.succ newest) (typed hx hy)) (.plug (.succ (.var 0)) _)
  exact .eqIntro (typed (.succ hx) hy)
    (.trans (.iotaNode (k := .nat) y Raw.step.emit (.empty 0) (.natLabel _) hx)
      (.trans (.congr i (.refl _)) j))

theorem congr (h : Same g x y) : Same g x.succ y.succ := .eqArg (.succ (.var 0)) h


def before (g : Ctx n) := (g.ext (.labels .nat .nil)).ext Exp.nat.wk

def during (g : Ctx n) (p : Raw (n + 1)) := (before g).ext p.under.emit

theorem current : Num (before g) (V 0) := .convert .var (.raw Raw.nat.wk.wk)

theorem inductionOn (p : Raw (n + 1)) (hx : Num g x)
    (tp : Derives (g.ext .nat) (.has p.emit .prop))
    (tq : Derives (before g) (.has (p.under.expand V) .prop))
    (z : Derives g (proves (p.expand (Fin.cases .nil V))))
    (s : Num (during g p) (V 1) → Derives (during g p) (proves (p.under.wk.expand V)) →
      Derives (during g p) (proves (p.under.under.under.expand (Fin.cases (.succ (V 1)) V)))) :
    Derives g (proves (p.expand (Fin.cases x V))) := by
  have t : Derives (before g) (.has p.under.emit .prop) :=
    .reduce tq (.symm (.raw p.under))
  have j : Derives (during g p) (proves (p.under.wk.expand V)) :=
    .convert (.hyp t) (.raw p.under.wk)
  exact .convert (.induction (k := .nat) p.emit (.empty 0) hx tp
    (.convert z (.symm (.plug p .nil)))
    (.convert (s (older current) j) (.symm (.plug p.under.under.under _)))) (.plug p x)

theorem rightZero (hx : Num g x) : Same g (x.add .nil) x := by
  refine inductionOn (.eq (.add (.var 0) .nil) (.var 0)) hx
    (.equal (typed newest .zero) newest) (.equal (typed current .zero) current) (zero .zero) ?_
  intro h ih
  exact .eqTrans (next h .zero) (congr ih)

theorem rightNext (hx : Num g x) {i : Fin n} (hy : Num g (V i)) :
    Same g (x.add (V i).succ) (x.add (V i)).succ := by
  refine inductionOn (.eq (.add (.var 0) (.succ (.var i.succ)))
      (.succ (.add (.var 0) (.var i.succ)))) hx
    (.equal (typed newest (.succ (older hy))) (.succ (typed newest (older hy))))
    (.equal (typed current (.succ (older (older hy)))) (.succ (typed current (older (older hy)))))
    (.eqTrans (zero (.succ hy)) (.eqSymm (congr (zero hy)))) ?_
  intro h ih
  exact .eqTrans (next h (.succ (older (older (older hy)))))
    (congr (.eqTrans ih (.eqSymm (next h (older (older (older hy)))))))

theorem commute (hx : Num g x) {i : Fin n} (hy : Num g (V i)) :
    Same g (x.add (V i)) ((V i).add x) := by
  refine inductionOn (.eq (.add (.var 0) (.var i.succ)) (.add (.var i.succ) (.var 0))) hx
    (.equal (typed newest (older hy)) (typed (older hy) newest))
    (.equal (typed current (older (older hy))) (typed (older (older hy)) current))
    (.eqTrans (zero hy) (.eqSymm (rightZero hy))) ?_
  intro h ih
  exact .eqTrans (next h (older (older (older hy))))
    (.eqTrans (congr ih) (.eqSymm (rightNext (older (older (older hy))) h)))

theorem derivation : Derives numeric (proves (formula commutes)) :=
  commute (older newest) newest

def equation : Raw 11 :=
  .eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1))

theorem checked : Raw.Proved numeric equation :=
  ⟨⟨.ext .nat (.ext .nat .root (.nat 0)) (.nat 0),
    .equal (typed (older newest) newest) (typed newest (older newest))⟩,derivation⟩

theorem replay : Arithmetic.Projects levels sums := Examples.addComm checked.2

open Reflection Work in
theorem universal : Proves Unified.bundle (truth (CIC.target numeric (proves equation.emit))) :=
  Raw.transfer checked

end Addition

end Hstar.Observation.Completion.Projection.CIC
