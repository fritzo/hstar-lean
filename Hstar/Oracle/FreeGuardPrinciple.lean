module

import Hstar.Oracle.SwitchProof
import Hstar.Oracle.DiagonalPrinciple
public import Hstar.Oracle.DiagonalCode
public import Hstar.Oracle.FlatCompile
public import Hstar.Oracle.SwitchCases
import Hstar.Oracle.FreeGuardCompare
import Hstar.Oracle.FreeGuardMono

/-! # Every pair of programs defines a carrier with a direct membership action
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Domain
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
open Delta (alphabet code red Plain Program)
local infixl:70 " ▹ " => Term.app
variable {a : Alphabet}

def check (a : Alphabet) (w : Syntax a) :=
  let b := basis (Syntax a)
  b.ap (term a Choice.inspect) (b.ap (term a Choice.use) w)

def guard (a : Alphabet) (p w : Syntax a) :=
  let b := basis (Syntax a)
  let x := b.atom (b.ap (term a .c) p) b.ci
  let y := b.atom (b.dot p (b.ap b.unc (check a w))) (b.dot p (b.ap b.k b.ci))
  b.push x y

theorem formed {r : Syntax a → Syntax a → Prop} (l : Steps r) (p w : Syntax a) :
    r (guard a p w) (guard a p w) := l.pair_ok (l.test _ _) (l.test _ _)

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : ∀ p w, Collect r (guard a p w) (member a .j)
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

local notation "A" => Sequent.basis Program
local notation "B" => Sequent.basis Plain
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "CI" => Shallow.Basis.ci B
local notation "pack" => Sequent.repack Plain
local notation "D" => Cell.eq (U := Plain) (Loop.Callback.observer (callback red)) CI
local notation "R" => code (Loop.tape alphabet)
local notation "M" => check alphabet (code Choice.arms)
variable {r : Program → Program → Prop}

theorem compare_of (l : Steps r) (w : Loop.Compares (entail r) (callback red).tape) :
    entail r D (Cell.eq (comp R (ap (B).unc M)) (comp R (ap K CI))) := by
  apply (callback red).on_points l.logic w
  have t := l.logic.pull (Choice.inspect_eq l.logic w) pack
  erw [Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,Cell.eq_pull (U := Plain) M (comp CI hd)] at t
  unfold Sequent.repack at t
  rw [(B).tl_push,(B).hd_push,(B).assoc,(B).hd_push] at t
  unfold Loop.Callback.view
  erw [Frame.beta (U := Plain) M,(B).constant,(callback red).machine.applyConst]
  exact t

theorem contains_of (l : Steps r) (w : Loop.Compares (entail r) (callback red).tape) :
    r (data alphabet) (guard alphabet R (code Choice.arms)) := by
  have k := compare_of l w
  erw [entail,General.erase_data,erase_eq (U := Program)] at k
  exact l.meet (l.test _ _) k

theorem compare (l : Rules r) (f : FixRespect.Plain A r (code .leastFixedPoint)) :
    entail r D (Cell.eq (comp R (ap (B).unc M)) (comp R (ap K CI))) :=
  compare_of l.toSteps (Theory.compare_of l f red)

theorem contains (l : Rules r) (f : FixRespect.Plain A r (code .leastFixedPoint)) :
    r (data alphabet) (guard alphabet R (code Choice.arms)) :=
  contains_of l.toSteps (Theory.compare_of l f red)

theorem recover (c : Core alphabet r) : Theory alphabet .j r := by
  refine ⟨c.toRules,?_,c.fixed⟩
  exact c.collect_smaller (c.test _ _) (formed c.toSteps _ _) (c.test _ _)
    (contains c.toRules c.fixed) (c.sets _ _)

end Domain

end Flat

end Hstar.Observation.Completion.Reflection
