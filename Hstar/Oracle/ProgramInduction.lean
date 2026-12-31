module

public import Hstar.Oracle.StageInduction
public import Hstar.Oracle.ProgramOrderTheory

/-! # Order reasoning from observer induction in arbitrary algebras -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
variable {A : Type} {o : Ops A} {s : Bundle}
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => Term.bottom
local notation "J" => Indexed.combine
local notation "K" => Term.k

namespace Interprets
variable (m : Interprets o s)
include m

theorem join (x y : Term) : o.const (x.join y) = J o (o.const x) (o.const y) := by
  change o.const (.app (.app .j x) y) = _
  rw [m.ap,m.ap,Indexed.combine,m.post]

theorem comp (x y : Term) : o.const (x.comp y) = product o (o.const x) (o.const y) := by
  rw [Term.comp,m.ap,m.ap,product,m.post]

theorem point (x : Term) (y : A) : o.ap (o.const x) y = o.post x y :=
  (m.post ..).symm

end Interprets

namespace Ordered
variable (h : Ordered o)
  {x y z f g : A}
include h

theorem antisymm (i : Below o x y) (j : Below o y x) : x = y :=
  j.symm.trans ((h.comm y x).trans i)

theorem trans (i : Below o x y) (j : Below o y z) : Below o x z := by
  change J o x z = z
  exact (congrArg (J o x) j.symm).trans ((h.assoc ..).symm.trans
    ((congrArg (J o · z) i).trans j))

theorem ap (i : Below o f g) (x : A) : Below o (o.ap f x) (o.ap g x) :=
  (h.distribute f g x).symm.trans (congrArg (o.ap · x) i)

theorem argument (f : A) (i : Below o x y) : Below o (o.ap f x) (o.ap f y) := by
  have k := h.mono f x y
  rwa [show J o x y = y from i] at k

theorem join_le (i : Below o x z) (j : Below o y z) : Below o (J o x y) z :=
  (h.assoc ..).trans ((congrArg (J o x) j).trans i)

theorem left (x y : A) : Below o x (J o x y) :=
  (h.assoc ..).symm.trans (congrArg (J o · y) (h.idem _))

theorem right (x y : A) : Below o y (J o x y) := by rw [h.comm]; exact h.left ..

theorem bottom_eq (i : Below o x (o.const BOT)) : x = o.const BOT :=
  h.antisymm i (h.bottom _)

variable (ind : Indexed.Induction o)
include ind

theorem observe (r f z : A) (i : Below o (o.ap r (o.const BOT)) z)
    (k : ∀ x, Below o (o.ap r x) z → Below o (o.ap r (o.ap f x)) z) :
    Below o (o.ap r (o.post Y f)) z := by
  let u := product o (o.post .j z) r
  have e (x : A) : Indexed.unchanged o u x ↔ Below o (o.ap r x) z := by
    rw [Indexed.unchanged,show u = product o _ _ from rfl,h.compose,h.compose]
    change J o z (o.ap r x) = J o z (o.ap r (o.const BOT)) ↔ _
    rw [h.comm z,h.comm z,show J o (o.ap r (o.const BOT)) z = z from i]
    rfl
  exact (e _).mp (ind f u fun x j => (e _).mpr (k x ((e x).mp j)))

theorem least (i : Below o (o.ap f x) x) : Below o (o.post Y f) x := by
  have e (y : A) : Indexed.unchanged o (o.post .j x) y ↔ Below o y x := by
    change J o x y = J o x (o.const BOT) ↔ _
    rw [h.comm x,h.comm x,show J o (o.const BOT) x = x from h.bottom _]
    rfl
  exact (e _).mp (ind f _ fun y j => (e _).mpr (h.trans (h.argument _ ((e y).mp j)) i))

theorem strict (f : A) : Below o (o.ap f (o.const BOT)) (o.const BOT) ↔
    Below o (o.post Y f) (o.const BOT) := by
  refine ⟨h.least ind,fun k => ?_⟩
  have a := h.fixed f
  rw [h.bottom_eq k] at a
  rw [← a]
  exact h.idem _

theorem fixed_mono (i : Below o f g) : Below o (o.post Y f) (o.post Y g) := by
  apply h.least ind
  have j := h.ap i (o.post Y g)
  rwa [← h.fixed] at j

theorem rotate (f g : A) : o.post Y (product o f g) = o.ap f (o.post Y (product o g f)) := by
  have l (x y : A) :
      Below o (o.post Y (product o x y)) (o.ap x (o.post Y (product o y x))) := by
    apply h.least ind
    rw [h.compose,← h.compose y,← h.fixed]
    exact h.idem _
  apply h.antisymm (l _ _)
  have k := h.argument f (l g f)
  rwa [← h.compose f,← h.fixed] at k

theorem simulate (r : A) (i : Below o (o.ap r (o.const BOT)) (o.const BOT))
    (k : Below o (product o r f) (product o g r)) :
    Below o (o.ap r (o.post Y f)) (o.post Y g) := by
  apply h.observe ind _ _ _ (h.trans i (h.bottom _))
  intro x j
  have l := h.ap k x
  rw [h.compose,h.compose] at l
  have a := h.trans l (h.argument g j)
  rwa [← h.fixed] at a

end Ordered
end Hstar.Observation.Completion.Reflection.FirstOrder
