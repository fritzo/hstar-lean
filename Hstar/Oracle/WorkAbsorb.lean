module

public import Hstar.Oracle.WorkRuleCompiler

/-! # One proof justifies transport of both signs of a native inequality
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat Sequent Shallow
open Delta (Program Plain code)

section
variable {U : Type} [Frame U]
local notation "B" => Sequent.basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "comp" => (Basis.dot B)
variable {r : Cell U → Cell U → Prop} {p : Cell U} {x y z : U}

theorem carry (c : Logic r) {j : U → U → U} (d : Logic.Pointwise j)
    (h : r p (Cell.eq x y)) (k : r p (Cell.eq (j z x) x)) :
    r p (Cell.eq (j z y) y) := by
  let q := Cell.eq (j (comp z tl) hd) hd
  have e (u : U) : q.pull ((B).plug u) = Cell.eq (j z u) u := by
    change (Cell.eq _ _).pull ((B).push u I) = _
    rw [Cell.eq_pull,d,(B).assoc,(B).tl_push,(B).right,(B).hd_push]
  rw [← e]
  apply c.replaceIn (c.reverse h)
  rw [e]
  exact k

theorem transport (c : Logic r) {j : U → U → U} (d : Logic.Pointwise j)
    (x y z : U) (q : Cell U) :
    r ((Cell.eq x y).meet ((Cell.eq (j z x) x).meet q)) (Cell.eq (j z y) y) :=
  carry c d (c.left _ _) (c.trans (c.right _ _) (c.left _ _))

theorem pointwise_binary (f : U) : Logic.Pointwise (fun a b =>
    (B).sub ((B).sub ((B).ap (B).k f) a) b) := by
  intro a b t
  rw [(B).distribute,(B).distribute,(B).constant]

end

local notation "B" => Sequent.basis Plain
def binary (x y : Plain) : Plain := (B).sub ((B).sub ((B).ap (B).k (code .j)) x) y

theorem natural_binary : Logic.Pointwise binary := pointwise_binary (U := Plain) (code .j)

def absorb : Law :=
  ⟨[.le false (.var 0) (.var 1), .le false (.var 2) (Atom.joined (.var 0) (.var 1))],
    .le false (.var 2) (.var 1)⟩

variable {b : Bool} {s : Bundle}

theorem absorb_proof (i : core b ⊆ s) : Proves s absorb.certificate := by
  let x := point (Atom.joined (.var 0) (.var 1))
  let y := slot 1
  let z := slot 2
  let j := fun t => Formal.pointwise (Formal.pointwise (.app .k .j) z) t
  have c : Logic (Reading.relation s) := (reads i).toSteps.logic
  exact (Reading.translate i ((Formula.eq x y).meet ((Formula.eq (j x) x).meet .unit))
    (.eq (j y) y)).mpr (transport c natural_binary (code x) (code y) (code z) Formula.unit.query)

theorem absorb_safe (i : core b ⊆ s) (j : bridges ⊆ s) : Conservative s [absorb.family] :=
  absorb.conservative i j (absorb_proof i)

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
