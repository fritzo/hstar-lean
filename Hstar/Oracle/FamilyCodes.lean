module

public import Hstar.Oracle.FamilyGenerators
public import Hstar.Oracle.FamilyProduct
public import Hstar.Oracle.FamilyProof
public import Hstar.Oracle.FamilySum
public import Hstar.Oracle.ObserverBackground

/-! # Equation tests for dependent products, sums and equality -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}

/-- A program testing one side of a function comparison. The input of
the abstraction is a shared challenge over the original environment. -/
def function (p : Inputs) (t : Term) :=
  let e := second ◆ second
  let i := push first e
  let l := p.left ◆ i
  let r := p.right ◆ i
  let x := pointwise (first ◆ first ◆ second) l
  let y := pointwise (second ◆ first ◆ second) r
  U ▹ pointwise (p.gate ◆ i) (t ◆ push (push x y) (push l e))

def sum (t v : Term) :=
  let x := first ◆ first
  let y := second ◆ first
  let a := push (push (first ◆ x) (first ◆ y)) second
  let c := push (push (second ◆ x) (second ◆ y)) (push (first ◆ x) second)
  push (t ◆ a) (v ◆ c)

variable (d : core b ⊆ s) {p : Inputs} {v w : Term}
include d

theorem function_at (m : Interprets o s) (e f g i : A) :
    o.ap (o.post (function p t) (row o e f g)) i =
      let z := couple o i e
      o.ap (o.post p.gate z) (o.post t (row o (couple o (o.post p.left z) e)
        (o.ap f (o.post p.left z)) (o.ap g (o.post p.right z)))) := by
  simp only [function,row,m.beta d,m.sub,m.push_at,m.dot,m.couple_first d,m.couple_second d]

theorem check_pi (m : Interprets o s) (l : Extensional o)
    (n : Generates s a p) (k : Check o c t u) :
    Check o (pi a c) (function p t) (function p u) := by
  let _ : Nonempty A := ⟨o.const I⟩
  intro e f g
  rw [pi_at m d]
  constructor
  · intro h
    apply l
    intro i
    rw [function_at d m,function_at d m,erase m (n.gated m _)]
    intro j
    exact (k ..).mp (h _ _ ((n.covers m ..).mpr ⟨i,j,rfl,rfl⟩))
  intro h x y v
  obtain ⟨i,j,rfl,rfl⟩ := (n.covers m ..).mp v
  have w := congrArg (fun z => o.ap z i) h
  rw [function_at d m,function_at d m,erase m (n.gated m _)] at w
  exact (k ..).mpr (w j)

theorem Tests.pi (e : fact extensional ∈ s) (n : Generates s a p) (k : Tests s c t u) :
    Tests s (Family.pi a c) (function p t) (function p u) := by
  intro A _ o m
  have l := extensional_iff.mp (m.proof (.fire e (fun _ => .k) (fun _ i => nomatch i)))
  exact check_pi d m l n (k m)

theorem Tests.sigma (l : Tests s a t u) (r : Tests s c v w) :
    Tests s (Family.sigma a c) (sum t v) (sum u w) := by
  intro A _ o m e x y
  rw [sigma_at m d,l m _ _ _,r m _ _ _]
  simp only [row,sum,m.push_at,m.dot,m.couple_first d,m.couple_second d,Ty.same_pair m d]

theorem Tests.identity (k : Tests s a t u) (f h : Term) :
    Tests s (prop (Family.eq a f h))
      (t ◆ push (push f h) I ◆ second) (u ◆ push (push f h) I ◆ second) := by
  intro A _ o m e x y
  rw [prop_iff m d,eq_iff m,k m _ _ _]
  simp only [row,m.dot,m.couple_second d,m.push_at,m.identity]

theorem Tests.reindex (k : Tests s a t u) (v : Term) :
    Tests s (Family.reindex a v)
      (t ◆ push first (v ◆ second)) (u ◆ push first (v ◆ second)) := by
  intro A _ o m e x y
  rw [Family.reindex_at m d,k m _ _ _]
  simp only [row,m.dot,m.push_at,m.couple_first d,m.couple_second d]

end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
