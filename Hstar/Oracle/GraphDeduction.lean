module

public import Hstar.Oracle.GraphBinding
public import Hstar.Oracle.SequentEquality
public import Hstar.Oracle.MembershipProof

/-! # Direct deduction on a guarded domain

The domain need only admit a point in the current context. Both its
test and the edge relation can depend on the environment.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Graph
open Hstar.Membership
variable {U : Type} [Frame U] {n : Nat}
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
local notation "Q" => Cell U
variable {r : Cell U → Cell U → Prop} (c : Logic r)
  {L : Language U} {a : Cell U} {z : U} {v : Fin n → U} {l : List (Formula n)}

structure Context (r : Cell U → Cell U → Prop) (L : Language U) (a : Q)
    (z : U) (v : Fin n → U) (l : List (Formula n)) : Prop where
  inhabited : ∃ x, r a (L.test z x)
  valid : ∀ i, r a (L.test z (v i))
  known : ∀ p ∈ l, r a (L.read z v p)

namespace Context
include c

theorem under {b : Q} (h : Context r L a z v l) (d : r b a) : Context r L b z v l :=
  ⟨h.inhabited.imp fun _ => c.trans d,fun i => c.trans d (h.valid i),
    fun p i => c.trans d (h.known p i)⟩

theorem assume (h : Context r L a z v l) (p : Formula n) :
    Context r L (a.meet (L.read z v p)) z v (p :: l) := by
  have j := h.under c (c.left _ (L.read z v p))
  refine ⟨j.inhabited,j.valid,?_⟩
  intro q i
  rcases List.mem_cons.mp i with rfl | i
  · exact c.right _ _
  exact j.known q i

theorem bind (h : Context r L a z v l) :
    Context r L ((a.pull tl).meet (L.fresh z)) (z ◆ tl) (extend v)
      (l.map Formula.shift) := by
  refine ⟨⟨hd,c.right _ _⟩,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact c.right _ _
    | succ j =>
      have e := c.pull (h.valid j) tl
      rw [L.test_pull] at e
      exact c.trans (c.left _ _) e
  intro p i
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp i
  rw [L.shift]
  exact c.trans (c.left _ _) (c.pull (h.known q m) tl)

end Context
include c

theorem reverseEq {x y : U} (h : r a (Cell.eq x y)) : r a (Cell.eq y x) := by
  let p := Cell.eq (y ◆ tl) hd
  have e (t : U) : p.pull ((B).plug t) = Cell.eq y t := by
    rw [show p = Cell.eq (y ◆ tl) hd from rfl,Cell.eq_pull,Shallow.Basis.plug,
      (B).assoc,(B).hd_push,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn h
  rw [e]
  exact c.identity _ _

theorem casesEither {p q t : Q} (h : r a (either p q))
    (i : r (a.meet p) t) (j : r (a.meet q) t) : r a t := by
  have refute {p : Q} (k : r (a.meet p) t) : r (a.meet t.neg) p.neg :=
    (c.negation _ _).mpr (c.trans (c.pair (c.trans (c.left _ _) (c.right _ _))
      (c.trans (c.pair (c.trans (c.left _ _) (c.left _ _)) (c.right _ _)) k)) (c.clash _))
  exact c.reductio (c.trans (c.pair (c.trans (c.left _ _) h)
    (c.pair (refute i) (refute j))) (c.clash _))

theorem introduceEx {g p : Q} {x : U} (h : r a (g.pull ((B).plug x)))
    (i : r a (p.pull ((B).plug x))) : r a (arrow g p.neg).all.neg := by
  apply (c.negation _ _).mpr
  have j := c.atTerm (c.right a (arrow g p.neg).all) x
  rw [arrow_pull,neg_pull] at j
  exact c.trans (c.pair (c.useArrow j (c.trans (c.left _ _) h))
    (c.trans (c.left _ _) i)) (c.clash _)

theorem useEx {g p q : Q} (h : r a (arrow g p.neg).all.neg)
    (i : r (((a.pull tl).meet g).meet p) (q.pull tl)) : r a q := by
  apply c.reductio
  refine c.trans (c.pair (c.trans (c.left _ _) h) ?_) (c.clash _)
  apply c.generalizeAll
  rw [Cell.meet_pull,neg_pull]
  apply c.introArrow
  apply (c.negation _ _).mpr
  have k := c.left (((a.pull tl).meet (q.pull tl).neg).meet g) p
  have j := c.trans k (c.left _ _)
  exact c.trans (c.pair (c.trans j (c.right _ _)) (c.trans
    (c.pair (c.pair (c.trans j (c.left _ _)) (c.trans k (c.right _ _))) (c.right _ _))
    i)) (c.clash _)

theorem deduction {p : Formula n} (d : Proof l p) (h : Context r L a z v l) :
    r a (L.read z v p) := by
  induction d generalizing a z with
  | hyp => exact h.known _ (.head _)
  | weak _ ih => exact ih ⟨h.inhabited,h.valid,fun p i => h.known p (.tail _ i)⟩
  | impI _ ih => exact c.introArrow (ih (h.assume c _))
  | impE _ _ ih jh => exact c.useArrow (ih h) (jh h)
  | negI _ _ ih jh =>
    exact (c.negation _ _).mpr (c.trans
      (c.pair (jh (h.assume c _)) (ih (h.assume c _))) (c.clash _))
  | negE _ _ ih jh =>
    exact c.trans (c.trans (c.pair (jh h) (ih h)) (c.clash _)) (c.explode _)
  | dne _ ih => exact c.trans (ih h) (c.stable _)
  | andI _ _ ih jh => exact c.pair (ih h) (jh h)
  | andL _ ih => exact c.trans (ih h) (c.left _ _)
  | andR _ ih => exact c.trans (ih h) (c.right _ _)
  | orL _ ih =>
    exact c.trans (c.trans (ih h) (c.twice _)) (c.contra (c.left _ _))
  | orR _ ih =>
    exact c.trans (c.trans (ih h) (c.twice _)) (c.contra (c.right _ _))
  | orE _ _ _ ih jh kh => exact casesEither c (ih h) (jh (h.assume c _)) (kh (h.assume c _))
  | iffI _ _ ih jh =>
    exact c.pair (c.introArrow (ih (h.assume c _))) (c.introArrow (jh (h.assume c _)))
  | iffL _ ih => exact c.trans (ih h) (c.left _ _)
  | iffR _ ih => exact c.trans (ih h) (c.right _ _)
  | allI _ ih => exact c.generalizeAll (c.introArrow (ih (h.bind c)))
  | allE i _ ih =>
    have j := c.atTerm (ih h) (v i)
    rw [arrow_pull,L.fresh_plug,L.fill] at j
    exact c.useArrow j (h.valid i)
  | exI i _ ih =>
    rw [Language.read]
    apply introduceEx c (x := v i)
    · rw [L.fresh_plug]
      exact h.valid i
    rw [L.fill]
    exact ih h
  | exE _ _ ih jh =>
    apply useEx c (ih h)
    have j := jh ((h.bind c).assume c _)
    rwa [L.shift] at j
  | inhabited =>
    obtain ⟨x,k⟩ := h.inhabited
    rw [Language.read,Language.read]
    apply introduceEx c (x := x)
    · rwa [L.fresh_plug]
    rw [Cell.eq_pull]
    exact c.identity _ _
  | refl => exact c.identity _ _
  | subst b _ _ ih jh =>
    rw [← L.fill]
    apply c.replaceIn (reverseEq c (ih h))
    rw [L.fill]
    exact jh h

end Hstar.Observation.Completion.Reflection.Sequent.Graph
