module

public import Hstar.Oracle.GuardedFormation
public import Hstar.Oracle.SequentOrder
import Hstar.Oracle.SequentTransfer

/-! # Induction from a rank-zero closure law

The only initial comparison here is independent of the datatype.
A contextual rule converts implications between zero tests on data to
order between normalized predicates. All parameters remain in scope.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Guarded
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "BOT" => Basis.ap B K (Basis.bot B)
local notation "comp" => (Basis.dot B)
local notation "sub" => (Basis.sub B)
local notation "Q" => Cell U

namespace Induction

/-- A fresh datum is first, the old environment is second. -/
def localTest (d h : Q) (f : U) :=
  (h.pull tl).meet ((d.pull hd).meet (test f))

/-- Order is represented by a join equation. -/
def below (j : U → U → U) (x y : U) := Cell.eq (j x y) y

/-- Abstract a fresh datum under an arbitrary common assumption. -/
def Compare (r : Q → Q → Prop) (d : Q) (n : U) (j : U → U → U) :=
  ∀ (h : Q) (f g : U), r (localTest d h f) (test g) →
    r h (below j (comp n g) (comp n f))

/-- One rank-zero sequent for Scott closure at any operator and argument. -/
def Closure (r : Q → Q → Prop) (v : U) (j : U → U → U) :=
  r (below j (sub hd tl) tl) (Cell.eq (sub (comp v hd) tl) tl)

def root (U : Type) [Frame U] := (basis U).sub (basis U).i (basis U).zeroT

/-- Evaluate the closure of the normalized step at the seed. -/
def scan (n k v : U) :=
  comp (root U) (sub (comp v ((B).ap K (comp n k))) n)

/-- The programs are a normalizer, precomposition by successor, Scott
closure, a strict test, a selector and binary join, respectively. -/
structure CoreLaws (n k v t o : U) (j : U → U → U) : Prop where
  pointwise : Logic.Pointwise j
  constant : ∀ f x, sub ((B).ap K f) x = comp f x
  shift : sub (comp k tl) hd = sub tl (comp (B).inr hd)
  strict : comp t BOT = BOT
  least : ∀ x, j x BOT = x
  applyBox : ∀ x y, sub (comp (B).ci x) y = sub y x
  cover : let u := comp o hd
          let w := sub u (comp K (comp (comp t (scan n k v)) tl))
          j (sub u tl) w = w

structure Laws (n k v t o : U) (j : U → U → U) : Prop extends CoreLaws n k v t o j where
  absorb : comp (comp n k) n = comp n k
  seed : comp (root U) n = comp t (root U)

variable {n k v t o : U} {j : U → U → U} {r : Cell U → Cell U → Prop} {p d : Cell U}

/-- The two principles may be composed first. The program `u` supplying
the operator may itself vary with the environment. -/
def Fused (r : Q → Q → Prop) (d : Q) (n v : U) :=
  ∀ (p : Q) (f g u : U), sub u (comp n f) = comp n g →
    r (localTest d p f) (test g) →
    r p (Cell.eq (sub (comp v u) (comp n f)) (comp n f))

theorem fuse (c : Logic r) (w : Logic.Pointwise j) (b : Compare r d n j)
    (e : Closure r v j) : Fused r d n v := by
  intro p f g u he h
  have q := c.pull e ((B).push u (comp n f))
  simp only [below, Cell.eq_pull, w _ _ _, (B).distribute, (B).assoc,
    (B).hd_push, (B).tl_push, he] at q
  exact c.trans (b p f g h) q

theorem step (c : Logic r) (a : Laws n k v t o j) (b : Fused r d n v)
    (h : r p (bound d (arrow (test I) ((test I).pull (advance U))))) :
    r p (Cell.eq (sub (comp v ((B).ap K (comp n k))) n) n) := by
  have u := (c.limit _ _ _).mp h
  rw [arrow_pull, test_pack, Cell.pull_pull, advance_pack, test_advance] at u
  have w := (c.residuate _ _ _).mp u
  have e : test k = zeros (comp (B).inr hd) (comp I tl) := by
    rw [test, zeros, zeros, a.shift, (B).left]
  rw [← e] at w
  have y := b p I k ((B).ap K (comp n k)) (by rw [(B).right, a.constant, a.absorb]) (c.trans
    (c.pair (c.pair (c.left _ _) (c.trans (c.right _ _) (c.left _ _)))
      (c.trans (c.right _ _) (c.right _ _))) w)
  rwa [(B).right] at y

theorem seed (c : Logic r) (a : Laws n k v t o j)
    (h : r p ((test I).pull (start U)))
    (u : r p (Cell.eq (sub (comp v ((B).ap K (comp n k))) n) n)) :
    r p (Cell.eq (scan n k v) BOT) := by
  rw [test_start] at h
  have l := c.congruence u (root U)
  rw [a.seed] at l
  have e := c.congruence h t
  rw [a.strict] at e
  exact Machine.chain c l e

/-- Replace the common consumer on both sides of a pointwise comparison. -/
theorem transfer (c : Logic r) (w : Logic.Pointwise j) {x y f g : U}
    (e : r p (Cell.eq x y)) (u : j (sub x f) (sub x g) = sub x g) :
    r p (below j (sub y f) (sub y g)) := by
  let q := below j (sub hd (comp f tl)) (sub hd (comp g tl))
  have k (z : U) : q.pull ((B).plug z) = below j (sub z f) (sub z g) := by
    simp only [q, below, Basis.plug, Cell.eq_pull, w _ _ _, (B).distribute,
      (B).hd_push, (B).assoc, (B).tl_push, (B).right]
  rw [← k]
  apply c.replaceIn (c.reverse e)
  rw [k, below, u]
  exact c.identity _ _

theorem zero (c : Logic r) (w : Logic.Pointwise j) {x y : U}
    (least : j x BOT = x) (l : r p (below j x y)) (h : r p (Cell.eq y BOT)) :
    r p (Cell.eq x BOT) := by
  have flip : Logic.Pointwise (fun u v => j v u) := fun u v z => w v u z
  have k : r p (Cell.eq (j x y) (j x BOT)) := c.attach flip h x
  rw [least] at k
  exact Machine.chain c (c.reverse k) (Machine.chain c l h)

/-- The data test identifies the common consumer with evaluation. -/
theorem finish (c : Logic r) (a : CoreLaws n k v t o j)
    (h : r p (Cell.eq (scan n k v) BOT)) :
    r p (bound (Cell.eq o (B).ci) (test I)) := by
  apply (c.limit _ _ _).mpr
  rw [test_pack, test, zeros, (B).left, Cell.eq_pull]
  have eq := c.congruence h t
  rw [a.strict] at eq
  have e := c.pull eq tl
  rw [Cell.eq_pull, (B).constant] at e
  have q := transfer c a.pointwise (c.refl (Cell.eq (comp o hd) (comp (B).ci hd))) a.cover
  rw [a.applyBox, a.applyBox, Frame.drop] at q
  exact zero c a.pointwise (a.least _) (c.trans (c.right _ _) q) (c.trans (c.left _ _) e)

/-- The guarded antecedent is only ever used as a common context. -/
theorem seeded_of_fused (c : Logic r) (a : Laws n k v t o j)
    (b : Fused r (Cell.eq o (B).ci) n v) :
    Seeded r (Cell.eq o (B).ci) := by
  let q := test I
  let h := bound (Cell.eq o (B).ci) (arrow q (q.pull (advance U)))
  have u := step c a b (c.right (q.pull (start U)) h)
  exact finish c a.toCoreLaws (seed c a (c.left _ _) u)

theorem seeded (c : Logic r) (a : Laws n k v t o j)
    (b : Compare r (Cell.eq o (B).ci) n j) (e : Closure r v j) :
    Seeded r (Cell.eq o (B).ci) :=
  seeded_of_fused c a (fuse c a.pointwise b e)

theorem shift :
    sub (comp ((B).ap (B).unc (sub tl (comp (B).inr hd))) tl) hd =
      sub tl (comp (B).inr hd) := by
  rw [Frame.beta, (B).distribute, (B).assoc, (B).hd_push, (B).tl_push]

theorem least (w : Logic.Pointwise j) (h : j I BOT = I) (x : U) : j x BOT = x := by
  have e := congrArg (fun f => comp f x) h
  simpa only [w _ _ _, (B).left, (B).constant] using e

theorem applyBox (h : sub (comp (B).ci hd) tl = sub tl hd) (x y : U) :
    sub (comp (B).ci x) y = sub y x := by
  have e := congrArg (fun f => comp f ((B).push x y)) h
  simpa only [(B).distribute, (B).assoc, (B).hd_push, (B).tl_push] using e

end Induction
end Hstar.Observation.Completion.Reflection.Sequent.Guarded
