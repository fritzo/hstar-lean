module

public import Hstar.Oracle.SeededLogic
import Hstar.Oracle.SequentTransfer

/-! # Normalization only at known data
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
variable {n k v t o : U} {j : U → U → U} {r : Cell U → Cell U → Prop} {p : Cell U}

/-- The normalized predicate agrees locally with the strict test at every datum. -/
structure LocalLaws (n k v t o m : U) (j : U → U → U) : Prop extends CoreLaws n k v t o j where
  read : ∀ f x, sub (comp n f) x = sub (comp o x) (comp m f)
  testAt : ∀ f x, sub (comp m f) x = comp t (sub f x)

variable {m : U}

theorem LocalLaws.eval (a : LocalLaws n k v t o m j) (c : Logic r)
    {x f : U} (e : r p ((Cell.eq o (B).ci).pull x))
    (z : r p (zeros x f)) : r p (zeros x (comp n f)) := by
  rw [Cell.eq_pull] at e
  have w := Machine.applyTo c e (comp m f)
  rw [← a.read,a.applyBox,a.testAt] at w
  have q := c.congruence z t
  rw [a.strict] at q
  exact Machine.chain c w q

theorem LocalLaws.shiftNext (a : LocalLaws n k v t o m j) :
    test (comp k n) = zeros (comp (B).inr hd) (comp n tl) := by
  have h := congrArg (fun f => comp f ((B).push hd (comp n tl))) a.shift
  simp only [(B).distribute,(B).assoc,(B).tl_push,(B).hd_push] at h
  rw [test,zeros,zeros,(B).assoc,h]

theorem localStep (c : Logic r) (a : LocalLaws n k v t o m j)
    (b : Fused r (Cell.eq o (B).ci) n v) (g : Growth r (Cell.eq o (B).ci))
    (h : r p (bound (Cell.eq o (B).ci) (arrow (test I) ((test I).pull (advance U))))) :
    r p (Cell.eq (sub (comp v ((B).ap K (comp n k))) n) n) := by
  have u := (c.limit _ _ _).mp h
  rw [arrow_pull,test_pack,Cell.pull_pull,advance_pack,test_advance] at u
  have w := (c.residuate _ _ _).mp u
  let d := Cell.eq o (B).ci
  have t : r (localTest d p I) (test (comp k n)) := by
    rw [a.shiftNext]
    have e := c.pull g.next hd
    rw [Cell.pull_pull] at e
    apply a.eval c (c.trans (c.trans (c.right _ _) (c.left _ _)) e)
    rw [(B).left] at w
    exact c.trans (c.pair (c.pair (c.left _ _) (c.trans (c.right _ _) (c.left _ _)))
      (c.trans (c.right _ _) (c.right _ _))) w
  have y := b p I (comp k n) ((B).ap K (comp n k))
    (by rw [(B).right,a.constant,(B).assoc]) t
  rwa [(B).right] at y

theorem localSeed (c : Logic r) (a : LocalLaws n k v t o m j)
    (g : Growth r (Cell.eq o (B).ci))
    (h : r p ((test I).pull (start U)))
    (u : r p (Cell.eq (sub (comp v ((B).ap K (comp n k))) n) n)) :
    r p (Cell.eq (scan n k v) BOT) := by
  rw [test_start] at h
  have e := a.eval c (x := (B).zeroT) (f := I) (p := p)
    (c.trans (c.identity _ _) g.seed) h
  rw [zeros,(B).right] at e
  have l := c.congruence u (root U)
  have q : comp (root U) n = sub n (B).zeroT := by
    rw [root,(B).distribute,(B).left,(B).zeroT_dot]
  rw [q] at l
  exact Machine.chain c l e

theorem localInduction (c : Logic r) (a : LocalLaws n k v t o m j)
    (b : Fused r (Cell.eq o (B).ci) n v) (g : Growth r (Cell.eq o (B).ci)) :
    Seeded r (Cell.eq o (B).ci) := by
  let q := test I
  let h := bound (Cell.eq o (B).ci) (arrow q (q.pull (advance U)))
  have u := localStep c a b g (c.right (q.pull (start U)) h)
  exact finish c a.toCoreLaws (localSeed c a g (c.left _ _) u)

end Induction
end Hstar.Observation.Completion.Reflection.Sequent.Guarded
