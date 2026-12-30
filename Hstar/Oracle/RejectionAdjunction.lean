module

public import Hstar.Oracle.FlatRules

/-! # Formation and elimination of rejection from a single contradiction
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Rejection
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atom" => Shallow.Basis.atom B
local notation "deny" => Shallow.Basis.all B
local notation "pack" => repack U
local notation "F" => failure U

structure Core (r : U → U → Prop) : Prop where
  test : ∀ x y, r (atom x y) (atom x y)
  trans : ∀ {p q t}, r p q → r q t → r p t
  pull : ∀ {p q}, r p q → ∀ x, r (comp p x) (comp q x)
  left : ∀ {p q}, r p p → r q q → r (conj p q) p
  right : ∀ {p q}, r p p → r q q → r (conj p q) q
  meet : ∀ {p q t}, r p q → r p t → r p (conj q t)
  intro : ∀ {p q}, r (conj (comp p tl) (comp q pack)) F → r p (deny q)
  counit : ∀ {q}, r q q → r (conj (comp (deny q) tl) (comp q pack)) F
  stable : ∀ {q}, r q q → r (negative (negative q)) q
  identity : r (deny F) (atom (B).i (B).i)
  replace : ∀ {p}, r p p → r (conj (atom (fst U) (Sequent.snd U))
    (comp p (keep (Sequent.snd U)))) (comp p (keep (fst U)))

variable {r : U → U → Prop} (c : Core r)
include c
variable {p q : U}

theorem form (j : r q q) : r (deny q) (deny q) := c.intro (c.counit j)

theorem adjunction (i : r p p) (j : r q q) :
    r p (deny q) ↔ r (conj (comp p tl) (comp q pack)) F := by
  refine ⟨fun d => ?_,c.intro⟩
  have l := c.pull i tl
  have k := c.pull j pack
  exact c.trans (c.meet (c.trans (c.left l k) (c.pull d tl)) (c.right l k)) (c.counit j)

theorem reflexive (i : r p p) (x : U) : r p (atom x x) := by
  have u (z : U) : comp F z = F := by
    rw [failure,(B).atom_dot,(B).constant,(B).constant]
  have t : r p (deny F) := by
    apply c.intro
    rw [u]
    exact c.right (c.pull i tl) (c.test _ _)
  have d := c.pull c.identity x
  rw [(B).all_dot,u,(B).atom_dot,(B).left] at d
  exact c.trans t d

theorem steps : Steps r where
  test := c.test
  trans := c.trans
  pull := c.pull
  left := c.left
  right := c.right
  meet := c.meet
  freshOn := adjunction c
  form := form c
  stable := c.stable
  identity := reflexive c
  replace := c.replace

end Rejection

end Flat

end Hstar.Observation.Completion.Reflection
