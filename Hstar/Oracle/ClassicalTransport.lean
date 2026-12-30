module

public import Hstar.Oracle.CounitClauses
public import Hstar.Oracle.DiagonalCode
public import Hstar.Oracle.FlatRules
import Hstar.Oracle.FlatReplay
import Hstar.Oracle.ParametricRequest

/-! # One classical substitution rule for equality and double negation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Leibniz
open Raw (Label seq ok conclude atom neg assign relation)
open UnaryHorn (Closed Clause)
open Delta (alphabet code Program red)
open Seeded.Clauses (dot put)
open Formal (first second)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atomQ" => Shallow.Basis.atom B
local notation "deny" => Shallow.Basis.all B
local notation "pack" => repack Program
local notation "F" => failure Program
local notation "x" => fst Program
local notation "y" => Sequent.snd Program

def substitute : Clause Unit :=
  let l := dot (c first) (c first)
  let d := dot (c second) (c first)
  let t := dot (v 0) (put d (c second))
  conclude [ok (v 0)] (put (atom l d) (neg (neg t))) (dot (v 0) (put l (c second)))

def shared : List Label :=
  [.test,.trans,.pull,.left,.right,.meet,.intro,.elim,.identity]

def base := shared.map Rejection.rule
def compact := substitute :: base
def ordinary := Rejection.rule .stable :: Rejection.rule .replace :: base

variable {h : Unit → Program → Prop}
local notation "r" => relation h

structure Fragment (s : Program → Program → Prop) : Prop where
  test : ∀ a b, s (atomQ a b) (atomQ a b)
  trans : ∀ {p q t}, s p q → s q t → s p t
  pull : ∀ {p q}, s p q → ∀ u, s (comp p u) (comp q u)
  left : ∀ {p q}, s p p → s q q → s (conj p q) p
  right : ∀ {p q}, s p p → s q q → s (conj p q) q
  meet : ∀ {p q t}, s p q → s p t → s p (conj q t)
  intro : ∀ {p q}, s (conj (comp p tl) (comp q pack)) F → s p (deny q)
  counit : ∀ {q}, s q q → s (conj (comp (deny q) tl) (comp q pack)) F
  identity : s (deny F) (atomQ I I)

def Transport (s : Program → Program → Prop) :=
  ∀ p, s p p → s (conj (atomQ x y) (negative (negative (comp p (keep y))))) (comp p (keep x))

def Stable (s : Program → Program → Prop) :=
  ∀ p, s p p → s (negative (negative p)) p
def Replace (s : Program → Program → Prop) :=
  ∀ p, s p p → s (conj (atomQ x y) (comp p (keep y))) (comp p (keep x))

namespace Fragment
variable {s : Program → Program → Prop} (m : Fragment s)
include m

theorem form {p} (i : s p p) : s (negative p) (negative p) :=
  m.intro (m.counit (m.pull i tl))

theorem reflexive {p} (i : s p p) (u : Program) : s p (atomQ u u) := by
  have a (z : Program) : comp F z = F := by
    rw [failure,(B).atom_dot,(B).constant,(B).constant]
  have b : s p (deny F) := by
    apply m.intro
    rw [a]
    exact m.right (m.pull i tl) (m.test _ _)
  have d := m.pull m.identity u
  rw [(B).all_dot,a,(B).atom_dot,(B).left] at d
  exact m.trans b d

theorem twice {p} (i : s p p) : s p (negative (negative p)) := by
  have j := m.counit (m.pull i tl)
  rw [(B).assoc p,repack,(B).tl_push] at j
  apply m.intro
  rw [(B).assoc,repack,(B).tl_push]
  exact m.trans (m.meet (m.right (m.pull i tl) (m.pull (m.form i) tl))
    (m.left (m.pull i tl) (m.pull (m.form i) tl))) j

theorem stable (t : Transport s) : Stable s := by
  intro p i
  let f := conj (conj I I) I
  have u := m.pull (t _ (m.pull i tl)) f
  simp only [Uniform.neg_dot,(B).push_dot,(B).atom_dot,f,fst,Sequent.snd,keep,
    (B).assoc,(B).hd_push,(B).tl_push,(B).right] at u
  have a := m.form (m.form i)
  exact m.trans (m.meet (m.reflexive a I) a) u

theorem replace (t : Transport s) : Replace s := by
  intro p i
  have a := m.pull i (keep y)
  have b := m.test x y
  exact m.trans (m.meet (m.left b a) (m.trans (m.right b a) (m.twice a))) (t p i)

theorem transport (u : Stable s) (t : Replace s) : Transport s := by
  intro p i
  have a := m.pull i (keep y)
  have b := m.test x y
  have d := m.form (m.form a)
  exact m.trans (m.meet (m.left b d) (m.trans (m.right b d) (u _ a))) (t p i)
end Fragment
end Leibniz

end Flat

end Hstar.Observation.Completion.Reflection
