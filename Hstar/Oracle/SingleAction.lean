module

public import Hstar.Oracle.SinglePoint
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.DiagonalCode

/-! # Generating substitutions and recovering reflexivity from fixed point induction
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Sequent Shallow
open Delta (alphabet code Program red)
open Hstar.Algebra
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atom" => Shallow.Basis.atom B
local notation "sub" => Shallow.Basis.sub B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "L" => fst Program
local notation "D" => Sequent.snd Program
local notation "Y" => code Term.leastFixedPoint
local notation "G" => code seed

theorem every {P : Program → Prop} (i : P I)
    (c : ∀ {x y}, P x → P y → P (comp x y))
    (j : ∀ {x}, P x → P (ap x G)) (w : Program) : P w := by
  let u := red.computes
  let _ := u.model
  refine Quotient.inductionOn w ?_
  intro t
  change P (Finite.code (LocalData.tags alphabet) t)
  rw [← u.run]
  exact @generate (Finite.Program (LocalData.tags alphabet)) u.model P (by rw [u.run]; exact i)
    (fun {x y} a b => by rw [u.run]; exact c a b)
    (fun {x} a => by rw [u.run]; exact j a) t

theorem all {h : Program → Prop} {e : Program} (a : h e)
    (j : ∀ z x, h z → h (comp e x) → h (comp z (ap x G))) (y : Program) :
    ∀ z, h z → h (comp z y) := by
  apply every (P := fun x => ∀ z, h z → h (comp z x))
  · intro z k
    rwa [(B).right]
  · intro x w hx hw z k
    rw [← (B).assoc]
    exact hw _ (hx _ k)
  intro x hx z k
  exact j z x k (hx _ a)

open Audit (Open open_base act compose)
local notation "v(" t ")" => (Algebra.denote t : Open)
theorem least : v(Term.leastFixedPoint) ⬝ v(Term.identity) = v(Term.bottom) := by
  have e : v(.leastFixedPoint) ⬝ v(.identity) =
      v(.selfApply) ⬝ (v(.b) ⬝ v(.identity) ⬝ v(.selfApply)) := by
    rw [Term.leastFixedPoint,Algebra.denote_close]
    exact Algebra.abstract_apply _ Empty.elim _
  have f : v(.selfApply) = v(.diagonal) := by
    apply open_base.ext
    intro x
    change v(.w) ⬝ v(.identity) ⬝ x = _
    rw [Algebra.w_apply,Algebra.identity_apply,Term.diagonal,act,act,Algebra.s_apply,
      Algebra.identity_apply]
  have t : v(.b) ⬝ v(.identity) ⬝ v(.selfApply) = v(.selfApply) := by
    apply open_base.ext
    intro x
    rw [Algebra.b_apply,Algebra.identity_apply]
  rw [e,t,f]
  rfl

theorem constant (p : Term) :
    comp (ap Y I) (code p) = code Term.bottom := by
  apply red.beta (x := Term.comp (.app .leastFixedPoint .identity) p) (y := .bottom)
  apply open_base.ext
  intro x
  rw [compose,act,least,open_base.bot,open_base.bot]

variable {s : Program → Program → Prop}

def Congruent (s : Program → Program → Prop) :=
  s (atom L D) (atom (sub tl L) (sub tl D))

theorem specialize (g : Congruent s)
    (pull : ∀ {p q}, s p q → ∀ x, s (comp p x) (comp q x))
    (x y t : Program) : s (atom x y) (atom (sub t x) (sub t y)) := by
  have u := pull g (conj (conj x y) t)
  simp only [fst,Sequent.snd,(B).atom_dot,(B).assoc,(B).distribute,(B).hd_push,(B).tl_push] at u
  exact u

end Single

end Hstar.Observation.Completion.Reflection
