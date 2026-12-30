module

public import Hstar.Oracle.ParametricSpecialize

/-! # One program parameter suffices for the full comprehension rule
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
open Delta (alphabet Program code)
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}

def request (a : Alphabet) (q : Syntax a) :=
  let b := basis (Syntax a)
  let m := member a .j
  let t := b.dot q (skip a)
  let both := b.push (implies m t) (implies t m)
  b.all (b.all (negative (implies (term a Parametric.field) both)))

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : ∀ q, r q q → r (request a q) (failure (Syntax a))
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "lift" => Shallow.Basis.lift B
local notation "conj" => Shallow.Basis.push B
local notation "deny" => Shallow.Basis.all B

theorem neg_dot (x t : Program) : comp (negative x) t = negative (comp x t) := by
  rw [negative,negative,(B).all_dot,(B).assoc,Shallow.Basis.lift,(B).tl_push,(B).assoc]

theorem imp_dot (x y t : Program) :
    comp (implies x y) t = implies (comp x t) (comp y t) := by
  rw [implies,neg_dot,(B).push_dot,neg_dot]
  rfl

theorem request_dot (q p w : Program) :
    comp (request alphabet q) (insert p w) =
      deny (agrees (Domain.guard alphabet p w) (member alphabet .j) q) := by
  rw [request,(B).all_dot,(B).all_dot,neg_dot,imp_dot,field_eq,(B).push_dot,
    imp_dot,imp_dot,member_eq,(B).assoc q,skip_eq]
  rfl

theorem recover {r : Program → Program → Prop} (c : Core alphabet r) : Domain.Core alphabet r := by
  refine ⟨c.toRules,?_,c.fixed⟩
  intro p w q i
  have z := c.pull (c.sets q i) (insert p w)
  rw [request_dot,failure,(B).atom_dot,(B).constant,(B).constant] at z
  exact z

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
