module

public import Hstar.Oracle.FlatReplay
import Hstar.Oracle.FlatRead

/-! # The literal clauses and unranked program principles agree on every predicate
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Raw
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
variable {a : Alphabet} {op : Term}
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "eqn" => Shallow.Basis.atom B
local notation "allQ" => Shallow.Basis.all B
local notation "F" => Flat.failure (Syntax a)
local notation "I" => Shallow.Basis.i B
variable {h : Unit → Program (tags a) → Prop}

theorem shared_iff (o op : Term) : Shared o op h ↔
    Rules (relation h) ∧ FixRespect.Plain B (relation h) (term a .leastFixedPoint) := by
  refine ⟨fun c => ⟨c.logic,c.fixedPoint⟩,?_⟩
  rintro ⟨c,f⟩ l e ρ
  cases l with
  | test => exact fun _ => c.test hd tl
  | trans => exact fun i => @Steps.trans _ _ _ c.toSteps (ρ 0) (ρ 1) (ρ 2) i.1 i.2
  | pull => exact fun i => c.pull (p := ρ 0) (q := ρ 1) i (ρ 2)
  | left => exact fun i => c.left (p := ρ 0) (q := ρ 1) i.1 i.2
  | right => exact fun i => c.right (p := ρ 0) (q := ρ 1) i.1 i.2
  | meet => exact fun i => c.meet (p := ρ 0) (q := ρ 1) (t := ρ 2) i.1 i.2
  | intro => exact (c.fresh (ρ 0) (ρ 1)).mpr
  | elim => exact (c.fresh (ρ 0) (ρ 1)).mp
  | form => exact fun i => c.form (q := ρ 0) i
  | stable => exact fun i => c.stable (q := ρ 0) i
  | identity =>
    have t : relation h F F := c.test _ _
    exact fun _ => c.identity (c.form t) I
  | replace => exact fun i => c.replace (p := ρ 0) i
  | collect => exact (e rfl).elim
  | fixed => exact f (ρ 0) (ρ 1) (ρ 2) (ρ 3)

theorem closed_iff :
    Closed (rules a op) h ↔ Theory a op (relation h) := by
  refine ⟨replay,?_⟩
  intro c k u ρ
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp u
  by_cases e : l = .collect
  · subst l
    rw [step_collect (a := a) (h := h) (op := op) ρ]
    exact c.sets (ρ 0)
  exact (shared_iff _ _).mpr ⟨c.toRules,c.fixed⟩ l e ρ

def unary (r : U → U → Prop) (_ : Unit) (x : Program (tags a)) :=
  ∃ p q, x = conj p q ∧ r p q

theorem relation_unary (r : U → U → Prop) : relation (unary r) = r := by
  funext x y
  apply propext
  refine ⟨?_,fun i => ⟨x,y,rfl,i⟩⟩
  rintro ⟨p,q,j,i⟩
  have l := congrArg (comp hd) j
  have k := congrArg (comp tl) j
  rw [(B).hd_push,(B).hd_push] at l
  rw [(B).tl_push,(B).tl_push] at k
  exact l.symm ▸ k.symm ▸ i

theorem least_iff (x y : U) :
    UnaryHorn.Least (rules a op) () (a := tags a) (conj x y) ↔
      ∀ r, Theory a op r → r x y := by
  constructor
  · intro i r t
    have c : Closed (rules a op) (unary r) := closed_iff.mpr (by rw [relation_unary]; exact t)
    have u : relation (unary r) x y := i _ c
    rwa [relation_unary] at u
  exact fun i h c => i _ (replay c)

end Raw

end Flat

end Hstar.Observation.Completion.Reflection
