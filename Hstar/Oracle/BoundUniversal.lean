module

public import Hstar.Oracle.RangeRules
public import Hstar.Oracle.UniversalClauses
import Hstar.Oracle.UniversalRead

/-! # Generating every substitution using one packed certificate
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal.Bound
open Raw (Label labels seq conclude atom deny restricted)
open Seeded.Clauses (dot put)
open Range (Known)
open UnaryHorn (Clause)
open RankFold (Computes)
open PointBasis (fork)
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
variable {a : Alphabet}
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
local notation "r" => Raw.relation h
local notation "truth" => allQ F
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app

def pull : Clause Unit :=
  let check := seq (deny Raw.failure) (put (atom (v 2) (v 2)) (atom (v 3) (v 3)))
  let t := v 2 ▹ v 3 ▹ c PointBasis.seed
  conclude [seq (v 0) (v 1),check] (dot (v 0) t) (dot (v 1) t)

def rule : Label → Clause Unit
  | .pull => pull
  | l => Universal.rule l

def rules := labels.map rule

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 4 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 4 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

theorem same {l : Label} (e : l ≠ .pull) :
    rule l = Universal.rule l := by cases l <;> first | rfl | exact (e rfl).elim

variable (b : Computes (tags a)) (d : Closed rules h)
include d

theorem start : Known h I :=
  d _ (List.mem_map_of_mem (Raw.listed .identity)) (Raw.assign []) trivial

theorem extend {p q x y : U} (i : r p q) (j : Known h x) (k : Known h y) :
    r (comp p (fork (a := tags a) x y)) (comp q (fork (a := tags a) x y)) :=
  d _ (List.mem_map_of_mem (Raw.listed .pull)) (Raw.assign [p,q,x,y]) ⟨i,
    d _ (List.mem_map_of_mem (Raw.listed .meet)) (Raw.assign [truth,eqn x x,eqn y y]) ⟨j,k⟩⟩

theorem combine {x y : U} (j : Known h x) (k : Known h y) :
    Known h (fork (a := tags a) x y) := by
  have i := extend d (p := truth) (q := eqn I I) (start d) j k
  have u (w : U) : comp F w = F := by
    rw [Flat.failure,(B).atom_dot,(B).constant,(B).constant]
  erw [(B).all_dot,u,(B).atom_dot,(B).left] at i
  exact i

include b

theorem known (x : U) : Known h x :=
  PointBasis.generate b (R := Known h) (start d) (combine d) x

theorem pullback {p q : U} (i : r p q) (x : U) : r (comp p x) (comp q x) := by
  apply PointBasis.generate b (R := fun t => r (comp p t) (comp q t)) _ _ x
  · change r (comp p I) (comp q I)
    rwa [(B).right,(B).right]
  intro u w _ _
  exact extend d i (known b d u) (known b d w)

omit b d

theorem closed_iff (b : Computes (tags a)) : Closed rules h ↔ Closed Universal.rules h := by
  constructor
  · intro i k e ρ
    obtain ⟨l,t,rfl⟩ := List.mem_map.mp e
    by_cases m : l = .pull
    · subst l
      exact fun j => pullback b i (p := ρ 0) (q := ρ 1) j (ρ 2)
    rw [← same m]
    exact i _ (List.mem_map_of_mem t) _
  intro i k e ρ
  obtain ⟨l,t,rfl⟩ := List.mem_map.mp e
  by_cases m : l = .pull
  · subst l
    exact fun j => (Universal.closed_iff.mp i).pull (p := ρ 0) (q := ρ 1) j.1 (fork (ρ 2) (ρ 3))
  rw [same m]
  exact i _ (List.mem_map_of_mem t) _
end Universal.Bound

end Flat

end Hstar.Observation.Completion.Reflection
