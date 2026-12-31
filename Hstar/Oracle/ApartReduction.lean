module

public import Hstar.Oracle.ApartCarry
public import Hstar.Oracle.ApartRank
import Hstar.Oracle.CompletedOrder

/-! # A finite reduction at the order of every arrow type

For a non-atomic domain, carry the challenge in the purported counterexample.
Testing the proposed argument for exact agreement with the reconstructed
counterexample rules out spurious arguments. This exploits extensional
equality of the full program, including any unused fields.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Reflection
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PAIR" => embed (Algebra.denote Term.pair)
open DataTerms (value value_app value_comp value_bot curry)
open Reflection.Formal (first second pointwise)
open Reflection.Merge (value_first value_second point_at curry_at)
open Shallow.Basis (concrete)
local infixl:80 " ▹ " => Term.app
local infixr:70 " ◇ " => Term.comp
namespace Simple
local infixr:50 " ⇛ " => Simple.arr
local notation "hd₀" => concrete.hd
local notation "tl₀" => concrete.tl

def ground (b : Simple) := curry ▹
  (b.constant ◇ pointwise first (readTerm ◇ second))

theorem ground_iff (b : Simple) (e : Completion) :
    (apart ⇛ b).Has (value b.ground ⋅ e) ↔ Holds 1 e := by
  rw [Has,holds_step]
  simp only [ground,curry_at,value_comp,comp_apply,constant_iff,point_at,value_first,
    Shallow.Basis.hd_pair,read_value,value_second,Shallow.Basis.tl_pair]
  exact for_all fun x => Apart (e ⋅ x)

def diagonal (a b : Simple) (r : Term) :=
  let t := a.get ◇ second
  let z := r ◇ pointwise first t
  curry ▹ (b.constant ◇ Formal.push second (a.carry ◇ Formal.push z t))

theorem diagonal_iff (a b : Simple) (r : Term) {n : ℕ}
    (h : ∀ x, a.Has (value r ⋅ x) ↔ Holds n x) (e : Completion) :
    (a ⇛ b).Has (value (diagonal a b r) ⋅ e) ↔ Holds (n + 1) e := by
  rw [Has,holds_step]
  simp only [diagonal,curry_at,value_comp,comp_apply,constant_iff,Merge.pair_at,value_second,
    value_first,Shallow.Basis.tl_pair,Shallow.Basis.hd_pair,point_at,apart_pair]
  constructor
  · intro good t hit
    let y := value r ⋅ (e ⋅ t)
    have i : a.Has y := (h _).mpr hit
    apply good _ ((a.carry_iff y t).mpr i)
    rw [get_carry]
  intro no z mem eq
  exact no _ ((h _).mp ((a.carry_iff _ _).mp (eq ▸ mem)))

/-- Follow a branch witnessing maximal type order. -/
def reduce : Simple → Term
  | .apart => .identity
  | .arr a b =>
    if a.order + 1 ≤ b.order then Term.k ◇ b.reduce
    else if a.order = 0 then b.ground else diagonal a b a.reduce

theorem zero {a : Simple} (h : a.order = 0) : a = apart := by
  cases a with
  | apart => rfl
  | arr => rw [order] at h; omega

theorem reduction {a : Simple} (i : 0 < a.order) (e : Completion) :
    a.Has (value a.reduce ⋅ e) ↔ Holds a.order e := by
  induction a generalizing e with
  | apart => exact (Nat.lt_irrefl _ i).elim
  | arr a b ha hb =>
    rw [reduce,order]
    split
    next h =>
      rw [max_eq_right h,value_comp,comp_apply,Has]
      change (∀ x, a.Has x → b.Has (K ⋅ (value b.reduce ⋅ e) ⋅ x)) ↔ _
      obtain ⟨x,m⟩ := a.inhabited
      simp only [k_apply,hb (by omega)]
      exact ⟨fun k => k x m,fun k _ _ => k⟩
    next h =>
      rw [max_eq_left (by omega : b.order ≤ a.order + 1)]
      split
      next z =>
        rw [z,zero z]
        exact ground_iff b e
      next z => exact diagonal_iff a b _ (ha (by omega)) e

end Simple
end Dependent
end Hstar.Observation.Completion
