module

public import Hstar.Oracle.ApartTypes
public import Hstar.Oracle.MergeLevels
import Hstar.Oracle.CompletedOrder

/-! # Compiling one-atom types at their exact order

Order is the usual nesting depth to the left of an arrow. The signed
atom has an existential equation witness. The compiler combines the
argument, the argument's membership witness, and the challenge to the
result into a single quantifier. No codes for types occur at runtime.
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

def order : Simple → ℕ
  | .apart => 0
  | .arr a b => max (a.order + 1) b.order

def accepts : Simple → Term → Term
  | .apart, _ => pointwise (Merge.promoteBase ◇ first) second
  | .arr _ _, q => q ◇ first

def rejects : Simple → Term → Term
  | .apart, _ => first
  | .arr _ _, q => pointwise (q ◇ first) second

def compile : Simple → Term
  | .apart => Term.k
  | .arr a b =>
    let x := first ◇ first ◇ second
    let u := second ◇ first ◇ second
    let v := second ◇ second
    let arg := accepts a a.compile ◇ Formal.push x u
    let out := rejects b b.compile ◇ Formal.push (pointwise first x) v
    curry ▹ pointwise (Merge.merge a.order (b.order - 1) ◇ arg) out

def Correct (a : Simple) := ∀ x, a.Has x ↔ Holds (max a.order 1) (value a.compile ⋅ x)

theorem accepts_iff {a : Simple} (k : a.Correct) (x : Completion) :
    a.Has x ↔ ∃ u, Holds a.order (value (accepts a a.compile) ⋅ pair x u) := by
  cases a with
  | apart =>
    change (¬ Holds 0 x) ↔ _
    rw [← Merge.promoteBase_at,holds_step,not_forall]
    simp only [accepts,order,point_at,value_comp,comp_apply,value_first,value_second,
      Shallow.Basis.hd_pair,Shallow.Basis.tl_pair,not_not]
  | arr a b =>
    have p : 1 ≤ (a ⇛ b).order := by rw [order]; omega
    rw [k x,max_eq_left p]
    simp only [accepts,value_comp,comp_apply,value_first,Shallow.Basis.hd_pair,exists_const_iff,
      Nonempty.intro x,true_and]

theorem rejects_iff {a : Simple} (k : a.Correct) (x : Completion) :
    ¬ a.Has x ↔ ∃ v, Holds (a.order - 1) (value (rejects a a.compile) ⋅ pair x v) := by
  cases a with
  | apart =>
    change (¬ ¬ Holds 0 x) ↔ _
    simp only [not_not,rejects,order,Nat.zero_sub,value_first,Shallow.Basis.hd_pair,
      exists_const_iff,Nonempty.intro x,true_and]
  | arr a b =>
    have p : max (a ⇛ b).order 1 = (a ⇛ b).order - 1 + 1 := by simp only [order]; omega
    rw [k x,p,holds_step,not_forall]
    simp only [rejects,point_at,value_comp,comp_apply,value_first,value_second,
      Shallow.Basis.hd_pair,Shallow.Basis.tl_pair,not_not]

theorem correct (a : Simple) : a.Correct := by
  induction a with
  | apart =>
    intro x
    change Apart x ↔ Holds 1 (K ⋅ x)
    simp only [holds_step,k_apply,forall_const]
    rfl
  | arr a b ha hb =>
    intro f
    have p : max (a ⇛ b).order 1 = max a.order (b.order - 1) + 1 := by
      simp only [order]
      omega
    rw [p,holds_step,Has,compile]
    simp only [curry_at,point_at,value_comp,comp_apply,value_first,value_second,
      Shallow.Basis.hd_pair,Shallow.Basis.tl_pair,Merge.pair_at,Merge.merge_at]
    constructor
    · intro good w bad
      exact (rejects_iff hb _).mpr ⟨_,bad.2⟩ (good _ ((accepts_iff ha _).mpr ⟨_,bad.1⟩))
    intro no x i
    by_contra j
    obtain ⟨u,r⟩ := (accepts_iff ha _).mp i
    obtain ⟨v,s⟩ := (rejects_iff hb _).mp j
    apply no (pair (pair x u) v)
    rw [Shallow.Basis.hd_pair,Shallow.Basis.tl_pair,Shallow.Basis.hd_pair,Shallow.Basis.tl_pair]
    exact ⟨r,s⟩

theorem rank {a : Simple} (i : 0 < a.order) : Defines a.order a.Has :=
  ⟨value a.compile,fun x => by rw [a.correct x,max_eq_left (show 1 ≤ a.order from i)]⟩

theorem tower_order (n : ℕ) : (tower n).order = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower]
    simp only [order,ih]
    omega

end Simple
end Dependent
end Hstar.Observation.Completion
