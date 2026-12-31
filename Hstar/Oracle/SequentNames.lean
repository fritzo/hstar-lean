module

import Hstar.Oracle.SequentLogic
public import Hstar.Oracle.SequentChain
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Programs as names in a countermodel

A name is a program at some finite stage, carried to each later
stage by weakening. A universal challenge holds precisely when
all such names pass.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Sequent.Forcing
open Filter
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
local notation "Q" => Cell U
local notation "pack" => repack U
variable {r : Cell U → Cell U → Prop}

structure Name (V : Type) [Frame V] where
  atStage : ℕ → V
  step : ∀ᶠ i in atTop, atStage (i + 1) = (basis V).dot (atStage i) (basis V).tl

instance : CoeFun (Name U) (fun _ => ℕ → U) := ⟨Name.atStage⟩

namespace Name
def shift (x : U) : ℕ → U
  | 0 => x
  | n + 1 => shift x n ◆ tl

def atTime (k : ℕ) (x : U) : Name U where
  atStage i := shift x (i - k)
  step := by
    apply eventually_atTop.mpr
    refine ⟨k,fun i h => ?_⟩
    rw [Nat.add_comm i 1,Nat.add_sub_assoc h,Nat.add_comm 1,shift]

theorem display (k : ℕ) (x : U) : atTime k x k = x := by
  change shift x (k - k) = x
  rw [Nat.sub_self,shift]

def post (u : U) (x : Name U) : Name U :=
  ⟨fun i => u ◆ x i,x.step.mono fun i h => by rw [h,(B).assoc]⟩

def ap (x y : Name U) : Name U :=
  ⟨fun i => (B).sub (x i) (y i),(x.step.and y.step).mono fun i h =>
    by rw [h.1,h.2,(B).distribute]⟩

def const (u : U) : Name U := ⟨fun _ => (B).ap (B).k u,Eventually.of_forall
  fun _ => ((B).constant _ _).symm⟩

end Name

theorem coherent_meet {p q : ℕ → Q} (h : Coherent p) (j : Coherent q) :
    Coherent (fun i => (p i).meet (q i)) :=
  (h.and j).mono fun i k => by simp only [k.1,k.2,Cell.meet_pull]

theorem coherent_neg {p : ℕ → Q} (h : Coherent p) : Coherent (fun i => (p i).neg) :=
  h.mono fun i k => by simp only [k,neg_pull]

theorem coherent_eq (x y : Name U) : Coherent (fun i => Cell.eq (x i) (y i)) :=
  (x.step.and y.step).mono fun i h => by simp only [h.1,h.2,Cell.eq_pull]

namespace Chain
variable (w : Chain r)

theorem meet (p q : ℕ → Q) :
    w.Has (fun i => (p i).meet (q i)) ↔ w.Has p ∧ w.Has q :=
  ⟨fun h => ⟨h.mono fun _ k => w.logic.trans k (w.logic.left _ _),
    h.mono fun _ k => w.logic.trans k (w.logic.right _ _)⟩,
    fun h => (h.1.and h.2).mono fun _ k => w.logic.pair k.1 k.2⟩

theorem all {p : ℕ → Q}
    (e : ∀ᶠ i in atTop, p (i + 1) = (p i).pull ((B).lift tl)) :
    w.Has (fun i => (p i).all) ↔
      ∀ x : Name U, w.Has (fun i => (p i).pull ((B).plug (x i))) := by
  refine ⟨fun h x => h.mono fun i k => w.logic.atTerm k (x i),fun h => ?_⟩
  obtain ⟨k,s⟩ := eventually_atTop.mp e
  obtain ⟨i,j,l⟩ := frequently_atTop.mp (w.offered p e) k
  rcases l with l | l
  · exact w.keep (k := i) (fun n d => by rw [s n (j.trans d),Cell.all_pull]) l
  let x := Name.atTime (i + 1) hd
  have a (n : ℕ) (d : i + 1 ≤ n) :
      (p (n + 1)).pull ((B).plug (x (n + 1))) = ((p n).pull ((B).plug (x n))).pull tl := by
    have u : x (n + 1) = x n ◆ tl := by
      change Name.shift hd (n + 1 - (i + 1)) = Name.shift hd (n - (i + 1)) ◆ tl
      rw [Nat.add_comm n 1,Nat.add_sub_assoc d,Nat.add_comm 1,Name.shift]
    rw [s _ ((Nat.le_succ_of_le j).trans d),u,Cell.pull_pull,Cell.pull_pull,
      Shallow.Basis.lift,Shallow.Basis.plug,Shallow.Basis.plug,(B).push_dot,(B).hd_push,
      (B).assoc,(B).tl_push,(B).push_dot,(B).left,(B).right]
  apply False.elim
  apply (w.neg (p := fun n => (p n).pull ((B).plug (x n)))
    (eventually_atTop.mpr ⟨i + 1,a⟩)).mp _ (h x)
  apply w.keep (k := i + 1)
  · intro n d
    rw [a n d,neg_pull]
  rw [s _ j,show x (i + 1) = hd from Name.display _ _,Cell.pull_pull,
    Shallow.Basis.lift,Shallow.Basis.plug,(B).push_dot,(B).hd_push,(B).assoc,
    (B).tl_push,(B).right]
  exact l

end Chain
end Hstar.Observation.Completion.Reflection.Sequent.Forcing
