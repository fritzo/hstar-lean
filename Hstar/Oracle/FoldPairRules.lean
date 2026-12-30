module

public import Hstar.Oracle.SingleSeed

/-! # Two variables by reading the components of the first proof
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace FoldPair
open Flat UnaryHorn Sequent Shallow
open Raw (seq conclude assign relation)
open Seeded.Clauses (dot put)
open Delta (alphabet Program)
local notation "v" => Expr.var (α := ℕ)
local notation "B" => Sequent.basis Program
local notation "H" => Shallow.Basis.hd B
local notation "T" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B

def left := dot (.const Formal.first) (v 0)
def right := dot (.const Formal.second) (v 0)
def first (project : Bool) : Premise Unit :=
  if project then seq left right else .fact () (v 0)
def chain (project : Bool) := conclude [first project,seq right (v 1)] left (v 1)
def both (project : Bool) := conclude [first project,seq left (v 1)] left (put right (v 1))

def shared := [Leibniz.substitute,Single.start,Single.pull,Rejection.rule .left,
  Rejection.rule .right,Rejection.rule .intro,Rejection.rule .elim,Pairs.fixed]
def rules (project : Bool) := chain project :: both project :: shared

variable {h : Unit → Program → Prop} {b : Bool}
local notation "r" => relation h
def access (b : Bool) (h : Unit → Program → Prop) (z : Program) :=
  if b then relation h (comp H z) (comp T z) else h () z

theorem access_pair {p q : Program} (i : r p q) : access b h (conj p q) := by
  cases b
  · exact i
  change r (comp H (conj p q)) (comp T (conj p q))
  rwa [(B).hd_push,(B).tl_push]

theorem forward (i : Closed (rules b) h) : Closed Single.rules h := by
  have k : Closed shared h := fun c m => i c (.tail _ (.tail _ m))
  have tr (x y : Program) : access b h x → r (comp T x) y → r (comp H x) y := by
    intro m n
    have j := i _ (.head _) (assign [x,y])
    cases b <;> exact j ⟨m,n⟩
  have meet (x y : Program) : access b h x → r (comp H x) y → r (comp H x) (conj (comp T x) y) := by
    intro m n
    have j := i _ (.tail _ (.head _)) (assign [x,y])
    cases b <;> exact j ⟨m,n⟩
  intro c j ρ
  have e : c ∈ shared ∨ c = Rejection.rule .trans ∨ c = Rejection.rule .meet := by
    simp only [Single.rules,Single.logic,Single.shared,List.map_cons,List.map_nil,shared,
      List.mem_cons,List.not_mem_nil] at j ⊢
    tauto
  rcases e with z | rfl | rfl
  · exact k _ z ρ
  · intro a
    have m := tr (conj (ρ 0) (ρ 1)) (ρ 2) (access_pair a.1)
    erw [(B).hd_push,(B).tl_push] at m
    exact m a.2
  intro a
  have m := meet (conj (ρ 0) (ρ 1)) (ρ 2) (access_pair a.1)
  erw [(B).hd_push,(B).tl_push] at m
  exact m a.2

def unpair (h : Unit → Program → Prop) :=
  ∀ z, h () z → relation h (comp H z) (comp T z)

theorem backward (i : Closed Single.rules h) (u : b = false → unpair h) : Closed (rules b) h := by
  have d : Closed Single.logic h := fun c m => i c (.tail _ m)
  have a (z : Program) (j : access b h z) : r (comp H z) (comp T z) := by
    cases b
    · exact u rfl z j
    exact j
  intro c j ρ
  rcases List.mem_cons.mp j with rfl | j
  · intro f
    have l := Single.fire d .trans (by decide) [comp H (ρ 0),comp T (ρ 0),ρ 1]
    cases b <;> exact l ⟨a _ f.1,f.2⟩
  rcases List.mem_cons.mp j with rfl | j
  · intro f
    have l := Single.fire d .meet (by decide) [comp H (ρ 0),comp T (ρ 0),ρ 1]
    cases b <;> exact l ⟨a _ f.1,f.2⟩
  apply i
  simp only [Single.rules,Single.logic,Single.shared,List.map_cons,List.map_nil,shared,
    List.mem_cons,List.not_mem_nil] at j ⊢
  tauto

end FoldPair

end Hstar.Observation.Completion.Reflection
