module

public import Hstar.Oracle.ClassicalTransport
public import Hstar.Oracle.BoundUniversal

/-! # A ten-clause logical core with exactly the same closed predicates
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
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atomQ" => Shallow.Basis.atom B

open PointBasis (fork)
variable {h : Unit → Program → Prop}
local notation "r" => relation h
variable (d : Closed base h)
include d

theorem fire (l : Label) (e : l ∈ shared) (xs : List Program) :
    (Rejection.rule l).Step h (assign xs) :=
  d _ (List.mem_map_of_mem e) _

theorem seeds : Closed Universal.Bound.seeds h := by
  intro x m ρ
  simp only [Universal.Bound.seeds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact d _ (List.mem_map_of_mem (show Label.identity ∈ shared by decide)) ρ
  · exact d _ (List.mem_map_of_mem (show Label.meet ∈ shared by decide)) ρ
  intro i
  have t : h () (comp (conj (ρ 0) (ρ 1)) (fork (ρ 2) (ρ 3))) :=
    fire d .pull (by decide) [conj (ρ 0) (ρ 1),ρ 2,ρ 3] i
  erw [(B).push_dot (ρ 0) (ρ 1)] at t
  exact t

theorem pullback {p q : Program} (i : r p q) (a : Program) : r (comp p a) (comp q a) :=
  Universal.Bound.pullback red.computes (seeds d) i a

theorem logic : Fragment r where
  test u v := by
    let a0 := (B).atom (B).hd (B).tl
    have m : r a0 a0 := fire d .test (by decide) [] trivial
    have t := pullback d m (conj u v)
    unfold a0 at t
    rwa [(B).atom_dot,(B).hd_push,(B).tl_push] at t
  trans {p q t} i j := fire d .trans (by decide) [p,q,t] ⟨i,j⟩
  pull := pullback d
  left {p q} i j := fire d .left (by decide) [p,q] ⟨i,j⟩
  right {p q} i j := fire d .right (by decide) [p,q] ⟨i,j⟩
  meet {p q t} i j := fire d .meet (by decide) [p,q,t] ⟨i,j⟩
  intro {p q} i := fire d .intro (by decide) [p,q] i
  counit {q} i := fire d .elim (by decide) [q] i

  identity := fire d .identity (by decide) [] trivial

omit d
theorem equivalence : Closed compact h ↔ Closed ordinary h := by
  constructor
  · intro i
    have b : Closed base h := fun k m => i k (.tail _ m)
    have j : Transport r := fun p => i substitute (.head _) (assign [p])
    intro k m ρ
    rcases List.mem_cons.mp m with rfl | m
    · exact (logic b).stable j (ρ 0)
    rcases List.mem_cons.mp m with rfl | m
    · exact (logic b).replace j (ρ 0)
    exact b k m ρ
  intro i
  have b : Closed base h := fun k m => i k (.tail _ (.tail _ m))
  have a : Stable r := fun p => i _ (.head _) (assign [p])
  have j : Replace r := fun p => i _ (.tail _ (.head _)) (assign [p])
  intro k m ρ
  rcases List.mem_cons.mp m with rfl | m
  · exact (logic b).transport a j (ρ 0)
  exact b k m ρ

end Leibniz

end Flat

end Hstar.Observation.Completion.Reflection
