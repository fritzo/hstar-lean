module

public import Hstar.Oracle.FixRespectList
public import Hstar.Oracle.LoopProof
import Hstar.Oracle.FixRespectModel
import Hstar.Oracle.LoopDirectModel

/-! # A model of the direct clauses when the rank reader returns numerals
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Board Sequent LocalData RankFold UnaryHorn
open Loop.Clauses (passes decode)
open Loop.Direct (labelled combined rejection_key)
open Reflection.Finite (Alphabet Program)
variable {a : Alphabet} {w : Term} (h : a.OrbitValid)
local notation "U" => Program (tags a)
local notation "S" => Loop.stream a
local notation "B" => Sequent.basis (Program (tags a))
local notation "V" => tags_valid h
local notation "model" => Unary.Decodes (Finite.Implies (tags_valid h))

private theorem last : ∀ σ, (clause 2).Step (fun _ => model) σ := by
  refine (clause_iff _ 2).mpr ?_
  intro x u v b k
  exact Unary.decoded (valid V ⟨2,x⟩ u v b (Unary.Decodes.get V k))

variable (e : Computes (tags a)) (t : ∀ {m}, (Loop.stream a).accept a m → Count m)
variable (k : Loop.Collects (Loop.stream a) a w (Finite.Implies (tags_valid h)))
include h e

private theorem joined {m n : U} (x y : U) (i : Count m) (j : Count n) :
    Unary.Product tuple (labelled m x) (labelled n y) (combined m n x y) :=
  (RankFold.product_iff e V ..).mp ⟨_,_,i,j,rfl,rfl,rfl,rfl⟩

include t k

private theorem collect (σ : ℕ → U) (g : passes S a (σ 0)) :
    model (tuple
      (read σ (Loop.Direct.key (Loop.Direct.rejection S w
        (Loop.Direct.input (RankFold.reader a) 0))))
      (send (absurdQ U)).key) := by
  obtain ⟨n,i⟩ := (t (m := decode a (σ 0)) ⟨_,g,rfl⟩).read
  rw [rejection_key e S w σ n i]
  let m : Cell U := Loop.matchSet S a w ⟨n,σ 1⟩
  change model (tuple (denial (send m)).key (send (absurdQ U)).key)
  rw [denial_eq]
  exact Unary.decoded (p := reject m) (q := absurdQ U)
    (((Finite.model V).existence_iff m).mp (k ⟨n,σ 1⟩))

theorem closed : Closed (clauses a w) (fun _ => model) := by
  intro z mem σ j
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
  let val (i : ℕ) := decode a (σ i)
  let x := labelled (val 0) (σ 1)
  let y := labelled (val 2) (σ 3)
  let p : Entry (tags a) := ⟨σ 0,σ 1⟩
  let q : Entry (tags a) := ⟨σ 2,σ 3⟩
  have ok (i : ℕ) (m : passes S a (σ i)) : Count (val i) := t ⟨σ i,m,rfl⟩
  have c := (LocalData.models h).closed V
  cases l with
  | refl => exact c.refl x ((RankFold.marked_iff e V _).mp ⟨_,ok 0 j,rfl⟩)
  | trans => exact c.trans (x := σ 0) (y := σ 1) (z := σ 2) j.1 j.2
  | pull => exact c.pull (p := p) (q := q) j (σ 4)
  | left => exact c.left (joined h e (σ 1) (σ 3) (ok 0 j.1) (ok 2 j.2))
  | right => exact c.right (joined h e (σ 1) (σ 3) (ok 0 j.1) (ok 2 j.2))
  | pair =>
    obtain ⟨i,o,u,v⟩ := j
    exact c.pair (p := p) (joined h e (σ 3) (σ 5) (ok 2 i) (ok 4 o)) u v
  | intro =>
    obtain ⟨i,o,u⟩ := j
    exact c.intro (p := x) (m := y.index) (x := σ 3)
      (joined h e (x.pull (B).tl).body (demand y.index (σ 3)).body (ok 0 i) (ok 2 o)) u
  | elim =>
    obtain ⟨i,o,u⟩ := j
    exact c.elim (p := x) (m := y.index) (x := σ 3)
      (joined h e (x.pull (B).tl).body (demand y.index (σ 3)).body (ok 0 i) (ok 2 o)) u
  | equation => exact c.equation (σ 0)
  | identity => exact c.identity
  | replace =>
    let z := send (Cell.eq (Sequent.fst U) (Sequent.snd U))
    have b := joined h e z.body (x.pull (keep (Sequent.snd U))).body (count _ 0) (ok 0 j)
    have r : labelled (numeral (tags a) 0) z.body = z := by
      rw [labelled,RankFold.index_at e]
      rfl
    rw [r] at b
    exact c.replace (p := x) b
  | collect => exact collect h e t k σ j
  | close => exact last h σ j

end Hstar.Observation.Completion.Reflection.FixRespect
