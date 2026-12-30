module

public import Hstar.Oracle.FixRespectList
public import Hstar.Oracle.LoopSpelling
import Hstar.Oracle.FixRespectTwo
import Hstar.Oracle.LoopDirectModel
import Hstar.Oracle.LoopRanks

/-! # Arithmetic in every predicate closed under the thirteen clauses
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent LocalData Board
open Loop (Reduction atom)
open Loop.Clauses (passes decode)
open Loop.Direct (labelled combined rejection_key)
open RankFold (index numeral)
open Reflection.Finite (Alphabet Program)
open Seeded.Clauses (Label labels)
variable {a : Alphabet} {w : Term} {h : Unit → Program (tags a) → Prop}
local notation "U" => Program (tags a)
local notation "Q" => Cell (Program (tags a))
local notation "B" => Sequent.basis (Program (tags a))
local notation "S" => Loop.stream a

private def assign (xs : List U) (i : ℕ) := xs[i]?.getD (origin (tags a))

variable (e : Reduction a)
include e

private theorem certificate (n : ℕ) : ∃ x, passes S a x ∧ decode a x = numeral (tags a) n := by
  obtain ⟨x,u,k⟩ := e.accepts (RankFold.count (tags a) n)
  exact ⟨x,u,k.symm⟩

private theorem name (p : Q) {m : U} (i : m = numeral (tags a) p.rank) :
    send p = labelled m p.body := by rw [labelled,i,RankFold.index_at e.computes]; rfl

private theorem product (p q : Q) {m n : U} (i : m = numeral (tags a) p.rank)
    (j : n = numeral (tags a) q.rank) :
    send (p.meet q) = combined m n p.body q.body := by
  rw [combined,labelled,i,j,RankFold.higher_at e.computes,RankFold.index_at e.computes,
    RankFold.conjunction_at e.computes]
  rfl

variable (d : UnaryHorn.Closed (clauses a w) h)
include d

omit e in
private theorem fire (l : Label) (xs : List U) :
    (rule (S).observer (RankFold.reader a) w l).Step h (assign xs) :=
  d _ (List.mem_map_of_mem (show l ∈ labels by cases l <;> decide)) _

private theorem core : Core (sequent h) where
  refl p := by
    obtain ⟨x,g,i⟩ := certificate e p.rank
    rw [sequent,Unary.key,name e p i]
    exact fire d .refl [x,p.body] g
  trans {p q t} b c := fire d .trans [(send p).key,(send q).key,(send t).key] ⟨b,c⟩
  pull {p q} b x := fire d .pull [(send p).index,p.body,(send q).index,q.body,x] b
  left p q := by
    obtain ⟨x,g,i⟩ := certificate e p.rank
    obtain ⟨y,l,j⟩ := certificate e q.rank
    rw [sequent,Unary.key,product e p q i j,name e p i]
    exact fire d .left [x,p.body,y,q.body] ⟨g,l⟩
  right p q := by
    obtain ⟨x,g,i⟩ := certificate e p.rank
    obtain ⟨y,l,j⟩ := certificate e q.rank
    rw [sequent,Unary.key,product e p q i j,name e q j]
    exact fire d .right [x,p.body,y,q.body] ⟨g,l⟩
  pair {p q t} b c := by
    obtain ⟨x,g,i⟩ := certificate e q.rank
    obtain ⟨y,l,j⟩ := certificate e t.rank
    rw [sequent,Unary.key,name e q i] at b
    rw [sequent,Unary.key,name e t j] at c
    rw [sequent,Unary.key,product e q t i j]
    exact fire d .pair [(send p).index,p.body,x,q.body,y,t.body] ⟨g,l,b,c⟩
  fresh p n f := by
    obtain ⟨x,g,i⟩ := certificate e p.rank
    obtain ⟨y,l,j⟩ := certificate e n
    have k : stage (tags a) n = index (decode a y) := by rw [j,RankFold.index_at e.computes]
    have t : send (⟨(layout U).bind n,f⟩ : Q) = (⟨mark (index (decode a y)),f⟩ : Entry (tags a)) := by
      rw [← k]
      rfl
    rw [sequent,sequent,Unary.key,Unary.key,
      product e (p.pull (B).tl) (challenge n f) i j,name e p i,t]
    let xs := [x,p.body,y,f]
    exact ⟨fun b => fire d .elim xs ⟨g,l,b⟩,fun b => fire d .intro xs ⟨g,l,b⟩⟩
  equation x := fire d .equation [x] trivial

theorem logic : Logic (sequent h) where
  toCore := core e d
  identity p x := by
    let i := (B).i
    have b : sequent h (absurdQ U).neg (Cell.eq i i) := fire d .identity [] trivial
    have g := core e d
    have k := g.pull b x
    rw [neg_pull,fail_pull,Cell.eq_pull,show i = (B).i from rfl,(B).left] at k
    exact g.trans ((g.negation _ _).mpr (g.right _ _)) k
  replace p := by
    obtain ⟨x,g,i⟩ := certificate e p.rank
    rw [sequent,Unary.key,product e (Cell.eq (Sequent.fst U) (Sequent.snd U))
      (p.pull (keep (Sequent.snd U))) rfl i,name e (p.pull (keep (Sequent.fst U))) i]
    exact fire d .replace [x,p.body] g

theorem collects : Loop.Collects S a w (sequent h) := by
  rintro ⟨n,f⟩
  obtain ⟨x,g,i⟩ := certificate e n
  let m : Q := Loop.matchSet S a w ⟨n,f⟩
  apply ((logic e d).existence_iff m).mpr
  rw [sequent,Unary.key,← denial_eq]
  have j := rejection_key e.computes S w (assign [x,f]) n i
  change _ = (denial (send m)).key at j
  rw [← j]
  exact fire d .collect [x,f] g

omit d in
theorem lower {op : Term} {Γ : Power.Ctx} {p : Power.Source.Formula Γ} (u : Power.Source.Proof [] p) :
    UnaryHorn.Least (clauses a (atom op)) () (term a (Loop.target a op p.encode)) := by
  rw [Loop.target_key]
  intro m b
  have k := (clause_iff m 2).mp
    (b _ (List.mem_map_of_mem (show Label.close ∈ labels by decide)))
  have c := LocalData.rebase_logic (logic e b) (term a a.z) (term a a.s) (term a a.fold)
  exact compileTwo e c k (collects e b) u

end Hstar.Observation.Completion.Reflection.FixRespect
