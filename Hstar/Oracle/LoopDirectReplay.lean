module

public import Hstar.Oracle.LoopDirectModel
import Hstar.Oracle.LoopDirectCollect

/-! # Every proof with canonical iterators uses the direct clauses -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open Reflection.Finite (Alphabet Program)
open RankFold (Count Computes numeral)
open LocalData (tags)
open Clauses (passes decode)
open Board

variable {b : Base} {a : Alphabet} {w : Term}
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))

private theorem name (p : Entry (tags a)) {m : U} (e : p.index = RankFold.index m) :
    p = labelled m p.body := by rw [labelled,← e]

variable (u : ∀ {m}, Count m → b.accept a m)
include u

private theorem expand {p q t : Entry (tags a)} (h : RankFold.Product Count p q t) :
    ∃ x y, passes b a x ∧ passes b a y ∧
      p.index = RankFold.index (decode a x) ∧ q.index = RankFold.index (decode a y) ∧
      t = combined (decode a x) (decode a y) p.body q.body := by
  obtain ⟨m,n,i,j,e,f,r,s⟩ := h
  obtain ⟨x,h,rfl⟩ := u i
  obtain ⟨y,k,rfl⟩ := u j
  exact ⟨x,y,h,k,e,f,by rw [combined,labelled,decode,decode,← r,← s]⟩

variable (c : Computes (tags a)) (v : (tags a).Valid)
  {holds : Unit → Program (tags a) → Prop} (d : UnaryHorn.Closed (clauses b a w) holds)
include c v d

private theorem replay_replace {p t : Entry (tags a)}
    (h : RankFold.Product Count (send (Sequent.Cell.eq (Sequent.fst U) (Sequent.snd U)))
      (p.pull (Sequent.keep (Sequent.snd U))) t) :
    holds () (tuple t.key (p.pull (Sequent.keep (Sequent.fst U))).key) := by
  obtain ⟨_,_,i,j,e,f,r,s⟩ := h
  obtain ⟨m,rfl⟩ := i.read
  change stage (tags a) 0 = RankFold.index (numeral (tags a) m) at e
  rw [RankFold.index_at c] at e
  obtain rfl := stage_injective v e
  obtain ⟨x,h,rfl⟩ := u j
  rw [name p f,Entry.key,r,s]
  exact fire d .replace [x,p.body] h

theorem contains {x : U} (h : Proof b a w Count x) : holds () x := by
  induction h with
  | refl p e =>
    obtain ⟨m,i,k⟩ := e
    obtain ⟨x,h,rfl⟩ := u i
    rw [name p k]
    exact fire d .refl [x,p.body] h
  | @trans x y z _ _ i j => exact fire d .trans [x,y,z] ⟨i,j⟩
  | @pull p q _ x i => exact fire d .pull [p.index,p.body,q.index,q.body,x] i
  | @left p q t h =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u h
    rw [name p e]
    exact fire d .left [x,p.body,y,q.body] ⟨i,j⟩
  | @right p q t h =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u h
    rw [name q f]
    exact fire d .right [x,p.body,y,q.body] ⟨i,j⟩
  | @pair p q z t h _ _ m n =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u h
    rw [name q e] at m
    rw [name z f] at n
    exact fire d .pair [p.index,p.body,x,q.body,y,z.body] ⟨i,j,m,n⟩
  | @intro p t m z h _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u h
    change m = _ at f
    rw [name p e,f]
    exact fire d .intro [x,p.body,y,z] ⟨i,j,l⟩
  | @elim p t m z h _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u h
    change m = _ at f
    rw [name p e,f] at l
    exact fire d .elim [x,p.body,y,z] ⟨i,j,l⟩
  | equation x => exact fire d .equation [x] trivial
  | identity => exact fire d .identity [] trivial
  | replace h => exact replay_replace u c v d h
  | collect h => exact replay_collect d c v u h
  | @loop p q t z s f g h _ _ _ l m n =>
    obtain ⟨x,y,i,j,e,k,rfl⟩ := expand u h
    rw [name p e,name q k] at l
    rw [name q k] at m
    rw [name p e]
    exact fire d .close [x,p.body,y,q.body,z,s,f,g] ⟨i,j,l,m,n⟩

omit d

def Has (b : Base) (a : Alphabet) (w : Term) :=
  UnaryHorn.Least (a := tags a) (clauses b a w) ()

theorem replay {x : U} (h : Proof b a w Count x) : Has b a w x := fun _ d => contains u c v d h

theorem exact_iff (only : ∀ {m}, b.accept a m → Count m) (x : U) :
    Has b a w x ↔ Proof b a w Count x :=
  ⟨fun h => h _ (closed (r := Count) (fun x => x) c only w),replay u c v⟩

end Hstar.Observation.Completion.Reflection.Loop.Direct
