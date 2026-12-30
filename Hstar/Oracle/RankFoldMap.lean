module

public import Hstar.Oracle.RankFoldProof
public import Hstar.Oracle.UnaryHom
import Hstar.Oracle.UnaryHomEntries
import Hstar.Oracle.UnaryHomRules

/-! # Transport of the thirteen clauses

A map preserving application, constants and the rank premise preserves
proofs when it also carries the data guard and normalizer across.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Sequent Board LocalData Spelling
open Board.Unary (Hom key)
open Reflection.Finite (Alphabet Program)
open Reflection.Seeded (normal input)
open Formal (first second push)
local infixr:60 " ◆ " => Term.comp

section
variable {a b : Alphabet} {r : Program a → Prop} {s : Program b → Prop}
variable (f : Hom a b) (c : ∀ {x}, r x → s (f.run x))
local notation "B" => basis (Program a)
local notation "D" => basis (Program b)

theorem mapTest (x : Program a) : f.cell (test x) = test (f.run x) := by
  rw [test,zeros,f.eqCell]
  change Cell.eq (f.run (Finite.sub (Finite.dot x (B).tl) (B).hd))
    (f.run (Finite.code a (.app .k .bottom))) = _
  rw [f.sub,f.dot,f.tl,f.hd,f.code]
  rfl

theorem mapMeet (p q : Cell (Program a)) :
    f.cell (p.meet q) = (f.cell p).meet (f.cell q) := by
  change Cell.mk _ (f.run (Finite.sub
    (Finite.dot (Finite.code a (Merge.merge p.rank q.rank)) p.body) q.body)) = _
  rw [f.sub,f.dot,f.code]
  rfl

include c

theorem mapMarked {x} (d : Marked r x) : Marked s (f.run x) := by
  obtain ⟨i,h,rfl⟩ := d
  exact ⟨_,c h,by simp only [index,f.ap,f.code]⟩

theorem mapProduct {p q z : Entry a} (d : Product r p q z) :
    Product s (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨m,n,l,g,i,j,k,e⟩ := d
  refine ⟨_,_,c l,c g,?_,?_,?_,?_⟩
  · simp only [Hom.entry,i,index,f.ap,f.code]
  · simp only [Hom.entry,j,index,f.ap,f.code]
  · simp only [Hom.entry,k,index,higher,minus,f.ap,f.code]
  change f.run z.body = _
  rw [e]
  change f.run (Finite.sub (Finite.dot (conjunction _ _) p.body) q.body) = _
  simp only [f.sub,f.dot,conjunction,higher,minus,combine,pad,f.arrange,f.ap,f.code]
  rfl

theorem mapImp {p q z : Entry a} (d : Imp r p q z) :
    Imp s (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨x,h,rfl⟩ := d
  have t := mapProduct f c h
  rw [f.neg] at t
  exact ⟨_,t,f.neg x⟩

theorem mapAll {p q z : Entry a} (d : All r p q z) :
    All s (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨x,h,rfl⟩ := d
  have t := mapImp f c h
  rw [f.pull,f.hd] at t
  exact ⟨_,t,f.all x⟩

theorem mapCheck {p q z : Entry a} (d : Check r p q z) :
    Check s (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨_,l,_,g,_,u,k⟩ := d
  have m := mapImp f c l
  have n := mapImp f c g
  have i : f.run ((B).lift (B).tl) = (D).lift (D).tl :=
    f.code (push first (second ◆ second))
  rw [f.send,mapTest,f.hd,f.pull,i] at m n
  exact ⟨_,m,_,n,_,mapProduct f c u,mapAll f c k⟩

end

variable {a b : Alphabet} {r : Program (tags a) → Prop} {s : Program (tags b) → Prop}
variable (f : Hom (tags a) (tags b))
local notation "B" => basis (Program (tags a))
local notation "D" => basis (Program (tags b))

theorem mapInput (g : f.cell (guardQ a) = guardQ b) (x : Program (tags a)) :
    f.entry (input a x) = input b (f.run x) := by
  have i : f.cell ((guardQ a).pull (B).hd) = (guardQ b).pull (D).hd := by
    change Cell.mk _ (f.run (Finite.dot (guardQ a).body (B).hd)) = _
    rw [f.dot,f.hd,← g]
    rfl
  rw [input,f.send,mapMeet,i,mapTest]
  rfl

theorem mapResult (h : f.run (Finite.code (tags a) (normal a)) = Finite.code (tags b) (normal b))
    (x u : Program (tags a)) :
    f.entry (Seeded.Fused.result a x u) = Seeded.Fused.result b (f.run x) (f.run u) := by
  unfold Seeded.Fused.result
  rw [f.send,f.eqCell]
  change send (Cell.eq
    (f.run (Finite.sub (Finite.dot (Finite.code (tags a) .closure) u)
      (Finite.dot (Finite.code (tags a) (normal a)) x)))
    (f.run (Finite.dot (Finite.code (tags a) (normal a)) x))) = _
  rw [f.sub,f.dot,f.dot,f.code,h]
  rfl

theorem transport (g : f.cell (guardQ a) = guardQ b)
    (h : f.run (Finite.code (tags a) (normal a)) = Finite.code (tags b) (normal b))
    (c : ∀ {x}, r x → s (f.run x)) {x} (d : Proof a r x) : Proof b s (f.run x) := by
  induction d with
  | refl p e =>
    rw [f.pair,f.key]
    exact .refl _ (mapMarked f c e)
  | trans _ _ i j =>
    rw [f.pair] at i j ⊢
    exact .trans i j
  | pull _ y i =>
    simp only [f.pair,f.key,f.pull] at i ⊢
    exact .pull i _
  | left u =>
    rw [f.pair,f.key,f.key]
    exact .left (mapProduct f c u)
  | right u =>
    rw [f.pair,f.key,f.key]
    exact .right (mapProduct f c u)
  | pair u _ _ i j =>
    simp only [f.pair,f.key] at i j ⊢
    exact .pair (mapProduct f c u) i j
  | intro u _ i =>
    have t := mapProduct f c u
    rw [f.pull,f.tl,f.demand] at t
    rw [f.pair,f.key,f.key,f.send,f.absurd] at i
    rw [f.pair,f.key,f.succKey]
    exact .intro t i
  | elim u _ i =>
    have t := mapProduct f c u
    rw [f.pull,f.tl,f.demand] at t
    rw [f.pair,f.key,f.succKey] at i
    rw [f.pair,f.key,f.key,f.send,f.absurd]
    exact .elim t i
  | equation y =>
    rw [f.pairKey,f.negative,f.negative]
    exact .equation (f.run y)
  | identity =>
    rw [f.pairKey,f.negative,f.absurd,f.eqCell,show f.run (B).i = (D).i from f.code .identity]
    exact .identity
  | replace u =>
    have t := mapProduct f c u
    have e : f.cell (Cell.eq (Sequent.fst (Program (tags a))) (Sequent.snd (Program (tags a)))) =
        Cell.eq (Sequent.fst (Program (tags b))) (Sequent.snd (Program (tags b))) :=
      f.raw (Raw.eq (first ◆ first) (second ◆ first))
    have i : f.run (keep (Sequent.fst (Program (tags a)))) = keep (Sequent.fst (Program (tags b))) :=
      f.code (push (first ◆ first) second)
    have j : f.run (keep (Sequent.snd (Program (tags a)))) = keep (Sequent.snd (Program (tags b))) :=
      f.code (push (second ◆ first) second)
    rw [f.send,e,f.pull,j] at t
    rw [f.pair,f.key,f.key,f.pull,i]
    exact .replace t
  | collect u =>
    have t := mapCheck f c u
    rw [f.send,g] at t
    rw [f.pair,f.key,f.key,f.denial,f.send,f.absurd]
    exact .collect t
  | @close p w x y u e v _ i =>
    have t := mapProduct f c e
    rw [f.pull,f.tl,mapInput f g] at t
    have j := congrArg f.run v
    change f.run (Finite.sub u (Finite.dot (Finite.code (tags a) (normal a)) x)) =
      f.run (Finite.dot (Finite.code (tags a) (normal a)) y) at j
    rw [f.sub,f.dot,f.dot,h] at j
    rw [f.pair,f.key,f.key,f.send,mapTest] at i
    rw [f.pair,f.key,f.key,mapResult f h]
    exact .close t j i

end Hstar.Observation.Completion.Reflection.RankFold
