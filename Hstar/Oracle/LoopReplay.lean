module

public import Hstar.Oracle.LoopProof

/-! # Recovering the sequent rules from the unary clauses

Only the substitution and constant laws and a certificate for each
Church numeral are needed. This direction uses no model of the data
or of the membership program.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop
open RankFold Sequent LocalData Board
open Reflection.Finite (Alphabet Program)
variable {b : Base} {a : Alphabet} (w : Term)
variable (c : Computes (tags a)) (u : ∀ {m}, Count m → b.accept a m)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "Q" => Cell (Program (tags a))
include c u

theorem product (p q : Q) :
    RankFold.Product (b.accept a) (send p) (send q) (send (p.meet q)) := by
  refine ⟨_,_,u (count _ p.rank),u (count _ q.rank),
    (index_at c _).symm,(index_at c _).symm,?_,?_⟩
  · rw [higher_at c,index_at c]
    rfl
  rw [conjunction_at c]
  rfl

theorem core : Core (Derives b a w) where
  refl p := Proof.refl (send p) ⟨_,u (count _ p.rank),(index_at c p.rank).symm⟩
  trans i j := Proof.trans i j
  pull {p q} d x := Proof.pull (p := send p) (q := send q) d x
  left p q := Proof.left (product c u p q)
  right p q := Proof.right (product c u p q)
  pair {p q t} i j := Proof.pair (p := send p) (product c u q t) i j
  fresh p n x := by
    have t := product c u (p.pull (B).tl) (challenge n x)
    exact ⟨fun d => Proof.elim (p := send p) (m := stage _ n) (x := x) t d,
      fun d => Proof.intro (p := send p) (m := stage _ n) (x := x) t d⟩
  equation x := Proof.equation x

theorem logic : Logic (Derives b a w) where
  toCore := core w c u
  identity p x := by
    let i := (B).i
    have d : Derives b a w (absurdQ U).neg (Cell.eq i i) := Proof.identity
    have g := core w c u
    have k := g.pull d x
    rw [neg_pull,fail_pull,Cell.eq_pull,show i = (B).i from rfl,(B).left] at k
    exact g.trans ((g.negation _ _).mpr (g.right _ _)) k
  replace p := Proof.replace (p := send p) (product c u _ (p.pull (keep (Sequent.snd U))))

theorem check (q : Q) :
    Check b a w (b.accept a) (send q) (send (matchSet b a w q)) := by
  let x : Q := ⟨0,term a w⟩
  let y := q.pull ((B).lift (B).tl)
  have i (p v : Q) : Imp (b.accept a) (send p) (send v) (send (arrow p v)) :=
    ⟨_,product c u p v.neg,rfl⟩
  exact ⟨_,i x y,_,i y x,_,product c u _ _,_,i ((b.guard a).pull (B).hd) _,rfl⟩

theorem collects : Collects b a w (Derives b a w) := by
  intro q
  let m : Q := matchSet b a w q
  apply ((logic w c u).existence_iff m).mpr
  rw [Derives,Unary.key,← denial_eq]
  exact Proof.collect (q := send q) (v := send m) (check w c u q)

theorem invariant : Invariant b a (Derives b a w) := by
  intro p q z s f g _ d e k
  exact Proof.loop (p := send p) (q := send q) (z := z) (s := s) (u := f) (v := g)
    (product c u (p.pull (B).tl) q) d e k

end Hstar.Observation.Completion.Reflection.Loop
