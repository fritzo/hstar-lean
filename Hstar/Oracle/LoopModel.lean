module

public import Hstar.Oracle.LoopImage
import Hstar.Oracle.UnaryHomEntries
import Hstar.Oracle.UnaryHomRules
import Hstar.Oracle.RankFoldMap

/-! # Conditional soundness of the unary clauses

The hypotheses concern accepted ranks, the chosen membership test and
the callback rule. A proof of any program key decodes after identification,
and every sequent among these proofs holds in the original model.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop
open RankFold Sequent LocalData Board Spelling
open Formal (first second push)
open Reflection.Finite (Alphabet Program)
local infixr:60 " ◆ " => Term.comp
variable {b : Base} {a : Alphabet} {w : Term}
variable (h : a.OrbitValid) (v : ∀ {m}, b.accept a m → Count ((identify h).run m))
local notation "U" => Program (tags a)
local notation "Q" => Cell (Program (tags a))
local notation "B" => Sequent.basis (Program (tags a))
local notation "F" => identify h
local notation "V" => tags_valid (semantic_valid h)
local notation "sem" => Finite.Implies (tags_valid h)
variable (s : Collects b a w (Finite.Implies (tags_valid h)))
variable (i : Invariant b a (Finite.Implies (tags_valid h)))
include v

namespace Image

omit v in
private theorem self (x : Q) : Reads h (send x) x := rfl

include s in
theorem collect {p q : Entry (tags a)} (d : Check b a w (b.accept a) p q) :
    Valid h (tuple (denial q).key (send (absurdQ U)).key) := by
  obtain ⟨x,e⟩ := Image.check h v d
  let m : Q := matchSet b a w x
  have r : Reads h q m := e
  exact (pair r.denial (self h (absurdQ U))).mpr
    (((Finite.model (tags_valid h)).existence_iff m).mp (s x))

include i in
theorem loop {p q t : Entry (tags a)} {z r f g : U}
    (d : RankFold.Product (b.accept a) (p.pull (B).tl) q t)
    (a₀ : Valid h (tuple p.key (q.pull (beginAt a z)).key))
    (a₁ : Valid h (tuple t.key (q.pull (forward a r)).key))
    (a₂ : Valid h (tuple t.key (send (Cell.eq (call a f) (call a g))).key)) :
    Valid h (tuple p.key (send (Cell.eq (b.observe a z r f) (b.observe a z r g))).key) := by
  have k := Unary.inputs V (Image.product h v d)
  have j : ((F).entry p).Good := k.1
  obtain ⟨x,l⟩ := read j
  obtain ⟨y,u⟩ := read k.2
  have m := Image.meet h v d (l.pull (B).tl) u
  exact (pair l (self h _)).mpr (i x y z r f g
    ((pair l (u.pull (beginAt a z))).mp a₀)
    ((pair m (u.pull (forward a r))).mp a₁)
    ((pair m (self h _)).mp a₂))

end Image

include s i

theorem decode {x : Program (tags a)} (d : Proof b a w (b.accept a) x) :
    Image.Valid h x := by
  let f := identify h
  have c := (LocalData.models (semantic_valid h)).closed V
  change Unary.Decodes (Finite.Implies V) (f.run x)
  induction d with
  | refl p e =>
    rw [f.pair,f.key]
    exact c.refl _ ((RankFold.marked_iff (semantic_computes h) V _).mp (mapMarked f v e))
  | trans _ _ l r =>
    rw [f.pair] at l r ⊢
    exact c.trans l r
  | pull _ y l =>
    simp only [f.pair,f.key,f.pull] at l ⊢
    exact c.pull l _
  | left e =>
    rw [f.pair,f.key,f.key]
    exact c.left (Image.product h v e)
  | right e =>
    rw [f.pair,f.key,f.key]
    exact c.right (Image.product h v e)
  | pair e _ _ l r =>
    simp only [f.pair,f.key] at l r ⊢
    exact c.pair (Image.product h v e) l r
  | intro e _ l =>
    have t := Image.product h v e
    rw [f.pull,f.tl,f.demand] at t
    rw [f.pair,f.key,f.key,f.send,f.absurd] at l
    rw [f.pair,f.key,f.succKey]
    exact c.intro t l
  | elim e _ l =>
    have t := Image.product h v e
    rw [f.pull,f.tl,f.demand] at t
    rw [f.pair,f.key,f.succKey] at l
    rw [f.pair,f.key,f.key,f.send,f.absurd]
    exact c.elim t l
  | equation y =>
    rw [f.pairKey,f.negative,f.negative]
    exact c.equation (f.run y)
  | identity =>
    have r : f.run (B).i = (Sequent.basis (Program (tags (semantic a)))).i := f.code .identity
    rw [f.pairKey,f.negative,f.absurd,f.eqCell,r]
    exact c.identity
  | replace e =>
    have t := Image.product h v e
    let T := Program (tags (semantic a))
    have g : f.cell (Cell.eq (Sequent.fst U) (Sequent.snd U)) =
        Cell.eq (Sequent.fst T) (Sequent.snd T) :=
      f.raw (Raw.eq (first ◆ first) (second ◆ first))
    have j : f.run (keep (Sequent.fst U)) = keep (Sequent.fst T) :=
      f.code (push (first ◆ first) second)
    have k : f.run (keep (Sequent.snd U)) = keep (Sequent.snd T) :=
      f.code (push (second ◆ first) second)
    rw [f.send,g,f.pull,k] at t
    rw [f.pair,f.key,f.key,f.pull,j]
    exact c.replace t
  | collect e => exact Image.collect h v s e
  | loop e _ _ _ l r m => exact Image.loop h v i e l r m

theorem sound {p q : Cell (Program (tags a))} (d : Derives b a w p q) : sem p q :=
  (Image.pair (Image.self h p) (Image.self h q)).mp (decode h v s i d)

end Hstar.Observation.Completion.Reflection.Loop
