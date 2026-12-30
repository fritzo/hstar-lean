module

public import Hstar.Oracle.UnaryClosure
public import Hstar.Oracle.UnaryHom
import Hstar.Oracle.UnaryHomEntries

/-! # Closing unary rules under arbitrary program identifications
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Board.Unary.Hom
open Reflection.Finite Sequent Spelling
open Formal (first second push)
local infixr:60 " ◆ " => Term.comp
variable {a b : Alphabet} (f : Hom a b)
local notation "B" => basis (Program a)
local notation "D" => basis (Program b)


theorem demand (m x : Program a) :
    f.entry (Board.demand m x) = Board.demand (f.run m) (f.run x) := by
  simp only [entry,Board.demand,f.sub,f.dot,f.hd,f.tl]

theorem succKey (m x : Program a) :
    f.run (Board.succKey m x) = Board.succKey (f.run m) (f.run x) := by
  simp only [Board.succKey,f.pair,f.mark]

theorem absurd : f.cell (absurdQ (Program a)) = absurdQ (Program b) := f.raw Raw.absurd

theorem negative (p : Cell (Program a)) :
    f.cell p.neg = (f.cell p).neg := by
  change Cell.mk _ (f.run (Finite.dot (Finite.code a .k) p.body)) = _
  rw [f.dot,f.code]
  rfl

theorem eqCell (x y : Program a) :
    f.cell (Cell.eq x y) = Cell.eq (f.run x) (f.run y) :=
  congrArg (Cell.mk 0) (f.pair x y)

/-- The target can already have learned facts and need only prove each
source fact. Transport requires no semantic validity hypothesis. -/
theorem closed {n m : ℕ} {s : Theory a n} {t : Theory b m} {r : Program b → Prop}
    (c : Closed t r) (g : f.cell s.guard = t.guard)
    (k : ∀ i, r (f.run (Unary.key (s.facts i).1 (s.facts i).2))) :
    Closed s (fun x => r (f.run x)) where
  refl p d := by
    rw [f.pair,f.key]
    exact c.refl _ (f.marked d)
  trans i j := by
    rw [f.pair] at i j ⊢
    exact c.trans i j
  pull {p q} i x := by
    simp only [f.pair,f.key,f.pull] at i ⊢
    exact c.pull i _
  left u := by
    rw [f.pair,f.key,f.key]
    exact c.left (f.product u)
  right u := by
    rw [f.pair,f.key,f.key]
    exact c.right (f.product u)
  pair u i j := by
    simp only [f.pair,f.key] at i j ⊢
    exact c.pair (f.product u) i j
  intro u i := by
    have y := f.product u
    rw [f.pull,f.tl,f.demand] at y
    rw [f.pair,f.key,f.key,f.send,f.absurd] at i
    rw [f.pair,f.key,f.succKey]
    exact c.intro y i
  elim u i := by
    have y := f.product u
    rw [f.pull,f.tl,f.demand] at y
    rw [f.pair,f.key,f.succKey] at i
    rw [f.pair,f.key,f.key,f.send,f.absurd]
    exact c.elim y i
  equation x := by
    rw [f.pairKey,f.negative,f.negative]
    exact c.equation (f.run x)
  identity := by
    rw [f.pairKey,f.negative,f.absurd,f.eqCell,show f.run (B).i = (D).i from f.code .identity]
    exact c.identity
  replace u := by
    have y := f.product u
    have e : f.cell (Cell.eq (Sequent.fst (Program a)) (Sequent.snd (Program a))) =
        Cell.eq (Sequent.fst (Program b)) (Sequent.snd (Program b)) :=
      f.raw (Raw.eq (first ◆ first) (second ◆ first))
    have i : f.run (keep (Sequent.fst (Program a))) = keep (Sequent.fst (Program b)) :=
      f.code (push (first ◆ first) second)
    have j : f.run (keep (Sequent.snd (Program a))) = keep (Sequent.snd (Program b)) :=
      f.code (push (second ◆ first) second)
    rw [f.send,e,f.pull,j] at y
    rw [f.pair,f.key,f.key,f.pull,i]
    exact c.replace y
  collect u := by
    have y := f.check u
    rw [f.send,g] at y
    rw [f.pair,f.key,f.key,f.denial,f.send,f.absurd]
    exact c.collect y
  given := k

end Board.Unary.Hom

end Hstar.Observation.Completion.Reflection
