module

public import Hstar.Oracle.UnaryTheory

/-! # Closure of an arbitrary set of program facts under the unary calculus
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "F" => Entry.key (send (absurdQ (Program a)))
local notation "I" => Shallow.Basis.i (Sequent.basis (Program a))
local notation "P" => tuple (a := a)

variable {n : ℕ} {t : Theory a n}

/-- The common twelve rules can be used with other sources of facts. -/
structure Closed (t : Theory a n) (holds : U → Prop) : Prop where
  refl (p : Entry a) : Marked P p.index → holds (tuple p.key p.key)
  trans {x y z} : holds (tuple x y) → holds (tuple y z) → holds (tuple x z)
  pull {p q : Entry a} : holds (tuple p.key q.key) → ∀ x,
      holds (tuple (p.pull x).key (q.pull x).key)
  left {p q v : Entry a} : Product P p q v → holds (tuple v.key p.key)
  right {p q v : Entry a} : Product P p q v → holds (tuple v.key q.key)
  pair {p q t' v : Entry a} : Product P q t' v →
      holds (tuple p.key q.key) → holds (tuple p.key t'.key) → holds (tuple p.key v.key)
  intro {p v : Entry a} {m x} : Product P (p.pull (B).tl) (demand m x) v →
      holds (tuple v.key F) → holds (tuple p.key (succKey m x))
  elim {p v : Entry a} {m x} : Product P (p.pull (B).tl) (demand m x) v →
      holds (tuple p.key (succKey m x)) → holds (tuple v.key F)
  equation (x : U) : holds (key (Cell.neg (Cell.neg ⟨0,x⟩)) ⟨0,x⟩)
  identity : holds (key (absurdQ U).neg (Cell.eq I I))
  replace {p v : Entry a} :
      Product P (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      holds (tuple v.key (p.pull (keep (Sequent.fst U))).key)
  collect {q v : Entry a} : Check P (send t.guard) q v → holds (tuple (denial v).key F)
  given (i : Fin n) : holds (key (t.facts i).1 (t.facts i).2)

theorem Closed.contains {holds : U → Prop} (c : Closed t holds) {x : U} (d : Proved t x) :
    holds x := by
  induction d with
  | refl p g => exact c.refl p g
  | trans _ _ i j => exact c.trans i j
  | @pull p q _ y i => exact c.pull (p := p) (q := q) i y
  | left u => exact c.left u
  | right u => exact c.right u
  | @pair p _ _ _ u _ _ i j => exact c.pair (p := p) u i j
  | intro u _ i => exact c.intro u i
  | elim u _ i => exact c.elim u i
  | equation x => exact c.equation x
  | identity => exact c.identity
  | replace u => exact c.replace u
  | collect u => exact c.collect u
  | given i => exact c.given i

theorem proved_closed (t : Theory a n) : Closed t (Proved t) where
  refl := Proved.refl
  trans := Proved.trans
  pull := Proved.pull
  left := Proved.left
  right := Proved.right
  pair := Proved.pair
  intro := Proved.intro
  elim := Proved.elim
  equation := Proved.equation
  identity := Proved.identity
  replace := Proved.replace
  collect := Proved.collect
  given := Proved.given

end Board.Unary

end Hstar.Observation.Completion.Reflection
