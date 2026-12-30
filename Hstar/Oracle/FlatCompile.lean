module

public import Hstar.Oracle.FlatCollect
public import Hstar.Oracle.FlatCallback
import Hstar.Oracle.FixRespectStream
import Hstar.Oracle.FixRespectCompare
import Hstar.Oracle.GuardedTranslation
public import Hstar.Oracle.FixRespectFlat
public import Hstar.Oracle.FlatSorts

/-! # Compiling source deductions with no levels in the target
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "V" => Bare (Syntax a)
local notation "T" => term a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "Q" => Cell (Bare (Syntax a))
local notation "Y" => T Term.leastFixedPoint

def data (a : Alphabet) := (basis (Syntax a)).atom (term a (Loop.stream a).observer)
    (term a (.app .c .identity))
def member (a : Alphabet) (op : Term) :=
  let b := basis (Syntax a)
  let x := b.dot b.hd b.tl
  b.atom (b.bin (term a op) b.hd x) x

/-- The two mathematical principles remaining after the twelve logical clauses. -/
structure Theory (a : Alphabet) (op : Term) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : Collect r (data a) (member a op)
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

namespace Theory
open FixRespect
variable {r : Syntax a → Syntax a → Prop} {op : Term} (c : Theory a op r)
include c

omit c in
theorem comprehension_of (l : Steps r) (k : Collect r (data a) (member a op)) (q : Q) : Covers (entail r) ((sorts a op).matchesOn q) := by
  refine covers («U» := U) l (d := (sorts a op).data)
    (m := (sorts a op).holds hd) ?_ q
  change Collect r (erase (Cell.eq («U» := V) _ _)) (erase (Cell.eq («U» := V) _ _))
  erw [erase_eq («U» := U),erase_eq («U» := U)]
  exact k

omit c in
theorem names_of (l : Steps r) (k : Collect r (data a) (member a op)) (q : Q) : Covers (entail r) ((sorts a op).names q) := by
  intro p h
  apply comprehension_of l k q p
  rw [Sorts.names,Cell.meet_pull] at h
  have t : ((sorts a op).sets.pull hd).pull (repack V) = trivialQ V := by
    change ((trivialQ V).pull _).pull _ = _
    rw [unit_pull,unit_pull]
  erw [t] at h
  exact l.logic.trans (l.logic.pair (l.logic.truth _) (l.logic.refl _)) h

theorem comprehension (q : Q) : Covers (entail r) ((sorts a op).matchesOn q) :=
  comprehension_of c.toSteps c.sets q

theorem names (q : Q) : Covers (entail r) ((sorts a op).names q) :=
  names_of c.toSteps c.sets q

omit c in
theorem compare_pair (l : Steps r) (fixed : ∀ (p : Q) (b : U),
    let s := respects p (fst V) (Sequent.snd V)
    entail r s (s.pull b) →
      entail r p (Cell.eq (comp ((B).ap Y b) (fst V)) (comp ((B).ap Y b) (Sequent.snd V)))) (e : Loop.Reduction a) :
    Loop.Compares (entail r) (callback e).tape := by
  intro p q u v z s d
  have h := @FixRespect.compare_pair V _ _ l.logic p q Y (T a.z) (T a.s) u v
    (body (a := a) (T a.z) (T a.s)) (update (a := a) (T a.s)) (T (rotate a.k))
    (fixed _ _) (update_eq (a := a) e.beta (T a.s)) (body_eq (a := a) e.beta (T a.z) (T a.s))
    z s d
  have l : T (Loop.tape a) = (B).ap Y (body (a := a) (T a.z) (T a.s)) :=
    reader_eq (a := a) e.beta (T a.z) (T a.s)
  change entail r p (Cell.eq (comp (T (Loop.tape a)) u) (comp (T (Loop.tape a)) v))
  erw [l]
  exact h

omit c in
theorem compare_of (l : Rules r) (fixed : FixRespect.Plain B r Y) (e : Loop.Reduction a) :
    Loop.Compares (entail r) (callback e).tape :=
  compare_pair l.toSteps (fun p b => plain_rule fixed p (fst V) (Sequent.snd V) b) e

theorem comparison (e : Loop.Reduction a) :
    Loop.Compares (entail r) (callback e).tape :=
  compare_of c.toRules c.fixed e

omit c in
theorem compile_of (e : Loop.Reduction a) (l : Steps r)
    (k : Collect r (data a) (member a op)) (w : Loop.Compares (entail r) (callback e).tape)
    {Γ : Power.Ctx} {p : Power.Pred Γ}
    (u : Power.Deriv .full p) :
    entail r ((sorts a op).env Γ) ((sorts a op).lang.translate p) :=
  Guarded.Iteration.sorted (s := sorts a op) l.logic ((callback e).growth l.logic)
    ((callback e).reads l.logic) ((callback e).equation l.logic w
      ((B).bin (T op) hd (comp (B).i tl)) (comp (B).i tl))
    (names_of l k) u

theorem compile (e : Loop.Reduction a) {Γ : Power.Ctx} {p : Power.Pred Γ}
    (u : Power.Deriv .full p) :
    entail r ((sorts a op).env Γ) ((sorts a op).lang.translate p) :=
  compile_of e c.toSteps c.sets (c.comparison e) u
end Theory

end Flat

end Hstar.Observation.Completion.Reflection
