module

public import Hstar.Oracle.UnaryGrid
public import Hstar.Oracle.BoardTwenty

/-! # Two unary predicates for full second-order arithmetic

The four Grid rules check rank operations. The sixteen Judgment rules
check entailments. Each occurrence of put expands into a program.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "G" => guardCell a
local notation "D" => send (guardCell a)
local notation "T" => Entry.key (send (trivialQ (Program a)))
local notation "F" => Entry.key (send (absurdQ (Program a)))

variable (put : Program a → Program a → Program a)

inductive Judgment : U → Prop where
  | refl (p : Entry a) : Marked put p.index → Judgment (put p.key p.key)
  | trans {x y z} : Judgment (put x y) → Judgment (put y z) → Judgment (put x z)
  | pull {p q : Entry a} : Marked put p.index → Marked put q.index →
      Judgment (put p.key q.key) → ∀ x,
      Judgment (put (p.pull x).key (q.pull x).key)
  | left {p q v : Entry a} : Marked put p.index → Marked put q.index →
      Product put p q v →
      Judgment (put v.key p.key)
  | right {p q v : Entry a} : Marked put p.index → Marked put q.index →
      Product put p q v →
      Judgment (put v.key q.key)
  | pair {p q t v : Entry a} : Marked put p.index → Marked put q.index → Marked put t.index →
      Product put q t v →
      Judgment (put p.key q.key) → Judgment (put p.key t.key) → Judgment (put p.key v.key)
  | intro {p v : Entry a} {n x} : Marked put p.index → Marked put n →
      Product put (p.pull (B).tl) (demand n x) v →
      Judgment (put v.key F) → Judgment (put p.key (succKey n x))
  | elim {p v : Entry a} {n x} : Marked put p.index → Marked put n →
      Product put (p.pull (B).tl) (demand n x) v →
      Judgment (put p.key (succKey n x)) → Judgment (put v.key F)
  | equation (x : U) : Judgment (put (atZero x).neg.neg.key (atZero x).key)
  | identity {p : Entry a} : Marked put p.index → ∀ x, Judgment (put p.key (send (Cell.eq x x)).key)
  | replace {p v : Entry a} : Marked put p.index →
      Product put (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Judgment (put v.key (p.pull (keep (Sequent.fst U))).key)
  | seed : Judgment (put T ((D).pull (B).zeroT).key)
  | next : Judgment (put (D).key ((D).pull (B).inr).key)
  | cases {p q v w : Entry a} : Marked put p.index → Marked put q.index →
      Product put ((D).pull (B).hd) (p.pull (B).tl) v → All put D q w →
      Judgment (put p.key (q.pull (Sequent.start U)).key) →
      Judgment (put v.key (q.pull (advance U)).key) → Judgment (put p.key w.key)
  | total : Judgment (put (send (Sequent.step G (code a a.prev))).key
      (send (bound G (Sequent.test (B).i))).key)
  | collect {q v : Entry a} : Marked put q.index → Check put D q v → Judgment (put (denial v).key F)

variable {put} (h : Faithful put)
include h

theorem pack {x y : U} (d : Table.Proof x y) : Judgment put (put x y) := by
  induction d with
  | refl p g => exact .refl p ((marked_iff h _).mpr g)
  | trans _ _ i j => exact .trans i j
  | pull p q _ z i => exact .pull ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) i z
  | left p q c =>
    exact .left ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) ((product_iff h _ _ _).mpr c)
  | right p q c =>
    exact .right ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) ((product_iff h _ _ _).mpr c)
  | pair p q t c _ _ i j =>
    exact .pair ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) ((marked_iff h _).mpr t)
      ((product_iff h _ _ _).mpr c) i j
  | intro p q c _ i =>
    exact .intro ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) ((product_iff h _ _ _).mpr c) i
  | elim p q c _ i =>
    exact .elim ((marked_iff h _).mpr p) ((marked_iff h _).mpr q) ((product_iff h _ _ _).mpr c) i
  | equation z => exact .equation z
  | identity p x => exact .identity ((marked_iff h _).mpr p) x
  | replace p c => exact .replace ((marked_iff h _).mpr p) ((product_iff h _ _ _).mpr c)
  | seed => exact .seed
  | next => exact .next
  | cases p q c b _ _ i j =>
    exact .cases ((marked_iff h _).mpr p) ((marked_iff h _).mpr q)
      ((product_iff h _ _ _).mpr c) ((all_iff h _ _ _).mpr b) i j
  | total => exact .total
  | collect q c => exact .collect ((marked_iff h _).mpr q) ((check_iff h _ _ _).mpr c)

theorem Judgment.unpack {z : U} (d : Judgment put z) : Image put Table.Proof z := by
  induction d with
  | refl p g => exact image _ (.refl p ((marked_iff h _).mp g))
  | trans _ _ i j => exact image _ (.trans (read h i) (read h j))
  | pull p q _ z i =>
    exact image _ (.pull ((marked_iff h _).mp p) ((marked_iff h _).mp q) (read h i) z)
  | left p q c =>
    exact image _ (.left ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c))
  | right p q c =>
    exact image _ (.right ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c))
  | pair p q t c _ _ i j =>
    exact image _ (.pair ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((marked_iff h _).mp t)
      ((product_iff h _ _ _).mp c) (read h i) (read h j))
  | intro p q c _ i =>
    exact image _ (.intro ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c) (read h i))
  | elim p q c _ i =>
    exact image _ (.elim ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c) (read h i))
  | equation z => exact image _ (.equation z)
  | identity p x => exact image _ (.identity ((marked_iff h _).mp p) x)
  | replace p c => exact image _ (.replace ((marked_iff h _).mp p) ((product_iff h _ _ _).mp c))
  | seed => exact image _ .seed
  | next => exact image _ .next
  | cases p q c b _ _ i j =>
    exact image _ (.cases ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c) ((all_iff h _ _ _).mp b) (read h i) (read h j))
  | total => exact image _ .total
  | collect q c => exact image _ (.collect ((marked_iff h _).mp q) ((check_iff h _ _ _).mp c))

theorem fact_iff (v : a.Valid) (x y : U) : Judgment put (put x y) ↔ Infer x y :=
  (show Judgment put (put x y) ↔ Table.Proof x y from
    ⟨fun d => read h (d.unpack h),pack h⟩).trans (Table.proof_iff v x y)

open Power (Ctx Pred)

theorem full (v : a.Valid) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Judgment put (put (send (context G Γ)).key (send (output a p)).key) :=
  pack h (Table.full v d)

omit h in
theorem unary_full (v : a.Valid) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Judgment tuple (tuple (send (context G Γ)).key (send (output a p)).key) :=
  full (faithful a) v d

theorem consistent (v : a.Valid) : ¬ Judgment put (put T F) := by
  intro d
  exact Board.consistency v ((fact_iff h v _ _).mp d)

end Hstar.Observation.Completion.Reflection.Board.Unary
