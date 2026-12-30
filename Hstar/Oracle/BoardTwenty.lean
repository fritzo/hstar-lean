module

public import Hstar.Oracle.BoardTable
public import Hstar.Oracle.BoardExistence
public import Hstar.Oracle.FiniteSpine
import Hstar.Oracle.BoardCompile

/-! # Twenty Horn clauses using only two binary relations

The sixteen proof clauses below use the four clauses of Align.
All compound conditions abbreviate positive premises.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Table
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "G" => guardCell a
local notation "D" => send (guardCell a)
local notation "T" => Entry.key (send (trivialQ (Program a)))
local notation "F" => Entry.key (send (absurdQ (Program a)))

inductive Proof : U → U → Prop where
  | refl (p : Entry a) : Marked p.index → Proof p.key p.key
  | trans {x y z} : Proof x y → Proof y z → Proof x z
  | pull {p q : Entry a} : Marked p.index → Marked q.index → Proof p.key q.key → ∀ x,
      Proof (p.pull x).key (q.pull x).key
  | left {p q v : Entry a} : Marked p.index → Marked q.index → Product p q v → Proof v.key p.key
  | right {p q v : Entry a} : Marked p.index → Marked q.index → Product p q v → Proof v.key q.key
  | pair {p q t v : Entry a} : Marked p.index → Marked q.index → Marked t.index → Product q t v →
      Proof p.key q.key → Proof p.key t.key → Proof p.key v.key
  | intro {p v : Entry a} {n x} : Marked p.index → Marked n → Product (p.pull (B).tl) (demand n x) v →
      Proof v.key F → Proof p.key (succKey n x)
  | elim {p v : Entry a} {n x} : Marked p.index → Marked n → Product (p.pull (B).tl) (demand n x) v →
      Proof p.key (succKey n x) → Proof v.key F
  | equation (x : U) : Proof (atZero x).neg.neg.key (atZero x).key
  | identity {p : Entry a} : Marked p.index → ∀ x, Proof p.key (send (Cell.eq x x)).key
  | replace {p v : Entry a} : Marked p.index →
      Product (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Proof v.key (p.pull (keep (Sequent.fst U))).key
  | seed : Proof T ((D).pull (B).zeroT).key
  | next : Proof (D).key ((D).pull (B).inr).key
  | cases {p q v w : Entry a} : Marked p.index → Marked q.index →
      Product ((D).pull (B).hd) (p.pull (B).tl) v → All D q w →
      Proof p.key (q.pull (Sequent.start U)).key →
      Proof v.key (q.pull (advance U)).key → Proof p.key w.key
  | total : Proof (send (Sequent.step G (code a a.prev))).key
      (send (bound G (Sequent.test (B).i))).key
  | collect {q v : Entry a} : Marked q.index → Check D q v → Proof (denial v).key F

theorem decode (h : a.Valid) {x y : U} (d : Proof x y) : FixedHead x y := by
  induction d with
  | refl p g => exact .refl p ((marked_iff h _).mp g)
  | trans _ _ i j => exact .trans i j
  | pull p q _ z i => exact .pull ((marked_iff h _).mp p) ((marked_iff h _).mp q) i z
  | left p q c =>
    exact .left ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((product_iff h _ _ _).mp c)
  | right p q c =>
    exact .right ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((product_iff h _ _ _).mp c)
  | pair p q t c _ _ i j =>
    exact .pair ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((marked_iff h _).mp t)
      ((product_iff h _ _ _).mp c) i j
  | intro p q c _ i =>
    exact .intro ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((product_iff h _ _ _).mp c) i
  | elim p q c _ i =>
    exact .elim ((marked_iff h _).mp p) ((marked_iff h _).mp q) ((product_iff h _ _ _).mp c) i
  | equation z => exact .equation z
  | identity p x => exact .identity ((marked_iff h _).mp p) x
  | replace p c => exact .replace ((marked_iff h _).mp p) ((product_iff h _ _ _).mp c)
  | seed => exact .seed
  | next => exact .next
  | cases p q c b _ _ i j =>
    exact .cases ((marked_iff h _).mp p) ((marked_iff h _).mp q)
      ((product_iff h _ _ _).mp c) ((all_iff h _ _ _).mp b) i j
  | total => exact .given (.initial .total)
  | collect q c => exact .given (.collect ((marked_iff h _).mp q) ((check_iff h _ _ _).mp c))

theorem encode (h : a.Valid) {x y : U} (d : FixedHead x y) : Proof x y := by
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
  | given b =>
    cases b with
    | initial b => cases b; exact .total
    | collect q c => exact .collect ((marked_iff h _).mpr q) ((check_iff h _ _ _).mpr c)
  | collect _ _ e _ _ => exact False.elim e

theorem proof_iff (h : a.Valid) (x y : U) : Proof x y ↔ Infer x y :=
  (show Proof x y ↔ FixedHead x y from ⟨decode h,encode h⟩).trans (fixed_iff h _ _)

open Power (Ctx Pred)

theorem full (h : a.Valid) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Proof (send (context (guardCell a) Γ)).key (send (output a p)).key :=
  (proof_iff h _ _).mpr (Board.full a d)

theorem sound (h : a.Valid) {x y : U} (d : Proof x y) : View (Proves a) x y :=
  fixed_read h (decode h d)

end Hstar.Observation.Completion.Reflection.Board.Table
