module

public import Hstar.Oracle.UnaryZeros
import Hstar.Oracle.BoardCompile

/-! # Storing theorems without the truth antecedent

Each of the six clauses uses only unary predicates on programs.
The new conclusions are admissible in the unary core.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "D" => send (guardCell a)
local notation "T" => Entry.key (send (trivialQ (Program a)))
local notation "F" => Entry.key (send (absurdQ (Program a)))
variable (put : Program a → Program a → Program a)

inductive Known : U → Prop where
  | initial {x} : Judgment put (put T x) → Known x
  | apply {x y} : Known x → Judgment put (put x y) → Known y
  | identity (x : U) : Known (send (Cell.eq x x)).key
  | pull {p : Entry a} : Marked put p.index → Known p.key → ∀ x, Known (p.pull x).key
  | pair {p q v : Entry a} : Marked put p.index → Marked put q.index → Product put p q v →
      Known p.key → Known q.key → Known v.key
  | collect {q v : Entry a} : Marked put q.index → Check put D q v → Known (denial v).neg.key

variable {put} (h : Faithful put) (v : a.Valid)
include h v

theorem Known.readback {x : U} (d : Known put x) : Infer T x := by
  have t := good (trivialQ (Program a))
  induction d with
  | initial b => exact (fact_iff h v _ _).mp b
  | apply _ b i => exact .trans i ((fact_iff h v _ _).mp b)
  | identity x => exact .identity t x
  | pull m _ x i =>
    have p := (Table.marked_iff v _).mp ((marked_iff h _).mp m)
    have k := WithAgreement.pull t p i x
    rw [send_pull,unit_pull] at k
    exact k
  | pair p q c _ _ i j =>
    exact .pair t ((Table.marked_iff v _).mp ((marked_iff h _).mp p))
      ((Table.marked_iff v _).mp ((marked_iff h _).mp q))
      ((Table.product_iff v _ _ _).mp ((product_iff h _ _ _).mp c)) i j
  | @collect q z m b =>
    have k : Table.Proof (denial z).key F :=
      .collect ((marked_iff h _).mp m) ((check_iff h _ _ _).mp b)
    have g := (Table.marked_iff v _).mp ((marked_iff h _).mp m)
    obtain ⟨u,rfl⟩ := Entry.read g
    have e := (Table.check_iff v _ _ _).mp ((check_iff h _ _ _).mp b)
    obtain rfl := (agree_iff v _ _ _).mp e
    rw [denial_eq] at k ⊢
    have f := (Table.sound v k).read v
    rw [send_neg]
    apply Board.compile
    let c := Sequent.rules (code a a.prev) (guardCell a)
    exact (c.negation _ _).mpr (c.trans (c.right _ _) f)

theorem known_iff (x : U) : Known put x ↔ Judgment put (put T x) :=
  ⟨fun d => (fact_iff h v _ _).mpr (d.readback h v),Known.initial⟩

omit h v in
theorem ordered_pair : Faithful (pairKey (a := ordered)) := by
  have l (x y : Program ordered) : ap (code ordered Formal.first) (pairKey x y) = x :=
    Quotient.inductionOn₂ x y fun u w =>
      (code_eq _ _ _).mpr (.extra (Transport.old (Additional.fst u w)))
  have r (x y : Program ordered) : ap (code ordered Formal.second) (pairKey x y) = y :=
    Quotient.inductionOn₂ x y fun u w =>
      (code_eq _ _ _).mpr (.extra (Transport.old (Additional.snd u w)))
  intro x y u w e
  exact ⟨(l x y).symm.trans ((congrArg _ e).trans (l u w)),
    (r x y).symm.trans ((congrArg _ e).trans (r u w))⟩

omit h v in
theorem paired_zeros {f g : Term} (d : Finite.Below ordered g (Term.div.comp f)) :
    Judgment pairKey (pairKey (address ordered (zeroTest f)) (address ordered (zeroTest g))) :=
  (fact_iff ordered_pair ordered_valid _ _).mpr
    ((fact_iff (faithful _) ordered_valid _ _).mp (zeros d))

end Hstar.Observation.Completion.Reflection.Board.Unary
