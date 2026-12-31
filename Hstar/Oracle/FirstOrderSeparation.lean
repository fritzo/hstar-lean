module

public import Hstar.Oracle.ProgramOrderTheory

/-! # The separation rule as an internal first-order sentence -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Collection
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP
variable {f g p x y z : A}
open Sequent Shallow
open Delta (Plain)
local notation "B" => basis Plain
local notation "hd" => Basis.hd B
local notation "tl" => Basis.tl B
local notation "dot" => Basis.dot B

def see (t x : Exp n) := Exp.ap (.post .b t) (.post E x)
def apart : Form 0 :=
  .all (.all (.all (.imp
    (.meet (.eq (see (.var 0) (.var 1)) (see (.var 0) (.var 2))) (.neg (.eq (.var 1) (.var 2))))
    (.eq (.ap (.var 0) (.lit TOP)) (.ap (.var 0) (.lit BOT))))))

def Separates (o : Ops A) := ∀ x y t, product o t (o.post E x) = product o t (o.post E y) →
  x ≠ y → o.ap t (o.const TOP) = o.ap t (o.const BOT)

theorem apart_iff : apart.true o ↔ Separates o := by
  simp only [apart,Form.true,Form.holds_imp,Form.holds,and_imp]
  exact ⟨fun k x y t => k y x t,fun k y x t => k x y t⟩

private theorem apply_separation (d : core b ⊆ s) (x y t : Plain) :
    relation s ((Cell.eq (Orthogonal.looking t x) (Orthogonal.looking t y)).meet
      (Cell.eq x y).neg)
      (Cell.eq ((B).sub t ((B).ap (B).k (B).top)) ((B).sub t ((B).ap (B).k (B).bot))) := by
  have a : relation s Orthogonal.premise Orthogonal.conclusion := by
    rw [relation,Flat.entail,Orthogonal.premise,Orthogonal.conclusion,Flat.erase_meet,Flat.erase_neg]
    erw [Flat.erase_eq (U := Delta.Program),Flat.erase_eq (U := Delta.Program),
      Flat.erase_eq (U := Delta.Program)]
    exact (reads d).apart
  have k := (reads d).logic.pull a ((B).push t ((B).push x y))
  simp only [Orthogonal.premise,Orthogonal.conclusion,Orthogonal.looking,Cell.meet_pull,neg_pull,
    Cell.eq_pull,Basis.bin,(B).assoc,(B).hd_push,(B).tl_push,(B).distribute,(B).constant] at k
  erw [(B).assoc (Delta.code .b),(B).hd_push] at k
  exact k

theorem separation_proof (d : core b ⊆ s) : Proves s (claim apart) := by
  have c := (reads d).logic
  apply (claim_read d _).mpr
  apply c.generalizeAll
  rw [unit_pull]
  apply c.generalizeAll
  rw [unit_pull]
  apply c.generalizeAll
  rw [unit_pull]
  exact c.introArrow (c.trans (c.right _ _)
    (apply_separation d (dot hd tl) (dot (dot hd tl) tl) hd))

end Collection
end Hstar.Observation.Completion.Reflection.FirstOrder
