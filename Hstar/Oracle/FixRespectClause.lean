module

public import Hstar.Oracle.FixRespect
public import Hstar.Oracle.RankFoldPrograms
public import Hstar.Oracle.SeededClauses
public import Hstar.Oracle.UnaryTheory
import Hstar.Oracle.RankFoldIndex

/-! # One unary Horn clause at a fixed guard rank

The four variables supply the body of the guard, the two argument
programs and the recursion body. All ranks are known in advance.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent Formal
open Seeded.Clauses (key dot sub eqn deny neg pull bin put)
open UnaryHorn (Clause)
open Reflection.Finite (Alphabet Program code)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app

def clause (n : ℕ) : Clause Unit :=
  let p := (c (RankFold.label n),v 0)
  let call (x : Expr ℕ) := sub (c second) (dot x (c first))
  let q := neg (eqn (call (v 1)) (call (v 2)))
  let t := (c (RankFold.label (max n 1)),bin (c (Merge.merge n 1)) (pull p (c first)).2 q.2)
  let a := deny t
  let y := c .leastFixedPoint ▹ v 3
  ⟨[.fact () (put (key a) (key (pull a (v 3))))],(),
    put (key p) (key (eqn (dot y (v 1)) (dot y (v 2))))⟩

variable {a : Alphabet} (h : Unit → Program a → Prop)
local notation "U" => Program a

def sequent (p q : Cell U) := h () (Board.Unary.key p q)

private theorem step (n : ℕ) (σ : ℕ → U) :
    (clause n).Step h σ ↔
      let p : Cell U := ⟨n,σ 0⟩
      let t := respects p (σ 1) (σ 2)
      let u := Finite.ap (code a .leastFixedPoint) (σ 3)
      sequent h t (t.pull (σ 3)) →
        sequent h p (Cell.eq (Finite.dot u (σ 1)) (Finite.dot u (σ 2))) := by
  let i := code a (RankFold.label n)
  let j := code a (RankFold.label (max n 1))
  let test (k l : U) :=
    let p : Cell U := ⟨n,σ 0⟩
    let t := respects p (σ 1) (σ 2)
    let z := Board.mark l
    let entry : Board.Entry a := ⟨z,t.body⟩
    let u := Finite.ap (code a .leastFixedPoint) (σ 3)
    h () (Board.tuple entry.key (entry.pull (σ 3)).key) →
      h () (Board.tuple (Board.tuple k (σ 0))
        (Board.send (Cell.eq (Finite.dot u (σ 1)) (Finite.dot u (σ 2)))).key)
  change test i j ↔ test (Board.stage a n) (Board.stage a (max n 1))
  unfold i j
  rw [RankFold.label_eq,RankFold.label_eq]

theorem clause_iff (n : ℕ) :
    (∀ σ, (clause n).Step h σ) ↔ AtRank (sequent h) (code a .leastFixedPoint) n := by
  simp only [step]
  constructor
  · intro d x u w b
    exact d (fun i => [x,u,w,b][i]?.getD x)
  exact fun d σ => d (σ 0) (σ 1) (σ 2) (σ 3)

end Hstar.Observation.Completion.Reflection.FixRespect
