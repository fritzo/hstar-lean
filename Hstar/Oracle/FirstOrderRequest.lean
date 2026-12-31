module

public import Hstar.Oracle.FirstOrderMeaning

/-! # Recovering the full first-order annihilator scheme from the program core -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
open Sequent
open Delta (Plain)
local notation "BOT" => Term.bottom
variable {m : ℕ}

def Exp.rename (j : Fin n → Fin m) : Exp n → Exp m
  | .var i => .var (j i)
  | .lit t => .lit t
  | .post t x => .post t (x.rename j)
  | .ap x y => .ap (x.rename j) (y.rename j)

theorem Exp.run_rename (j : Fin n → Fin m) (x : Exp n) (v : Fin m → A) :
    (x.rename j).run o v = x.run o (v ∘ j) := by
  induction x <;> simp_all only [rename,run,Function.comp_apply]

def under (j : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (j i).succ)

def Form.rename {n m : ℕ} (j : Fin n → Fin m) : Form n → Form m
  | .eq x y => .eq (x.rename j) (y.rename j)
  | .meet p q => .meet (p.rename j) (q.rename j)
  | .neg p => .neg (p.rename j)
  | .all p => .all (p.rename (under j))

theorem Form.holds_rename (j : Fin n → Fin m) (p : Form n) (v : Fin m → A) :
    (p.rename j).holds o v ↔ p.holds o (v ∘ j) := by
  induction p generalizing m with
  | eq => simp only [rename,holds,Exp.run_rename]
  | meet _ _ l r => simp only [rename,holds,l,r]
  | neg _ i => simp only [rename,holds,i]
  | all _ i =>
    rw [rename,holds,holds]
    apply forall_congr'
    intro x
    rw [i,show (Fin.cases x v) ∘ under j = Fin.cases x (v ∘ j) by
      funext a; cases a using Fin.cases <;> rfl]

theorem Form.read_rename (j : Fin n → Fin m) (p : Form n) (v : Fin m → Plain) :
    (p.rename j).read lit v = p.read lit (v ∘ j) := by
  induction p generalizing m with
  | eq => simp only [rename,read,Exp.run_rename]
  | meet _ _ l r => simp only [rename,read,l,r]
  | neg _ i => simp only [rename,read,i]
  | all _ i =>
    rw [rename,read,read,i]
    congr 2
    funext a; cases a using Fin.cases <;> rfl

def Form.closeAll : {n : ℕ} → Form n → Form 0
  | 0, p => p
  | _ + 1, p => p.all.closeAll

theorem Form.close_iff (p : Form n) : p.closeAll.true o ↔ ∀ v, p.holds o v := by
  induction n with
  | zero =>
    exact ⟨fun h v => by rw [show v = Fin.elim0 by funext i; exact i.elim0]; exact h,
      fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [closeAll,ih]
    constructor
    · intro h v
      have e : Fin.cases (v 0) (fun i => v i.succ) = v := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← e]; exact h _ _
    exact fun h v x => h _

theorem close_proof (d : core b ⊆ s) (p : Form n)
    (h : ∀ v, relation s (trivialQ Plain) (p.read lit v)) :
    Proves s (claim p.closeAll) := by
  induction n with
  | zero => exact (claim_read d _).mpr (h _)
  | succ n ih =>
    apply ih p.all
    intro v
    apply (reads d).logic.generalizeAll
    rw [unit_pull]
    exact h _

namespace Collection
local notation "B" => basis Plain
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B

def insertTwo : Fin (n + 1) → Fin (n + 3) := under fun i => i.succ.succ
def row : Form (n + 2) := .eq (.ap (.var 1) (.var 0)) (.lit BOT)
def request (q : Form (n + 1)) : Form n :=
  .ex (.all (.iff row (.all (.imp (q.rename insertTwo) row))))

theorem meaning (q : Form (n + 1)) (v : Fin n → A) :
    (request q).holds o v ↔ ∃ p, ∀ f, o.ap p f = o.const BOT ↔
      ∀ x, q.holds o (Fin.cases x v) → o.ap f x = o.const BOT := by
  simp only [request,Form.holds_ex,Form.holds_iff,Form.holds_imp,row,Form.holds,
    Form.holds_rename]
  have e (p f x : A) : Fin.cases x (Fin.cases f (Fin.cases p v)) ∘ insertTwo =
      Fin.cases x v := by funext i; cases i using Fin.cases <;> rfl
  simp only [e]; rfl

theorem skip (v : Fin n → Plain) :
    (extend (extend (extend v))) ∘ insertTwo =
      (fun i => (B).dot (extend v i) (Annihil.skip Plain)) := by
  funext i
  cases i using Fin.cases with
  | zero => exact ((B).fst _ _).symm
  | succ i =>
    change (B).dot ((B).dot ((B).dot (v i) tl) tl) tl =
      (B).dot ((B).dot (v i) tl) (Annihil.skip Plain)
    simp only [Annihil.skip,Shallow.Basis.lift,(B).assoc,(B).tl_push]

theorem read (q : Form (n + 1)) (v : Fin n → Plain) :
    (request q).read lit v = existsArg (Annihil.names (q.read lit (extend v))) := by
  simp only [request,Form.ex,Form.iff,Form.imp,Form.read,Form.read_rename,skip,← Form.pull]
  rfl

theorem proof (d : core b ⊆ s) (q : Form (n + 1)) :
    Proves s (claim (request q).closeAll) := by
  apply close_proof d
  intro v
  rw [read]
  exact (covers_iff (reads d).logic.toCore _).mp (Flat.Annihilator.envelope (reads d) _)

end Collection
end Hstar.Observation.Completion.Reflection.FirstOrder
