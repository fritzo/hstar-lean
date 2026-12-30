module

public import Hstar.Oracle.SequentTerms
public import Hstar.Oracle.BoardRules
import Hstar.Oracle.BoardCompile
import Hstar.Oracle.FiniteAdequacy

/-! # Executable translation of source formulas into binary facts
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Spelling
open Shallow Sequent
open Reflection.Finite (Alphabet Program code)
open Formal (pointwise first second push)
open Power (Base Ctx Pred)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable (a : Alphabet)
local notation "B" => Sequent.basis (Program a)

def seed := Term.k ▹ a.z
def add := a.fold ▹ Term.identity ▹ (Term.k ◆ a.s)
def mul := a.fold ▹ seed a ▹ add a

def slot : {Γ : Ctx} → {s : Base} → Power.Var Γ s → Term
  | _, _, .here => first
  | _, _, .there i => slot i ◆ second

def term : {Γ : Ctx} → Power.Term Γ .num → Term
  | _, .var i => slot i
  | _, .zero => seed a
  | _, .succ x => a.s ◆ term x
  | _, .add x y => Finite.bin (add a) (term x) (term y)
  | _, .mul x y => Finite.bin (mul a) (term x) (term y)

variable (d : Raw)

def guard : Base → Raw
  | .num => d
  | .sets => Raw.unit

def env : Ctx → Raw
  | [] => Raw.unit
  | t :: Γ => ((guard d t).pull first).meet ((env Γ).pull second)

def query : {Γ : Ctx} → Pred Γ → Raw
  | _, .eq x y => Raw.eq (term a x) (term a y)
  | _, .mem x (.var i) => Raw.zeros (term a x) (slot i)
  | _, .mem x (.name p) => (query p).pull (push (term a x) Term.identity)
  | _, .bot => Raw.absurd
  | _, .meet p q => (query p).meet (query q)
  | _, .imp p q => (query p).imp (query q)
  | _, .all s p => Raw.every (guard d s) (query p)

variable {Γ : Ctx}

theorem slot_eq {s : Base} (i : Power.Var Γ s) : code a (slot i) = proj B i := by
  induction i with
  | here => rfl
  | there i ih =>
    change (B).dot (code a (slot i)) (B).tl = _
    rw [ih]
    rfl

theorem bin_eq (f x y : Term) : code a (Finite.bin f x y) =
    (B).bin (code a f) (code a x) (code a y) := rfl

theorem term_eq : (x : Power.Term Γ .num) → code a (term a x) = transNum B x
  | .var i => by rw [term,transNum,slot_eq]
  | .zero => by rw [term,transNum]; rfl
  | .succ x => by
    rw [term,transNum]
    change (B).dot (B).inr (code a (term a x)) = _
    rw [term_eq x]
    rfl
  | .add x y => by rw [term,transNum,bin_eq,term_eq x,term_eq y]; rfl
  | .mul x y => by rw [term,transNum,bin_eq,term_eq x,term_eq y]; rfl

local notation "D" => Raw.cell a d

theorem guard_eq (s : Base) : Raw.cell a (guard d s) = guardFor D s := by
  cases s <;> rfl

theorem env_eq (Γ : Ctx) : Raw.cell a (env d Γ) = context D Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    rw [env,Raw.meet_eq,Raw.pull_eq,Raw.pull_eq,guard_eq,ih]
    rfl

theorem query_eq {Γ : Ctx} :
    (p : Pred Γ) → Raw.cell a (query a d p) = (language D).translate p
  | .eq x y => by rw [query,Language.translate,Raw.eq_eq,term_eq,term_eq]; rfl
  | .mem x (.var i) => by rw [query,Language.translate,Raw.zeros_eq,term_eq,slot_eq]; rfl
  | .mem x (.name p) => by
    rw [query,Language.translate,Raw.pull_eq,query_eq p]
    have t : code a (push (term a x) Term.identity) = (B).plug (transNum B x) := by
      change (B).plug (code a (term a x)) = _
      rw [term_eq]
    rw [t]
    rfl
  | .bot => by rw [query,Language.translate]; rfl
  | .meet p q => by rw [query,Language.translate,Raw.meet_eq,query_eq p,query_eq q]; rfl
  | .imp p q => by rw [query,Language.translate,Raw.imp_eq,query_eq p,query_eq q]; rfl
  | .all s p => by rw [query,Language.translate,Raw.every_eq,guard_eq,query_eq p]; rfl

theorem full {p : Pred Γ} (d : Power.Deriv .full p) :
    Board.Infer (code a (env (Raw.data a) Γ).key) (code a (query a (Raw.data a) p).key) := by
  rw [Raw.key_eq,Raw.key_eq,env_eq,query_eq,Raw.data_eq]
  exact Board.full a d

theorem meaning (h : a.Valid) (p : Pred Γ) {e : Completion} {ρ : Power.Env Γ}
    (he : Splits.Matches (DataTerms.value a.z) (DataTerms.value a.s) (DataTerms.value a.k) e ρ) :
    Holds (query a (Raw.data a) p).rank
      (app (DataTerms.value (query a (Raw.data a) p).body) e) ↔ Power.eval ρ p := by
  change Finite.Sat h (Raw.cell a (query a (Raw.data a) p)) e ↔ _
  rw [query_eq,Raw.data_eq]
  exact Finite.exact_output h p he

end Hstar.Observation.Completion.Reflection.Spelling
