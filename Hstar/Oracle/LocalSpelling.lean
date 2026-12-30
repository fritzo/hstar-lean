module

public import Hstar.Oracle.LocalTheory
public import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.LocalAdequacy

/-! # An executable target for the unary reflection clauses
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow Generation DataTerms Reflection.Finite Sequent
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
open Spelling
open Formal (push)
open Power (Base Ctx Pred)

variable (a : Alphabet) {Γ : Ctx}
local notation "B" => Sequent.basis (Syntax a)

theorem slot_eq {s : Base} (i : Power.Var Γ s) : term a (slot i) = proj B i := by
  induction i with
  | here => rfl
  | there i ih =>
    change (B).dot (term a (slot i)) (B).tl = _
    rw [ih]
    rfl

theorem bin_eq (f x y : Term) : term a (Finite.bin f x y) =
    (B).bin (term a f) (term a x) (term a y) := rfl

theorem term_eq : (x : Power.Term Γ .num) → term a (Spelling.term a x) = transNum B x
  | .var i => by rw [Spelling.term,transNum,slot_eq]
  | .zero => by rw [Spelling.term,transNum]; rfl
  | .succ x => by
    rw [Spelling.term,transNum]
    change (B).dot (B).inr (term a (Spelling.term a x)) = _
    rw [term_eq x]
    rfl
  | .add x y => by rw [Spelling.term,transNum,bin_eq,term_eq x,term_eq y]; rfl
  | .mul x y => by rw [Spelling.term,transNum,bin_eq,term_eq x,term_eq y]; rfl

def parse (p : Raw) : Cell (Syntax a) := Raw.cell (tags a) p

theorem parse_eq_eq (x y : Term) : parse a (Raw.eq x y) = Cell.eq (term a x) (term a y) := rfl

theorem parse_pull_eq (p : Raw) (x : Term) :
    parse a (p.pull x) = (parse a p).pull (term a x) := rfl

theorem parse_meet_eq (p q : Raw) :
    parse a (p.meet q) = (parse a p).meet (parse a q) := rfl

theorem parse_imp_eq (p q : Raw) :
    parse a (p.imp q) = arrow (parse a p) (parse a q) := rfl

theorem parse_every_eq (p q : Raw) :
    parse a (Raw.every p q) = bound (parse a p) (parse a q) := rfl

theorem parse_zeros (x p : Term) :
    parse a (Raw.zeros x p) = zeros (term a x) (term a p) := rfl

variable (d : Raw)
local notation "D" => parse a d

theorem guard_eq (s : Base) : parse a (guard d s) = guardFor D s := by
  cases s <;> rfl

theorem env_eq (Γ : Ctx) : parse a (env d Γ) = context D Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    rw [env,parse_meet_eq,parse_pull_eq,parse_pull_eq,guard_eq,ih]
    rfl

theorem query_eq {Γ : Ctx} :
    (p : Pred Γ) → parse a (query a d p) = (language D).translate p
  | .eq x y => by rw [query,Language.translate,parse_eq_eq,term_eq,term_eq]; rfl
  | .mem x (.var i) => by rw [query,Language.translate,parse_zeros,term_eq,slot_eq]; rfl
  | .mem x (.name p) => by
    rw [query,Language.translate,parse_pull_eq,query_eq p]
    have t : term a (push (Spelling.term a x) Term.identity) = (B).plug (transNum B x) := by
      change (B).plug (term a (Spelling.term a x)) = _
      rw [term_eq]
    rw [t]
    rfl
  | .bot => by rw [query,Language.translate]; rfl
  | .meet p q => by rw [query,Language.translate,parse_meet_eq,query_eq p,query_eq q]; rfl
  | .imp p q => by rw [query,Language.translate,parse_imp_eq,query_eq p,query_eq q]; rfl
  | .all s p => by rw [query,Language.translate,parse_every_eq,guard_eq,query_eq p]; rfl


def data := Raw.dataAt a .fixed

def target (p : Pred Γ) : Term :=
  push (env (data a) Γ).key (query a (data a) p).key

def Theorem (t : Term) := Board.Unary.Proved (theory a) (code (tags a) t)

theorem target_iff (p : Pred Γ) : Theorem a (target a p) ↔
    Proves a (context (domain a) Γ) (conclusion a p) := by
  have k (u v : Raw) : code (tags a) (push u.key v.key) =
      Board.Unary.key (Raw.cell (tags a) u) (Raw.cell (tags a) v) := by
    change Board.tuple (code (tags a) u.key) (code (tags a) v.key) = _
    rw [Raw.key_eq,Raw.key_eq]
    rfl
  rw [Theorem,target,k]
  change Proves a (parse a (env (data a) Γ)) (parse a (query a (data a) p)) ↔ _
  rw [env_eq,query_eq]
  rfl

theorem compile {p : Pred Γ} (u : Power.Deriv .full p) :
    Theorem a (target a p) := (target_iff a p).mpr (full a u)

variable {a}

theorem meaning (h : a.OrbitValid) (p : Pred Γ) {e : Completion} {ρ : Power.Env Γ}
    (he : Splits.Matches (value a.z) (value a.s) (value a.k) e ρ) :
    let q := query a (data a) p
    Holds q.rank (app (value q.body) e) ↔ Power.eval ρ p := by
  change Truth h (parse a (query a (data a) p)) e ↔ _
  rw [query_eq]
  exact exact_output h p he

theorem correct (h : a.OrbitValid) (p : Pred []) (ρ : Power.Env []) (u : Theorem a (target a p)) :
    Power.eval ρ p :=
  (closed_iff h p BOT ρ).mp (sound h ((target_iff a p).mp u) BOT (unit_at (tags_valid h) _))


end Hstar.Observation.Completion.Reflection.LocalData
