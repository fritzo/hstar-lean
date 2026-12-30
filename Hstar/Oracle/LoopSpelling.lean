module

import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.LoopCollect
import Hstar.Oracle.LoopAdequacy

/-! # Compiling arithmetic into closed keys with membership by fixed points
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite (Alphabet Program code)
open Sequent Shallow Spelling
open LocalData (tags Syntax parse parse_eq_eq parse_pull_eq parse_meet_eq parse_imp_eq
  parse_every_eq)
open Power (Ctx Pred)
open Formal (push)
variable (a : Alphabet) (op : Term) {Γ : Ctx}
local notation "B" => Sequent.basis (Syntax a)
local notation "G" => sorts a op
local notation "L" => Sorts.lang (sorts a op)

def data := Raw.eq (stream a).observer Feedback.boxTerm

def formula : {Γ : Ctx} → Pred Γ → Raw
  | _, .eq x y => Raw.eq (term a x) (term a y)
  | _, .mem x (.var i) => Raw.eq (Finite.bin op (term a x) (slot i)) (slot i)
  | _, .mem x (.name p) => (formula p).pull (push (term a x) Term.identity)
  | _, .bot => Raw.absurd
  | _, .meet p q => (formula p).meet (formula q)
  | _, .imp p q => (formula p).imp (formula q)
  | _, .all s p => Raw.every (guard (data a) s) (formula p)

def target (p : Pred Γ) := push (env (data a) Γ).key (formula a op p).key

theorem guard_eq (s : Power.Base) : parse a (guard (data a) s) = (G).guard s := by
  cases s <;> rfl

theorem env_eq (Γ : Ctx) : parse a (env (data a) Γ) = (G).env Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    rw [env,parse_meet_eq,parse_pull_eq,parse_pull_eq,guard_eq a op,ih]
    rfl

theorem formula_eq {Γ : Ctx} : (p : Pred Γ) → parse a (formula a op p) = (L).translate p
  | .eq x y => by rw [formula,Language.translate,parse_eq_eq,LocalData.term_eq,LocalData.term_eq]; rfl
  | .mem x (.var i) => by
    rw [formula,Language.translate,parse_eq_eq,LocalData.bin_eq,LocalData.term_eq,LocalData.slot_eq]
    rfl
  | .mem x (.name p) => by
    rw [formula,Language.translate,parse_pull_eq,formula_eq p]
    have t : LocalData.term a (push (term a x) Term.identity) = (B).plug (transNum B x) := by
      change (B).plug (LocalData.term a (term a x)) = _
      rw [LocalData.term_eq]
    rw [t]
    rfl
  | .bot => by rw [formula,Language.translate]; rfl
  | .meet p q => by rw [formula,Language.translate,parse_meet_eq,formula_eq p,formula_eq q]; rfl
  | .imp p q => by rw [formula,Language.translate,parse_imp_eq,formula_eq p,formula_eq q]; rfl
  | .all s p => by
    rw [formula,Language.translate,parse_every_eq,guard_eq a op,formula_eq p]
    rfl

theorem target_key (p : Pred Γ) :
    LocalData.term a (target a op p) = Board.Unary.key ((G).env Γ) ((L).translate p) := by
  have e (u v : Raw) : LocalData.term a (push u.key v.key) =
      Board.Unary.key (parse a u) (parse a v) := by
    change Board.tuple (code (tags a) u.key) (code (tags a) v.key) = _
    rw [Raw.key_eq,Raw.key_eq]
    rfl
  rw [target,e,env_eq a op,formula_eq]

theorem source {a : Alphabet} {op : Term} (e : Reduction a)
    (h : a.OrbitValid) (v : Represents a op) (p : Power.Source.Formula Γ) :
    let b := stream a
    let goal := Proof b a (atom op) (b.accept a) (LocalData.term a (target a op p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Power.Env Γ, p.trueAt ρ) := by
  rw [target_key]
  exact ⟨fun d => compile op e d.compile,fun d ρ =>
    (p.meaning ρ).mp (entails_open h v p.encode ρ (correct h v d))⟩

end Loop

end Hstar.Observation.Completion.Reflection
