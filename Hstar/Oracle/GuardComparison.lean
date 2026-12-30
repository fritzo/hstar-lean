module

public import Hstar.Oracle.SequentTerms
public import Hstar.Oracle.BoardRules
public import Hstar.Oracle.FiniteMeaning
import Hstar.Oracle.BoardRead

/-! # Robustness under program identifications and guard agreement
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

/-- Stress test only. Even the largest sound identification of
programs cannot create a contradiction. -/
def extensional (a : Alphabet) : Alphabet :=
  { a with extra := fun x y => value x = value y }

variable {a : Alphabet}

theorem extensional_valid (h : a.Valid) : (extensional a).Valid := ⟨h.toSplits,fun e => e⟩

theorem extensional_eq (h : a.Valid) (x y : Term) :
    code (extensional a) x = code (extensional a) y ↔ value x = value y :=
  (code_eq _ _ _).trans
    ⟨fun d => d.sound (extensional_valid h),fun e => .extra e⟩

theorem extensional_consistent (h : a.Valid) :
    let t := extensional a
    ¬ Board.Entails (Sequent.trivialQ (Program t)) (Sequent.absurdQ (Program t)) :=
  Board.consistency (extensional_valid h)

open Spelling
theorem existential_at (h : a.Valid) (e : Completion) :
    Sat h (Raw.cell a (Raw.existentialData a)) e ↔ Data (value a.z) (value a.s) e := by
  exact guardAt_iff h .witness e

theorem guarded_iff (h : a.Valid) (e : Completion) :
    Sat h (Raw.cell a (Raw.existentialData a)) e ↔ Sat h (guardCell a) e :=
  (existential_at h e).trans (guard_at h e).symm

end Hstar.Observation.Completion.Reflection.Finite
