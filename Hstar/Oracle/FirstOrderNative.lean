module

public import Hstar.Oracle.ProgramInterpretation
public import Hstar.Oracle.WorkNativeAdmission

/-! # A sufficient criterion for conservative rule additions

A native implication can be checked over arbitrary program algebras
retaining the base theory. The result includes every signed orientation
of the rule and remains valid after future extensions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Work.Signed
open Sequent
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "V" => Term.closure
local notation "BOT" => Term.bottom

namespace NativeLaw

def le (x y : Term) : Form 0 := .eq (.lit (x.join y)) (.lit y)

def test : Tag → Term → Form 0
  | .strict, x => le (x ▹ BOT) BOT
  | .closure, x => le (V ▹ x) x
  | _, _ => .eq (.lit BOT) (.lit BOT)

def read : Claim → Form 0
  | .eq x y => .eq (.lit x) (.lit y)
  | .le x y => le x y
  | .nle x y => (le x y).neg
  | .yes k x => test k x
  | .no k x => (test k x).neg

def inputs : List Claim → Form 0
  | [] => .eq (.lit BOT) (.lit BOT)
  | a :: t => (read a).meet (inputs t)

theorem spelling (a : Claim) : (read a).term = (Native.read a).term := by
  cases a with
  | yes k | no k => cases k <;> rfl
  | _ => rfl

theorem spelling_inputs (l : List Claim) :
    (inputs l).term = (Native.reading.hypotheses l).term := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg₂ Formal.push (spelling p) ih

def TrueIn {A : Type} (o : Ops A) (a : Claim) := (read a).true o

def SoundIn {A : Type} (o : Ops A) (r : Work.Rule) :=
  r.inputs.Forall (TrueIn o) → TrueIn o r.output

theorem inputs_iff {A : Type} (o : Ops A) (l : List Claim) :
    (inputs l).true o ↔ l.Forall (TrueIn o) := by
  induction l with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons p l ih =>
    rw [List.forall_iff_forall_mem,List.forall_mem_cons,← List.forall_iff_forall_mem,← ih]
    rfl

variable {s w : Bundle} {b : Bool} (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem step {r : Work.Rule} (h : ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → SoundIn o r) : Proves s (Native.reading.statement r) := by
  change Proves s (seq (Native.reading.hypotheses r.inputs).term (Native.read r.output).term)
  rw [← spelling,← spelling_inputs]
  apply (proof_iff d Fin.elim0 (inputs r.inputs) (read r.output)).mpr
  have := countable
  have c : Logic (relation s) := (reads d).logic
  apply consequence lit c
  intro a u
  let _ : Nonempty a.Domain := ⟨a.name (.const (lit .k))⟩
  rw [show u = Fin.elim0 by funext i; exact i.elim0]
  exact fun e => h (interprets d j a) ((inputs_iff _ _).mp e)

theorem compile (k : Native.bridges ⊆ s)
    (u : ∀ c ∈ w, ∀ σ, Native.Fragment (c σ))
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ c ∈ w, ∀ σ, SoundIn o (c σ)) : Conservative s w := by
  apply Native.compile d k u
  intro c i σ
  exact step d j fun m => h m c i σ

end NativeLaw
end Hstar.Observation.Completion.Reflection.FirstOrder
