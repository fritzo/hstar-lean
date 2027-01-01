module

public import Hstar.KernelQuote.Criterion
public import Hstar.KernelRun.Index

/-! # Uniform checking, proof search and archives from one executable -/

@[expose] public section
namespace Hstar.KernelRun

open KernelQuote
open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom
open Observation.Completion.Reflection.Work hiding embed
open Observation (Completion)
open Observation.Completion (embed app_embed)
open ExprQuotient (denote app_iSup_left matchTerm)
local infixl:70 " ◆ " => Observation.Completion.app

/-! ## Kernel requests with a fixed environment and exact rejection off the grammar -/

namespace Wire

def payload := program.pair program

def send (g : Program) (p : Program) := bits (payload.put (g,p))

def decode (l : List Bool) := (read l).bind payload.check

theorem decode_iff (l : List Bool) (g : Program) (p : Program) :
    decode l = some (g,p) ↔ l = send g p := by
  simp [decode,Option.bind_eq_some_iff,read_iff,Codec.check_iff,send]

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

/-- The executable entry point. The input cannot supply axioms or change the environment. -/
def driver (l : List Bool) : Bool :=
  match decode l with
  | none => false
  | some (g,p) => sig.replay env fuel depth g p

theorem driver_iff (l : List Bool) :
    driver sig env fuel depth l = true ↔ ∃ g p, l = send g p ∧ Accepted sig env fuel depth g p := by
  constructor
  · unfold driver
    split
    · intro h; contradiction
    next g p h => exact fun k => ⟨g,p,(decode_iff ..).mp h,k⟩
  rintro ⟨g,p,rfl,h⟩
  rw [driver,(decode_iff _ g p).mpr rfl]
  exact h

theorem tree_iff (g : Program) (t : QuotedTree) :
    driver sig env fuel depth (bits (.node (program.put g) t)) = true ↔
    ∃ p, program.put p = t ∧ Accepted sig env fuel depth g p := by
  rw [driver_iff]
  constructor
  · rintro ⟨u,p,e,k⟩
    have d := Option.some.inj (((read_iff (send u p) (.node (program.put g) t)).mpr
      e.symm).symm.trans ((read_iff _ (payload.put (u,p))).mpr rfl))
    obtain ⟨a,b⟩ := QuotedTree.node.inj d
    cases program.injective a
    exact ⟨p,b.symm,k⟩
  rintro ⟨p,rfl,k⟩
  exact ⟨g,p,rfl,k⟩

end Wire

/-! ## Uniform proof checking and proof search from a binary executable -/

namespace Tape.Controller
variable {n : Nat} (d : Controller n)

def verifier : Term := curry (d.machine.program.comp Wire.tape)

theorem executable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (g w : QuotedTree) :
    Proves s (.nle (d.verifier ▹ Term.quoteTree g ▹ Term.quoteTree w) BOT) ↔
      d.Accepts (Wire.bits (.node g w)) := by
  rw [Head.exact i j,app_value,app_value,verifier,curry_apply,KernelQuote.comp_apply]
  change val d.machine.program ◇ (val Wire.tape ◇ quoteTree (.node g w)) ≠ ⊥ ↔ _
  rw [Wire.tape_apply,Machine.live,machine_iff]

theorem search_iff {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : QuotedTree) :
    Proves s (.nle (search d.verifier ▹ Term.quoteTree g) BOT) ↔
      ∃ w, d.Accepts (Wire.bits (.node g w)) := by
  simp only [KernelQuote.search_iff i j,executable d i j]

end Tape.Controller

/-- A bit procedure on self-delimiting tree requests, with an unbounded binary tape. -/
def Executable (P : List Bool → Bool) : Prop :=
  ∃ n, ∃ d : Tape.Controller n, ∀ t, d.Accepts (Wire.bits t) ↔ P (Wire.bits t) = true

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

theorem Tape.Controller.verifies {n : Nat} (d : Tape.Controller n)
    (k : ∀ t, d.Accepts (Wire.bits t) ↔ Wire.driver sig env fuel depth (Wire.bits t) = true) :
    Verifies program program (Accepted sig env fuel depth) d.verifier :=
  fun i j g w => (d.executable i j (program.put g) w).trans
    ((k (.node (program.put g) w)).trans (Wire.tree_iff sig env fuel depth g w))

theorem uniform (h : Executable (Wire.driver sig env fuel depth)) :
    ∃ f, Verifies program program (Accepted sig env fuel depth) f := by
  obtain ⟨n,d,k⟩ := h
  exact ⟨d.verifier,d.verifies sig env fuel depth k⟩

theorem effective (h : Executable (Wire.driver sig env fuel depth)) :
    Effective program program (Accepted sig env fuel depth) :=
  (kernel_criterion ..).mpr (uniform sig env fuel depth h)

/-! ## One uniform archive for theorems and for supplied proofs -/

namespace Archive

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

def passed (t : QuotedTree) := Wire.driver sig env fuel depth (Wire.bits t) = true

/-- Meaning exists even before an implementation of the external checker is supplied. -/
def proofs : Completion := row (passed sig env fuel depth)

theorem pair (g : Program) (w : QuotedTree) :
    denote (.node (program.put g) w) ≤ proofs sig env fuel depth ↔
    ∃ p, program.put p = w ∧ Accepted sig env fuel depth g p :=
  (member _ _).trans (Wire.tree_iff ..)

theorem header_iff (g : Program) :
    statements (passed sig env fuel depth) (program.put g) ↔
    ∃ p, Accepted sig env fuel depth g p := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨p,_,k⟩ := (Wire.tree_iff sig env fuel depth g w).mp h
    exact ⟨p,k⟩
  rintro ⟨p,h⟩
  exact ⟨program.put p,(Wire.tree_iff ..).mpr ⟨p,rfl,h⟩⟩

theorem theorem_iff (g : Program) :
    denote (program.put g) ≤ erase (proofs sig env fuel depth) ↔
    ∃ p, Accepted sig env fuel depth g p := by
  rw [proofs,erase_row,member,header_iff]

theorem finite (h : Executable (Wire.driver sig env fuel depth)) :
    ∃ x : Term, embed (val x) = proofs sig env fuel depth := by
  obtain ⟨_,d,k⟩ := h
  exact ⟨library d,(library_exact d).trans ((same _ _).mpr k)⟩

/-- One closed program answers all queries in every sound extension of the nine rules. -/
theorem uniform_archive (h : Executable (Wire.driver sig env fuel depth)) :
    ∃ x : Term, embed (val x) = proofs sig env fuel depth ∧
      ∀ {s : Bundle}, Head.rules ⊆ s → Certified s → ∀ g : Program,
        (Proves s (.nle (matchTerm (program.put g) ▹ forget x) BOT) ↔
          ∃ p, Accepted sig env fuel depth g p) ∧
        ∀ w, Proves s (.nle (matchTerm w ▹ advance (program.put g) x) BOT) ↔
          ∃ p, program.put p = w ∧ Accepted sig env fuel depth g p := by
  obtain ⟨x,e⟩ := finite sig env fuel depth h
  refine ⟨x,e,fun i j g => ⟨?_,fun w => ?_⟩⟩
  · exact (extract i j e (program.put g)).trans (header_iff ..)
  exact (recover i j e _ w).trans (Wire.tree_iff ..)

end Archive

end Hstar.KernelRun
