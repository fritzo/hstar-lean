module

public import Hstar.KernelRun.Program
public import Hstar.Oracle.WorkConservation
public import Hstar.KernelRun.Compiler

/-! # Two-way reflection and elimination of checked ground lemmas -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

open KernelQuote
local notation "BOT" => Term.bottom

/-- One finite closed program per rule list, independent of every goal. -/
def theorems (l : List Law) := db (compile l)

def lookup (l : List Law) (p : Claim) :=
  Claim.nle (ExprQuotient.matchTerm (evidence p) ▹ theorems l) BOT

def query (l : List Law) (p : Claim) :=
  Claim.nle (search (checker (compile l)).check ▹ Term.quoteTree (evidence p)) BOT

def check (l : List Law) (p : Claim) (w : QuotedTree) :=
  Claim.nle ((checker (compile l)).check ▹ Term.quoteTree (evidence p) ▹ Term.quoteTree w) BOT

variable {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
include i j

theorem reflect (l : List Law) (p : Claim) :
    Proves b (lookup l p) ↔ Proves (base l) p :=
  (Horn.reflect i j _ _).trans (has_iff ..)

theorem search (l : List Law) (p : Claim) :
    Proves b (query l p) ↔ Proves (base l) p :=
  (proof_search i j _ _).trans (has_iff ..)

theorem replay (l : List Law) (p : Claim) :
    (∃ w, Proves b (check l p w)) ↔ Proves (base l) p := by
  unfold check
  simp only [Machine.verify _ i j]
  exact (complete ..).trans (has_iff ..)

theorem install {l : List Law} {p : Claim} (h : Proves b (lookup l p)) :
    Signed.Conservative (base l) [assume p] := by
  have d := (reflect i j l p).mp h
  apply Signed.iff_local.mpr
  intro c m σ a q k
  cases List.mem_singleton.mp m
  cases k with
  | forward => exact Signed.lift (fun _ e => List.mem_append_left _ e) d
  | reverse _ _ e => cases e

omit i j in
theorem self (l : List Law) (h : Head.rules ⊆ base l) (k : Certified (base l)) (p : Claim) :
    Proves (base l) (lookup l p) ↔ Proves (base l) p := reflect h k l p

end Native

end Hstar.KernelRun
