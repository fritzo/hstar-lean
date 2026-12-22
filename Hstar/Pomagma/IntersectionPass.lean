module

public import Hstar.Pomagma.IntersectionLowering
import Hstar.Pomagma.CompletedOrder
public import Hstar.Pomagma.CompletedFiniteClosure

/-! # Recognizing and lowering closed SKJ intersection expressions -/

@[expose] public section

namespace Hstar.Pomagma.Completed.Lowering

open Observation Completion

/-- A range cover is sufficient to register a leaf. -/
def leaf (t : Term) (k : Nat) (hc : finiteClosure (sem t))
    (hs : hc.2.toFinset.card ≤ k) : Plan :=
  .atom t k (k - 1) (Certified.of_size hc hs)

/-- A built-in two-output base. Users can register any certified plan. -/
def divPlan : Plan := leaf .div 2 finiteClosure_div (by
  classical
  let bot := embed (⊥ : Behavior)
  let top := embed (Top.top : Behavior)
  have sub : finiteClosure_div.2.toFinset ⊆ ({bot, top} : Finset Completion) := by
    intro x hx
    obtain ⟨y, rfl⟩ := finiteClosure_div.2.mem_toFinset.mp hx
    rcases div_cases y with rfl | h
    · exact Finset.mem_insert.mpr (Or.inl div_bot)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  exact (Finset.card_le_card sub).trans Finset.card_le_two)

/-- Match only explicit combinator applications. Lookup has precedence
so a whole subtree may carry a sharper certificate. -/
def recognize (known : List Plan) (t : Term) : Option Plan :=
  match known.find? (fun p => decide (p.source = t)) with
  | some p => some p
  | none =>
    match t with
    | .app l r =>
      if l = .intersection then (recognize known r).map Plan.curry
      else
        match l with
        | .app op a =>
          if op = .typeArrow then do
            return .arr (← recognize known a) (← recognize known r)
          else if op = .intersection then do
            let base ← recognize known a
            match recognize known r with
            | some b => return .both base b
            | none => return .meet base r
          else none
        | _ => none
    | _ => none

/-- Check the proposed source before replacing a subtree. This also
permits proposals from a different analysis without trusting its matcher. -/
def checked (t : Term) (candidate : Option Plan) : Option Term :=
  match candidate with
  | some p => if p.source = t then some p.lower else none
  | none => none

theorem checked_sound {t u : Term} {candidate : Option Plan}
    (h : checked t candidate = some u) : sem u = sem t := by
  cases candidate with
  | none => contradiction
  | some p =>
    simp only [checked] at h
    split at h
    · rename_i he
      rw [← Option.some.inj h, ← he, p.correct]
    · contradiction

/-- Guard the arithmetic before asking for a power. A child whose output
count will be used must first fit the budget itself. Only arrow domains
and the bases of curried intersections intrinsically need that count.
The budget limits static analysis, not the reduction of emitted code. -/
def Plan.fits (budget : Nat) (needOutputs needTests : Bool) (p : Plan) : Bool :=
  let children := match p with
    | .atom .. => true
    | .arr a b =>
      a.fits budget (needOutputs || needTests) false && b.fits budget needOutputs needTests
    | .curry a => a.fits budget (needOutputs || needTests) true
    | .meet a _ => a.fits budget needOutputs true
    | .both a b => a.fits budget needOutputs true && b.fits budget needOutputs true
  children && (!needTests || decide (p.tests ≤ budget)) &&
    (!needOutputs || decide (p.outputs ≤ budget))

/-- Descend through unrecognized applications, including arbitrary
consumer contexts. A successful plan already lowers its certified children. -/
def lower (budget : Nat) (known : List Plan) (t : Term) : Term :=
  match checked t ((recognize known t).filter (Plan.fits budget false false)) with
  | some u => u
  | none =>
    match t with
    | .app l r => .app (lower budget known l) (lower budget known r)
    | _ => t

theorem lower_correct (budget : Nat) (known : List Plan) (t : Term) :
    sem (lower budget known t) = sem t := by
  induction t with
  | app l r hl hr =>
    rw [lower]
    split
    · exact checked_sound (by assumption)
    · rw [sem_app, sem_app, hl, hr]
  | _ =>
    rw [lower] <;> try exact fun _ _ h => nomatch h
    split
    · exact checked_sound (by assumption)
    · rfl

theorem lower_denote (budget : Nat) (known : List Plan) (t : Term) :
    (Algebra.denote (lower budget known t) : Behavior) = Algebra.denote t :=
  (embed_eq _ _).mp (lower_correct budget known t)

end Hstar.Pomagma.Completed.Lowering
