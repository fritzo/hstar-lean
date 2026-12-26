import Hstar.A.Prune
import Hstar.ContinuationPairs
import Hstar.A.Basis

/-!
Run with lake env lean --run scripts/discover.lean.
Mine missed join deletions and replay each candidate separately.
-/

open Hstar Hstar.AStopping Hstar.ScopedOrder.Prune

namespace Discovery

private def join (x y : Body) : Body := .app (.app (.const .j) x) y

/-- All ordered trees of a given size over two leaves, two unary
operations and one binary operation. Each operation counts once. -/
def trees : Nat → List Body
  | 0 => []
  | 1 => [.const .k, .const .s]
  | n + 2 =>
    let smaller := trees (n + 1)
    smaller.map (.app (.var 1) ·) ++ smaller.map (.app (.var 0) ·) ++
      (List.finRange n).flatMap fun j =>
        let i := j.val
        (trees (i + 1)).flatMap fun x => (trees (n - i)).map (join x)
termination_by n => n
decreasing_by all_goals omega

/-- Count raw expression nodes before abstraction, with closed constants atomic. -/
def nodes : Body → Nat
  | .app f x => nodes f + nodes x + 1
  | _ => 1

/-- X denotes the entire discarded branch. Each underscore matches
independently. The key retains paths to all equal occurrences. -/
def pattern (x t : Body) : Option String :=
    if x = t then some "X" else
    match t with
    | .app (.var i) u => (pattern x u).map fun p => (if i = 1 then "R" else "E") ++ p
    | .app (.app (.const .j) a) b =>
      let l := pattern x a
      let r := pattern x b
      if l.isSome || r.isSome then some s!"({l.getD "_"}+{r.getD "_"})" else none
    | _ => none

def cheap := search noHints 2
def deep := search noHints 7

/-- Examine each retained join in the shallow output in both directions. -/
def missed : Body → List (String × Bool)
  | .app (.app (.const .j) a) b =>
    let gap (x y : Body) :=
      (pattern x y).toList.map fun key => (key, (deep x y).isSome)
    gap a b ++ gap b a ++ missed a ++ missed b
  | .app f x => missed f ++ missed x
  | _ => []

/-- Pattern matching only schedules proof search. Never trust a mined schema. -/
def hint (key : String) : Solver := fun x y =>
  cheap x y <|> (if pattern x y == some key then deep x y else none)

/-- Generalize the E-headed patterns by exposing one premise. -/
def viaSection : Solver
  | x, .app (.var 0) b =>
    (cheap (.app (.var 1) x) b).map fun h => ⟨by
      rw [callback_section]
      apply (Hstar.ScopedOrder.adjunction _ _).mp
      rw [← callback_retract]
      exact h.down⟩
  | _, _ => none

def total (solve : Solver) (xs : List Body) : Nat :=
  xs.foldl (fun acc x => acc + nodes (sweep solve x).val) 0

/-- Untrusted syntax experiment. No comparison or proof leaves this function.
Simulate deleting a branch at the retained joins, keeping the original
matches fixed. Do not count a nested saving inside a removed subtree. -/
def projected (key : String) : Body → Nat
  | .app (.app (.const .j) a) b =>
    if pattern a b == some key then projected key b
    else if pattern b a == some key then projected key a
    else 3 + projected key a + projected key b
  | .app f x => projected key f + projected key x + 1
  | _ => 1

def report (train test : List Body) : IO Unit := do
  let residuals := train.map fun x => (sweep cheap x).val
  let gaps := residuals.flatMap missed
  let misses := (gaps.filter Prod.snd).map Prod.fst
  let keys := misses.eraseDups
  let base := total cheap train
  let held := total cheap test
  IO.println s!"train {train.length}, test {test.length}, matches {misses.length}, keys {keys.length}"
  IO.println s!"shallow nodes {base} / {held}, deep nodes {total deep train} / {total deep test}"
  let combined : Solver := fun x y =>
    cheap x y <|> (if (pattern x y).any keys.contains then deep x y else none)
  for (name, solve) in [("combined", combined), ("section", fun x y => cheap x y <|> viaSection x y),
      ("depth 3", search noHints 3)] do
    IO.println s!"{name} nodes {total solve train} / {total solve test}"
  let ranked := (keys.map fun k => (k, (base : Int) - total (hint k) train)).mergeSort
    (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 <= b.1))
  IO.println "key | occurrences | training nodes saved | test nodes saved"
  for (k, gain) in ranked.take 10 do
    IO.println s!"{k} | {misses.count k} | {gain} | {(held : Int) - total (hint k) test}"

  let blind := ((gaps.map Prod.fst).eraseDups.map fun k =>
    (k, base - (residuals.map (projected k)).sum)).mergeSort
      (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 <= b.1))
  IO.println "key | projected training savings | proved / proposed"
  for (k, gain) in blind.take 12 do
    IO.println s!"{k} | {gain} | {misses.count k} / {(gaps.map Prod.fst).count k}"

section
open Hstar.ScopedOrder Hstar.Observation Hstar.Observation.Behavior
local notation "BOT" => (Bot.bot : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

theorem refuteEX : ¬ Below (const I) (sectionOf (const I)) := by
  intro h
  have hp := (below_const_iff _ _).mp ((adjunction _ _).mpr h)
  have hadm : Algebra.Admissible (evalAt TOP) BOT := by
    rw [Algebra.admissible_iff]
    intro x
    change Behavior.app (evalAt TOP) (Behavior.app BOT x) ≤ x
    rw [bot_apply, evalAt_apply, bot_apply]
    exact bot_le
  have hh := (aBind_instance_le _ [] hadm).trans hp
  simp only [applyList, retract_apply, const_apply, evalAt_apply, Behavior.identity_apply] at hh
  have bad := app_mono hh (le_refl BOT)
  rw [top_apply, Behavior.identity_apply] at bad
  exact not_le_of_gt bot_lt_top bad

theorem refuteRX : ¬ Below (sectionOf (const BOT)) (retract (sectionOf (const BOT))) := by
  intro h
  have hp := (below_const_iff _ _).mp (h.trans (counit _))
  have hadm : Algebra.Admissible BOT TOP := by
    rw [Algebra.admissible_iff]
    intro x
    exact (bot_apply _).le.trans bot_le
  have hh := (aBind_instance_le _ [] hadm).trans hp
  simp only [applyList, sectionOf_apply, const_apply, top_apply] at hh
  exact not_le_of_gt bot_lt_top hh

end
end Discovery

def main : IO Unit := Discovery.report (Discovery.trees 7) (Discovery.trees 8)
