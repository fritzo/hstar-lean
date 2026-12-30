module

public import Hstar.Oracle.FormationInitial
public import Hstar.Oracle.FormationSmall

/-! # Equational formation entails the first three initial facts
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

namespace Formation

variable {a : Alphabet} {l : Log}

theorem deriveWith {r : Cell (Syntax (l.extend a)) → Cell (Syntax (l.extend a)) → Prop}
    (c : Logic r) (e : Evaluates l a) (u : Ready a l) (i : Fin 3) :
    let f := (theory (l.extend a)).facts i.castSucc
    r f.1 f.2 := by
  dsimp only
  rw [entries]
  match i with
  | 0 =>
    have d : l.Same a (test a ◆ seed a) (boxTerm ◆ seed a) := u 0
    change r (parse (l.extend a) Raw.unit)
      (parse (l.extend a) (Raw.eq (test a ◆ seed a) (boxTerm ◆ seed a)))
    unfold Log.Same at d
    rw [parse_eq_eq,d]
    exact c.identity _ _
  | 1 => exact enterGuard c e (x := test a ◆ a.s) (y := boxTerm ◆ a.s) (u 1)
  | 2 => exact enterGuard c e (x := a.k ◆ a.s) (y := Term.inr) (u 2)

theorem derive (e : Evaluates l a) (u : Ready a l) (i : Fin 3) :
    let f := (theory (l.extend a)).facts i.castSucc
    derives l a f.1 f.2 := deriveWith (logic l a) e u i

theorem growth {r : Cell (Syntax (l.extend a)) → Cell (Syntax (l.extend a)) → Prop}
    (c : Logic r) (e : Evaluates l a) (u : Ready a l) : Growth r (domain (l.extend a)) where
  seed := deriveWith c e u 0
  next := deriveWith c e u 1

theorem reduce (e : Evaluates l a) (u : Ready a l) (j : l.judgments = []) :
    Closed (l.book a) (Proved (small l a)) := by
  refine replaceFacts rfl ?_
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [l.base]
    induction i using Fin.lastCases with
    | last => exact Proved.given (t := small l a) 0
    | cast i => exact derive e u i
  | right i =>
    exact False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) (congrArg List.length j))

theorem proof_iff (e : Evaluates l a) (u : Ready a l) (j : l.judgments = []) (x : Term) :
    Has l a x ↔ l.Has a x :=
  ⟨includeSmall,fun p => (reduce e u j).contains p⟩

end Formation
end Feedback

end Hstar.Observation.Completion.Reflection
