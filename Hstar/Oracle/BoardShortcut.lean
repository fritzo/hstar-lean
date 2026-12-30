module

public import Hstar.Oracle.CompactTerms
public import Hstar.Oracle.BoardRead
public import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.BoardCompile

/-! # Replacing the initial totality sequent by two conversions and a rank-zero fact
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)

variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)

open Spelling

def address (a : Alphabet) (p : Raw) := code a p.key

/-- Two families of conversion facts and a single rank-zero fact,
plus two optional rules for importing program order.
A term variable ranges over all raw presentations of program classes. -/
inductive Shortcut : U → U → Prop where
  | lower (f : Term) : Shortcut (address a (longStep a f)) (address a (shortStep a f))
  | raise : Shortcut (address a (shortGoal a)) (address a (longGoal a))
  | base : Shortcut (address a (shortStep a a.prev)) (address a (shortGoal a))
  | weaken {f g : Term} : Finite.Below a f g →
      Shortcut (address a (shortStep a f)) (address a (shortStep a g))
  | zeros {f g : Term} : Finite.Below a g (Term.comp Term.div f) →
      Shortcut (address a (zeroTest f)) (address a (zeroTest g))

abbrev Fast : U → U → Prop := Closure Shortcut

theorem step_key (f : Term) :
    address a (longStep a f) = (send (Sequent.step (guardCell a) (code a f))).key := by
  rw [address,Raw.key_eq,longStep_eq]

theorem goal_key :
    address a (longGoal a) =
      (send (bound (guardCell a) (Sequent.test (B).i))).key := by
  rw [address,Raw.key_eq,longGoal_eq]

theorem replace_initial {x y : U} (d : Initial x y) : Fast x y := by
  cases d with
  | total =>
    rw [← step_key,← goal_key]
    exact .trans (.given (.lower _)) (.trans (.given .base) (.given .raise))

theorem shortcut_sound (h : a.Valid) {x y : U} (d : Shortcut x y) :
    View (Finite.Implies h) x y := by
  cases d with
  | lower f =>
    rw [step_key,address,Raw.key_eq]
    exact view (r := Finite.Implies h) fun p => (shortStep_at h f p).mpr
  | raise =>
    rw [goal_key,address,Raw.key_eq]
    exact view (r := Finite.Implies h) fun p => (shortGoal_at h p).mp
  | base =>
    rw [address,address,Raw.key_eq,Raw.key_eq]
    exact view ((short_total h _).mpr (Finite.total h))
  | weaken b =>
    rw [address,address,Raw.key_eq,Raw.key_eq]
    exact view (step_mono h b)
  | zeros b =>
    rw [address,address,Raw.key_eq,Raw.key_eq]
    exact view (zero_mono h b)

/-- Induction on a smaller graph needs just two premises and a cut.
All three keys have rank zero. -/
theorem smaller {f g : Term} (b : Finite.Below a f g)
    (d : Fast (address a (shortStep a g)) (address a (shortGoal a))) :
    Fast (address a (shortStep a f)) (address a (shortGoal a)) :=
  .trans (.given (.weaken b)) d

theorem fast_sound (h : a.Valid) {x y : U} (d : Fast x y) :
    View (Finite.Implies h) x y :=
  Closure.read h (Finite.rules h) (fun b => shortcut_sound h b) d

theorem fast_consistent (h : a.Valid) :
    ¬ Fast (send (trivialQ (Program a))).key (send (absurdQ (Program a))).key :=
  fun d => fail_at h (value .bottom)
    ((fast_sound h d).read h (value .bottom) (unit_at h _))

open Power (Ctx Pred)

theorem fast_full (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Fast (address a (env (Raw.data a) Γ)) (address a (query a (Raw.data a) p)) := by
  rw [address,address,Raw.key_eq,Raw.key_eq,env_eq,query_eq,Raw.data_eq]
  exact compileWith (fun b => replace_initial b) (Finite.full a d)

end Hstar.Observation.Completion.Reflection.Board
