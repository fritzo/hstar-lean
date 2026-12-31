module

public import Hstar.Reduction

/-! # A bounded head evaluator for terms with an inert result

A successful run returns an ordinary reduction. Failure only says that this
strategy did not produce the requested form within the given bounds.
-/

@[expose] public section
namespace Hstar
namespace Development
local infixl:70 " ▹ " => Term.app
local notation "S" => Term.s
local notation "K" => Term.k
local notation "J" => Term.j
variable {x y z f g h f' g' x' : Term}

def spine (x : Term) (args : List Term) := args.foldl Term.app x

def head : Nat → Term → List Term → Option (List Term)
  | 0, _, _ => none
  | n+1, .app f x, a => head n f (x :: a)
  | n+1, .s, f :: g :: x :: a => head n f (x :: (g ▹ x) :: a)
  | n+1, .k, x :: _ :: a => head n x a
  | _+1, .j, a => some a
  | _+1, _, _ => none

theorem spine_le (i : Reduces x y) (a : List Term) : Reduces (spine x a) (spine y a) := by
  induction a generalizing x y with
  | nil => exact i
  | cons z _ ih => exact ih (i.app_left z)

theorem head_sound {k : Nat} {a b : List Term} (h : head k x a = some b) :
    Reduces (spine x a) (spine J b) := by
  induction k generalizing x a with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | app f y => exact ih (x := f) (a := y :: a) h
    | j =>
      have e : a = b := Option.some.inj h
      exact e ▸ Relation.ReflTransGen.refl
    | k =>
      match a with
      | y :: z :: a => exact (spine_le (.single (.k y z)) a).trans (ih h)
      | [_] | [] => contradiction
    | s =>
      match a with
      | f :: g :: y :: a =>
        exact (spine_le (.single (.s f g y)) a).trans
          (ih (x := f) (a := y :: (g ▹ y) :: a) h)
      | [_,_] | [_] | [] => contradiction

def sweep (q : Term → Option Term) : List Term → Option (List Term)
  | [] => some []
  | x :: xs => do
    let y ← q x
    let ys ← sweep q xs
    return y :: ys

theorem sweep_sound {q : Term → Option Term} (i : ∀ {x y}, q x = some y → Reduces x y)
    {a b : List Term} (h : sweep q a = some b) (x : Term) :
    Reduces (spine x a) (spine x b) := by
  induction a generalizing b x with
  | nil =>
    have e : [] = b := Option.some.inj h
    subst b; exact .refl
  | cons t a ih =>
    rw [sweep] at h
    obtain ⟨y,j,l⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,k,w⟩ := Option.bind_eq_some_iff.mp l
    cases Option.some.inj w
    exact (spine_le ((i j).app_right x) a).trans (ih k (x ▹ y))

def probe (fuel : Nat) : Nat → Term → Option Term
  | 0, _ => none
  | n+1, x => do
    let a ← head fuel x []
    let b ← sweep (probe fuel n) a
    return spine J b

theorem probe_sound {fuel n : Nat} (h : probe fuel n x = some y) : Reduces x y := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    rw [probe] at h
    obtain ⟨a,j,l⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,k,w⟩ := Option.bind_eq_some_iff.mp l
    cases Option.some.inj w
    exact (head_sound j).trans (sweep_sound ih k J)

end Development
end Hstar
