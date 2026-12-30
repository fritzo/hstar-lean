module

public import Hstar.Oracle.MembershipSyntax

/-! # A finite first-order presentation of class theory

The formulas follow the class operations in Harvey Friedman, *Simplified
axioms for class theory* (2020), sections 1–2. We inline sethood,
split the two Boolean operations, and separate the axiom of choice.
The newest variable is always slot zero.
-/

@[expose] public section
namespace Hstar.Membership.Classes

variable {n : Nat}

def small (a : Fin n) : Formula n := .ex (.mem a.succ 0)
def inhabited (a : Fin n) : Formula n := .ex (.mem 0 a.succ)
def every (a : Fin n) (p : Formula (n + 1)) : Formula n := .all (.imp (.mem 0 a.succ) p)
def someIn (a : Fin n) (p : Formula (n + 1)) : Formula n := .ex (.and (.mem 0 a.succ) p)
def defines (a : Fin n) (p : Formula (n + 1)) : Formula n := .all (.iff (.mem 0 a.succ) p)

def pair (z x y : Fin n) := defines z (.or (.eq 0 x.succ) (.eq 0 y.succ))
def union (z x : Fin n) := defines z (someIn x.succ (.mem 1 0))
def inter (z x y : Fin n) := defines z (.and (.mem 0 x.succ) (.mem 0 y.succ))
def sub (x y : Fin n) := every x (.mem 0 y.succ)
def covers (a x : Fin n) := every x (someIn a.succ (.mem 1 0))

def extensionality : Sentence :=
  .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

def pairing : Sentence :=
  .all (.all (.imp (.and (small 1) (small 0)) (.ex (.and (small 0) (pair 0 2 1)))))

def setUnion : Sentence :=
  .all (.imp (small 0) (.ex (.and (small 0) (union 0 1))))

def powerset : Sentence :=
  .all (.imp (small 0) (.ex (.and (small 0) (defines 0 (sub 0 2)))))

def infinity : Sentence :=
  .ex (.and (small 0) (.and (inhabited 0) (every 0 (someIn 1 (.mem 1 0)))))

def foundation : Sentence :=
  .all (.imp (inhabited 0) (someIn 0 (every 1 (.neg (.mem 0 1)))))

def complement : Sentence :=
  .all (.ex (defines 0 (.and (small 0) (.neg (.mem 0 2)))))

def binaryUnion : Sentence :=
  .all (.all (.ex (defines 0 (.or (.mem 0 3) (.mem 0 2)))))

def classUnion : Sentence := .all (.ex (union 0 1))

def localPairing : Sentence :=
  .all (.all (.ex (defines 0 (someIn 3 (someIn 3 (pair 2 1 0))))))

def localUnion : Sentence := .all (.ex (defines 0 (someIn 2 (union 1 0))))

def localIntersection : Sentence :=
  .all (.all (.ex (defines 0 (someIn 3 (someIn 3 (inter 2 1 0))))))

def unionMember : Sentence := .all (.ex (defines 0 (someIn 2 (union 0 1))))

def epsilonPairs : Sentence :=
  .ex (defines 0 (.ex (.ex (.and (.mem 1 0) (pair 2 1 0)))))

def capture : Sentence :=
  .all (.all (.imp (.and (small 0) (covers 1 0))
    (.ex (.and (small 0) (.and (sub 0 2) (covers 0 1))))))

/-- The two Boolean operations get separate entries. The definition of
sethood as occurrence in some class is expanded everywhere. -/
def base : List Sentence :=
  [extensionality, pairing, setUnion, powerset, infinity, foundation,
   complement, binaryUnion, classUnion, localPairing, localUnion,
   localIntersection, unionMember, epsilonPairs, capture]

def separate (a : Fin n) :=
  every a (every a.succ (.imp (someIn 1 (.mem 0 1)) (.eq 1 0)))

def singleHit (x b : Fin n) :=
  someIn x (.and (.mem 0 b.succ) (every x.succ (.imp (.mem 0 b.succ.succ) (.eq 0 1))))

/-- A disjoint family of nonempty sets admits a transversal set. -/
def choice : Sentence :=
  .all (.imp (.and (small 0) (.and (every 0 (inhabited 0)) (separate 0)))
    (.ex (.and (small 0) (every 1 (singleHit 0 1)))))

def withChoice := choice :: base

end Hstar.Membership.Classes
