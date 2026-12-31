module

public import Hstar.Oracle.ChurchOperator
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.ChurchOperatorOrder

/-! # Two small programs freely generate a monoid of incomparable elements -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n}
namespace Native
open Folds
variable {f g : Folds.Product sig}
namespace Binary
open scoped Algebra
local notation "B" => Term.b
local notation "S" => Term.s
local notation "V(" t ")" => (Algebra.denote t : A)

def letters : Signature 2 := fun _ => 1

def letter (c : Bool) : Folds.Op letters := fun A a =>
  let f : A → A := if c then a 2 else a 1
  f (a 0)

theorem valid (c : Bool) : Natural (letter c) := by
  intro A D a b g h
  have z : g (a 0) = b 0 := h 0
  cases c
  · have k : ∀ x : A, g (a 1 x) = b 1 (g x) := h 1
    exact (k (a 0)).trans (congrArg (b 1) z)
  · have k : ∀ x : A, g (a 2 x) = b 2 (g x) := h 2
    exact (k (a 0)).trans (congrArg (b 2) z)

def word : List Bool → Folds.Op letters
  | [] => hole letters
  | c :: cs => Folds.compose (letter c) (word cs)

theorem natural (cs : List Bool) : Natural (word cs) := by
  induction cs with
  | nil => exact hole_natural _
  | cons c cs ih => exact (valid c).compose ih

def constructors : Folds.Algebra letters (List Bool) :=
  fun i => List.cons (decide (i.val = 1))

theorem read (cs : List Bool) :
    word cs (List Bool) (Folds.insert [] constructors) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c
    · exact congrArg (List.cons false) ih
    · exact congrArg (List.cons true) ih

theorem injective {u v : List Bool} (i : word u = word v) : u = v :=
  (read u).symm.trans ((congrArg (fun f : Folds.Op letters =>
    f (List Bool) (Folds.insert [] constructors)) i).trans (read v))

def bit : Bool → Term
  | false => S ▹ B
  | true => B ▹ (S ▹ I)

def code : List Bool → Term
  | [] => I
  | c :: cs => bit c ◆ code cs

theorem bit_value [CombinatoryAlgebra A] (e : Background.Extensional A) (c : Bool) :
    V(operator (letter c)) = V(bit c) := by
  apply e; intro x
  apply e; intro y
  apply e; intro z
  let a : Fin 2 → A := Fin.cases y (Fin.cases z Fin.elim0)
  apply (operator_at (valid c) a x).trans
  cases c
  · rw [bit,Audit.act,Algebra.s_apply,Algebra.b_apply]
    rfl
  · rw [bit,Audit.act,Algebra.b_apply,Audit.act,Algebra.s_apply,Algebra.identity_apply]
    rfl

theorem spelling [CombinatoryAlgebra A] (e : Background.Extensional A) (u : List Bool) :
    V(operator (word u)) = V(code u) := by
  induction u with
  | nil => exact unit letters e
  | cons c cs ih =>
    rw [word,preserve (valid c) (natural cs) e,code,Term.comp,Term.comp]
    simp only [Audit.act,bit_value e,ih]

theorem represents (d : Work.Direct.equations ⊆ s) (u : List Bool) :
    Proves s (.eq (operator (word u)) (code u)) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact spelling Audit.open_base.ext u

variable {u v : List Bool}

theorem different (d : Background.rules ⊆ s) (i : u ≠ v) :
    Proves s (.nle (code u) (code v)) := by
  have k : Work.Direct.equations ⊆ s := fun _ h => d (List.mem_append_left _ h)
  exact .nle (reject_operator d (natural u) (natural v) (i ∘ injective))
    (represents k u) (represents k v)

theorem order : DataTerms.value (code u) ≤ DataTerms.value (code v) ↔ u = v := by
  constructor
  · exact fun h => Classical.byContradiction fun i =>
      (different (List.Subset.refl _) i).sound Background.certified h
  rintro rfl
  exact le_rfl

theorem concatenation (u v : List Bool) : word (u ++ v) = Folds.compose (word u) (word v) := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,word,ih,word]
    rfl

theorem append (d : Work.Direct.equations ⊆ s) (u v : List Bool) :
    Proves s (.eq (code (u ++ v)) (code u ◆ code v)) := by
  have h := (represents d (u ++ v)).symm
  rw [concatenation] at h
  exact .trans h (.trans (composition d (natural u) (natural v))
    (.ap (.ap (.refl _) (represents d u)) (represents d v)))

end Binary
end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
