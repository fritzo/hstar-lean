module

public import Hstar.Oracle.ChurchBinary
import Hstar.Oracle.AuditPrograms

/-! # A finite observation isolating one binary word from all others at once -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
open scoped Algebra
open Work
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "P" => Term.pair
local notation "Z" => Term.bottom
local notation "T" => Term.top
variable {A : Type} [CombinatoryAlgebra A] {u v : List Bool}
local notation "V(" t ")" => (Algebra.denote t : A)

def seed := K ▹ (K ▹ K)
def zero := K ◆ Term.c ▹ P ▹ Z
def one := K ◆ P ▹ Z
def label (f : Term) := f ▹ seed ▹ zero ▹ one

def test : List Bool → List Term
  | [] => [T,Z]
  | false :: w => Z :: K :: test w
  | true :: w => Z :: (K ▹ I) :: test w

def args (w : List Bool) := seed :: zero :: one :: test w

def observe (x : A) (l : List Term) := l.foldl (fun f t => f ⬝ V(t)) x

theorem nil : V(label (code [])) = V(K) := by
  simp only [label,code,seed,Audit.act,Algebra.identity_apply,Algebra.k_apply]

theorem left (u : List Bool) :
    V(label (code (false :: u))) = V(K) ⬝ (V(P) ⬝ V(label (code u)) ⬝ V(Z)) := by
  rw [label,code,Audit.act,Audit.act,Audit.act,Audit.compose,bit,Audit.act,Algebra.s_apply,
    Algebra.b_apply,zero,Audit.compose,Audit.act,Audit.act,Algebra.c_apply]
  rfl

theorem right (u : List Bool) :
    V(label (code (true :: u))) = V(K) ⬝ (V(P) ⬝ V(Z) ⬝ V(label (code u))) := by
  rw [label,code,Audit.act,Audit.act,Audit.act,Audit.compose,bit,Audit.act,Algebra.b_apply,
    Audit.act,Algebra.s_apply,Algebra.identity_apply,one,Audit.compose,Audit.act]
  rfl

variable (b : Audit.Base A)
include b

theorem absorb (l : List Term) : observe V(Z) l = V(Z) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change observe (V(Z) ⬝ V(x)) l = _
    rw [b.bot,ih]

theorem exact_test (u v : List Bool) :
    observe V(label (code u)) (test v) = if u = v then V(T) else V(Z) := by
  induction v generalizing u with
  | nil =>
    change V(label (code u)) ⬝ V(T) ⬝ V(Z) = _
    match u with
    | [] => rw [nil,Algebra.k_apply,ite_eq_left rfl]
    | false :: u => simp only [left,Algebra.k_apply,Algebra.pair_apply,b.bot,List.cons_ne_nil,ite_false]
    | true :: u => simp only [right,Algebra.k_apply,Algebra.pair_apply,b.bot,List.cons_ne_nil,ite_false]
  | cons y v ih =>
    cases y
    · change observe (V(label (code u)) ⬝ V(Z) ⬝ V(K)) (test v) = _
      match u with
      | [] => simp [nil,absorb b]
      | false :: u => simp [left,ih]
      | true :: u => simp [right,absorb b]
    · change observe (V(label (code u)) ⬝ V(Z) ⬝ V(K ▹ I)) (test v) = _
      match u with
      | [] => simp [nil,absorb b]
      | false :: u => simp [left,Audit.act,absorb b]
      | true :: u => simp [right,Audit.act,ih]

theorem result (u v : List Bool) :
    observe V(code u) (args v) = if u = v then V(T) else V(Z) :=
  exact_test b u v

omit b in
theorem applied (x : Term) (l : List Term) :
    V(Development.spine x l) = observe V(x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih (x ▹ y)

omit b in
theorem equation {s : Bundle} (d : Work.Direct.equations ⊆ s) (u v : List Bool) :
    Proves s (.eq (Development.spine (code u) (args v)) (if u = v then T else Z)) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  rw [applied,result Audit.open_base]
  split <;> rfl

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
