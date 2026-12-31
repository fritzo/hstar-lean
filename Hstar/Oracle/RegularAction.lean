module

public import Mathlib.Algebra.Group.Action.Defs
public import Hstar.Oracle.ActionTuples
import Hstar.Oracle.ReindexLaws

/-! # Every explicitly finite monoid acts on all programs by reindexing -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
variable {m n l : ℕ} {s : Bundle}

variable {M : Type*} [Monoid M] {X : Type*} [MulAction M X]

/-- Supply a finite enumeration, with inverse, of the monoid. -/
def shift (e : Fin n ≃ M) (a : M) (i : Fin n) := e.symm (e i * a)

def act (e : Fin n ≃ M) (a : M) := select (shift e a)

def orbit (e : Fin n ≃ M) (p : X → Term) (x : X) := tuple (fun i => p (e i • x))

def extract (e : Fin n ≃ M) := read (e.symm 1)

variable (d : Direct.equations ⊆ s) (e : Fin n ≃ M)
include d

theorem unit : Proves s (.eq (act e 1) I) := by
  have h : shift e 1 = id := by funext i; simp [shift]
  rw [act,h]
  exact identity d _

theorem multiply (a b : M) :
    Proves s (.eq (act e a ◆ act e b) (act e (a * b))) := by
  have h : shift e (a * b) = shift e b ∘ shift e a := by
    funext i
    simp [shift,mul_assoc]
  rw [act,act,act,h]
  exact compose d ..

theorem transport (p : X → Term) (a : M) (x : X) :
    Proves s (.eq (act e a ▹ orbit e p x) (orbit e p (a • x))) := by
  have h : (fun i => p (e i • (a • x))) = (fun i => p (e i • x)) ∘ shift e a := by
    funext i
    simp [shift,mul_smul]
  rw [orbit,orbit,h]
  exact permute d ..

theorem recover (p : X → Term) (x : X) :
    Proves s (.eq (extract e ▹ orbit e p x) (p x)) := by
  have h := component d (e.symm 1) (fun i => p (e i • x))
  unfold extract orbit
  simpa only [Equiv.apply_symm_apply,one_smul] using h

theorem observe (a : M) :
    Proves s (.eq (extract e ◆ act e a) (read (e.symm a))) := by
  have h := coordinate d (e.symm 1) (shift e a)
  have k : shift e a (e.symm 1) = e.symm a := by simp [shift]
  rwa [k] at h

end Hstar.Observation.Completion.Reflection.Work.Action
