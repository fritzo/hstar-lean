module

public import Hstar.KernelQuote.Classifier
public import Hstar.KernelQuote.Replay

/-! # Compile a finite kernel matrix after projecting its rows and columns -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

variable {r c : Nat} (A : Fin r → Fin c → Bool)
    (p : Fin r → Bits n) (q : Fin c → Bits m)

/-- Store the images of the successes only. -/
def entries : List (Bits n × Bits m) :=
  (List.finRange r).flatMap fun x =>
    ((List.finRange c).filter (A x)).map fun y => (p x, q y)

def train := classifier (entries A p q).dedup

theorem present (u : Bits n) (v : Bits m) :
    (u,v) ∈ entries A p q ↔ ∃ x y, A x y = true ∧ p x = u ∧ q y = v := by
  simp [entries]

def Faithful : Prop :=
  ∀ x y u v, p x = p u → q y = q v → A x y = true → A u v = true

theorem trained {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    (∀ x y, Proves s ((train A p q).ask (code (p x)) (code (q y))) ↔ A x y = true) ↔
      Faithful A p q := by
  constructor
  · exact fun h => (recover i j p q (fun x y => A x y = true)).mp ⟨_,h⟩
  intro h x y
  rw [train,classified i j,List.mem_dedup,present]
  exact ⟨fun ⟨u,v,e,a,b⟩ => h u v x y a b e,fun e => ⟨x,y,e,rfl,rfl⟩⟩

theorem faithful_iff : Faithful A p q ↔
    (∀ x u, p x = p u → A x = A u) ∧
    (∀ y v, q y = q v → ∀ x, A x y = A x v) := by
  have bitEq {a b : Bool} (e : a = true → b = true) (f : b = true → a = true) : a = b := by
    cases a <;> cases b <;> simp_all
  constructor
  · intro h
    exact ⟨fun x u a => funext fun y =>
      bitEq (h x y u y a rfl) (h u y x y a.symm rfl),
      fun y v b x => bitEq (h x y x v rfl b) (h x v x y rfl b.symm)⟩
  rintro ⟨h,k⟩ x y u v a b e
  rwa [← k y v b u,← h x u a]

/-- The unpruned answer sets always satisfy the criterion. -/
theorem full : Faithful A A (fun y x => A x y) := by
  rw [faithful_iff]
  exact ⟨fun _ _ => id,fun _ _ h x => congrFun h x⟩

variable (env : Lean.Kernel.Environment) (fuel depth : USize)
    (proofs : Fin r → Lean.Expr) (goals : Fin c → Lean.ConstantVal)

def acceptMatrix (x : Fin r) (y : Fin c) : Bool :=
  accepts env fuel depth (goals y) (proofs x)

theorem kernel_matrix {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    (∀ x y, Proves s ((train (acceptMatrix env fuel depth proofs goals) p q).ask
        (code (p x)) (code (q y))) ↔ accepts env fuel depth (goals y) (proofs x) = true) ↔
      Faithful (acceptMatrix env fuel depth proofs goals) p q :=
  trained _ _ _ i j

end Table

end Hstar.KernelQuote
