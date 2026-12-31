module

public import Hstar.KernelQuote.Classifier
import Hstar.Oracle.WorkConservation
import Mathlib.Data.List.Sublists

/-! # Compressing a finite kernel table and preserving its judgments -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-! ## Compile a finite kernel matrix after projecting its rows and columns -/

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

/-! ## Find a shortest separating sublist by exhaustive search -/

namespace Table
variable {n m : Nat}

def choose {α : Type} (ok : List α → Bool) (d : List α) : List (List α) → List α
  | [] => d
  | x :: xs =>
    let y := choose ok d xs
    if ok x && decide (x.length < y.length) then x else y

theorem choose_spec {α : Type} (ok : List α → Bool) (d : List α) (h : ok d = true)
    (xs : List (List α)) :
    ok (choose ok d xs) = true ∧
      ∀ x ∈ xs, ok x = true → (choose ok d xs).length ≤ x.length := by
  induction xs with
  | nil => simp [choose,h]
  | cons x xs ih =>
    rw [choose]
    split
    · rename_i e
      obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp e
      refine ⟨k,?_⟩
      intro y hy v
      rcases List.mem_cons.mp hy with rfl | m
      · exact le_rfl
      exact (of_decide_eq_true l).le.trans (ih.2 _ m v)
    · rename_i e
      refine ⟨ih.1,?_⟩
      intro y hy v
      rcases List.mem_cons.mp hy with rfl | m
      · simpa [v] using e
      exact ih.2 _ m v

def project (A : Fin n → Bits m) (l : List (Fin m)) (x : Fin n) : Bits l.length :=
  fun k => A x (l.get k)

def Separates (A : Fin n → Bits m) (l : List (Fin m)) :=
  ∀ x y, project A l x = project A l y → A x = A y

instance (A : Fin n → Bits m) (l : List (Fin m)) : Decidable (Separates A l) := by
  unfold Separates project Bits
  infer_instance

def minimum (A : Fin n → Bits m) : List (Fin m) :=
  choose (fun l => decide (Separates A l)) (List.finRange m) (List.finRange m).sublists

theorem minimum_spec (A : Fin n → Bits m) :
    Separates A (minimum A) ∧
      ∀ l : List (Fin m), l.Sublist (List.finRange m) → Separates A l →
        (minimum A).length ≤ l.length := by
  have e : Separates A (List.finRange m) := by
    intro x y h
    funext k
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_finRange k)
    rw [← hj]
    exact congrFun h j
  have b := choose_spec (fun l => decide (Separates A l)) (List.finRange m)
    (decide_eq_true e) (List.finRange m).sublists
  exact ⟨of_decide_eq_true b.1,fun l hl s => b.2 l (List.mem_sublists.mpr hl) (decide_eq_true s)⟩

def compact (A : Fin n → Bits m) := project A (minimum A)

theorem compact_faithful (A : Fin n → Bits m) :
    Faithful A (compact A) (compact fun y x => A x y) := by
  rw [faithful_iff]
  exact ⟨(minimum_spec A).1,fun y v e x =>
    congrFun ((minimum_spec (fun y x => A x y)).1 y v e) x⟩

end Table

/-! ## A finite corpus compiler for both sides of host kernel acceptance -/

namespace Table
variable {n m : Nat}

def compiler (A : Fin n → Bits m) : Classifier :=
  train A (compact A) (compact fun y x => A x y)

def literal (A : Fin n → Bits m) (x : Fin n) := code (compact A x)

theorem compiler_spec {s : Bundle} (i : basis ⊆ s) (j : Certified s) (A : Fin n → Bits m)
    (x : Fin n) (y : Fin m) :
    Proves s ((compiler A).ask (literal A x) (literal (fun b a => A a b) y)) ↔
      A x y = true :=
  (trained _ _ _ i j).mpr (compact_faithful A) x y

theorem literal_equal {s : Bundle} (j : Certified s) (A : Fin n → Bits m) (x y : Fin n) :
    Proves s (.eq (literal A x) (literal A y)) ↔ A x = A y := by
  rw [literal,literal,proved _ _ j]
  exact ⟨(minimum_spec A).1 x y,fun e => funext fun k => congrFun e _⟩

variable (env : Lean.Kernel.Environment) (fuel depth : USize)
    (proofs : Fin n → Lean.Expr) (goals : Fin m → Lean.ConstantVal)

/-- Both arguments to the signed comparison have lost their entire original syntax. -/
theorem finite_kernel {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    let A := acceptMatrix env fuel depth proofs goals
    ∀ x y, Proves s ((compiler A).ask (literal A x) (literal (fun b a => A a b) y)) ↔
      accepts env fuel depth (goals y) (proofs x) = true :=
  compiler_spec i j _

end Table

/-! ## Exactness under arbitrary sound extensions of the Horn theory -/

variable {s : Bundle} {p : Claim}

/-- One sound ground extension suffices to expose every hidden false positive. -/
theorem add_truth (j : Certified s) (h : p.True) :
    ∃ t : Bundle, s ⊆ t ∧ Certified t ∧ Proves t p := by
  let f := ground ⟨[],p⟩
  refine ⟨f :: s,fun _ m => .tail _ m,?_,?_⟩
  · intro r m σ
    rcases List.mem_cons.mp m with rfl | k
    · exact fun _ => h
    exact j _ k σ
  exact .fire (c := f) (.head _) (fun _ => .k) (fun _ m => nomatch m)

/-- Characterize exactness for fixed source judgments under a moving target theory. -/
theorem robust_iff (j : Certified s) {α : Type} (P : α → Prop) (q : α → Claim) :
    (∀ t : Bundle, s ⊆ t → Certified t → ∀ x, Proves t (q x) ↔ P x) ↔
    (∀ x, P x → Proves s (q x)) ∧ (∀ x, (q x).True → P x) := by
  constructor
  · intro h
    refine ⟨fun x => (h s (fun _ m => m) j x).mpr,?_⟩
    intro x k
    obtain ⟨t,i,l,d⟩ := add_truth j k
    exact (h t i l x).mp d
  rintro ⟨a,b⟩ t i l x
  exact ⟨fun d => b x (d.sound l),fun h => Signed.lift i (a x h)⟩

/-- Each comparison generated by the finite compiler is semantically exact too. -/
theorem matrix_truth {n m : Nat} (A : Fin n → Table.Bits m) (x : Fin n) (y : Fin m) :
    ((Table.compiler A).ask (Table.literal A x) (Table.literal (fun b a => A a b) y)).True ↔
    A x y = true := by
  constructor
  · intro h
    obtain ⟨t,i,j,d⟩ := add_truth Table.basis_sound h
    exact (Table.compiler_spec i j A x y).mp d
  intro h
  exact ((Table.compiler_spec (fun _ m => m) Table.basis_sound A x y).mpr h).sound
    Table.basis_sound

end Hstar.KernelQuote
