module

public import Hstar.Oracle.OrbitMergeAdmit

/-! # The combinatory algebra of finite programs modulo all proved equalities
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open Hstar.Algebra
open UnaryHorn (computation closedPair)
local infixl:70 " ▹ " => Term.app

def base := computation.map law

variable {r : List Rule}
def congruence (r : List Rule) : Setoid Term :=
  ⟨fun x y => Derives r (.eq x y),Derives.refl,fun h => h.symm,fun h j => h.trans j⟩

abbrev Program (r : List Rule) := Quotient (congruence r)
def code (r : List Rule) (t : Term) : Program r := Quotient.mk (congruence r) t
theorem code_eq (x y : Term) : code r x = code r y ↔ Derives r (.eq x y) :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (congruence r) x y h⟩

variable (h : base ⊆ r)

include h in
theorem computes (p : Expr ℕ × Expr ℕ) (m : p ∈ computation) (σ : ℕ → Term) :
    Derives r (.eq (Expr.eval σ p.1) (Expr.eval σ p.2)) :=
  .fire (h (List.mem_map_of_mem m)) σ (fun _ i => by cases i)

@[instance_reducible] def algebra (h : base ⊆ r) : CombinatoryAlgebra (Program r) where
  app x y := Quotient.liftOn₂ x y (fun f t => code r (f ▹ t))
    (fun _ _ _ _ i j => (code_eq _ _).mpr (.ap i j))
  s := code r .s
  k := code r .k
  j := code r .j
  app_s x y z := Quotient.inductionOn₃ x y z fun f g t =>
    (code_eq _ _).mpr (computes h _ (List.Mem.head _) (fun i => [f,g,t][i]?.getD .k))
  app_k x y := Quotient.inductionOn₂ x y fun u v =>
    (code_eq _ _).mpr (computes h _ (.tail _ (.head _)) (fun i => [u,v][i]?.getD .k))

theorem denote_eq (x : Term) : @Algebra.denote (Program r) (algebra h) x = code r x := by
  let _ := algebra h
  induction x with
  | s | k | j => rfl
  | app f x i j =>
    change (Algebra.denote f : Program r) ⬝ Algebra.denote x = _
    rw [i,j]
    rfl

theorem sound_iff (x y : Term) : @Algebra.denote (Program r) (algebra h) x =
    @Algebra.denote (Program r) (algebra h) y ↔ Derives r (.eq x y) := by
  rw [denote_eq,denote_eq,code_eq]

def given (f : Fin 6 → Term × Term) := (List.ofFn f).map (fun p => law (closedPair p))

theorem given_iff (f : Fin 6 → Term × Term) :
    (∀ c ∈ given f, Admits r c) ↔ ∀ i,
      @Algebra.denote (Program r) (algebra h) (f i).1 =
      @Algebra.denote (Program r) (algebra h) (f i).2 := by
  simp only [sound_iff]
  constructor
  · intro e i
    have m : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact e _ (List.mem_map_of_mem m) (fun _ => .k) (fun _ j => by cases j)
  intro e c m σ _
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp j
  exact e i

end Mixed

end Hstar.Observation.Completion.Reflection
