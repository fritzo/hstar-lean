module

public import Hstar.Diffusion.Quadratic.SKJCertificate
public import Hstar.Diffusion.Quadratic.PredicateLimit
public import Hstar.Diffusion.Quadratic.Absorption

/-!
# Four predicates for application and join on an ordered combinatory algebra
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Hstar.Algebra Filter Topology

/-- The head event ensures that applying this head to any argument gives
an eraser. The empty event records no right erasure for application. -/
inductive SKJEvent where
  | empty | top | head | eraser
  deriving DecidableEq

namespace SKJEvent

variable {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]

def meaning (D : Type) [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D] :
    SKJEvent → Set D
  | empty => ∅
  | top => {Top.top}
  | head => {x | x = Top.top ∨ x = ⊥ ∨ x = CombinatoryAlgebra.k}
  | eraser => leftErasers (skjAlgebra D) .app

def gen : SKJEvent → SKJGen → Bool
  | top, .top | head, .top | head, .bot | head, .k | eraser, .top | eraser, .bot => true
  | _, _ => false

def rule : SKJEvent → SKJOp → Gate SKJEvent
  | empty, _ => .miss
  | top, .app | head, .app => .left top
  | top, .join | head, .join => .either top top
  | eraser, .app => .left head
  | eraser, .join => .best (.either top top) (.both eraser eraser)

def l : SKJOp → SKJEvent
  | .app => eraser
  | .join => top

def r : SKJOp → SKJEvent
  | .app => empty
  | .join => top

variable (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hb : ∀ x : D, (⊥ : D) ⬝ x = ⊥)

include ht hb in
theorem head_erase (x : D) (hx : x ∈ meaning D head) (y : D) :
    x ⬝ y ∈ meaning D eraser := by
  change ∀ z w, x ⬝ y ⬝ z = x ⬝ y ⬝ w
  rcases hx with rfl | rfl | rfl <;> simp [ht, hb, CombinatoryAlgebra.app_k]

def table (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hb : ∀ x : D, (⊥ : D) ⬝ x = ⊥) :
    PredicateTable (skjAlgebra D) SKJEvent where
  event := meaning D
  gen := gen
  rule := rule
  gen_sound i a h := by
    cases i <;> cases a <;> first | contradiction | simp [meaning, skjAlgebra, leftErasers, ht, hb]
  valid i b := by cases i <;> cases b <;> trivial
  sound i b x y h := by
    cases i with
    | empty => cases b <;> contradiction
    | top | head =>
      cases b <;> simp only [rule, Gate.hits, meaning, Set.mem_singleton_iff] at h
      all_goals first
        | subst x; simp [skjAlgebra, ht, meaning]
        | rcases h with rfl | rfl <;> simp [skjAlgebra, meaning]
    | eraser =>
      cases b with
      | app => exact head_erase ht hb x h y
      | join =>
        simp only [rule, Gate.hits] at h
        rcases h with h | ⟨hx, hy⟩
        · simp only [meaning, Set.mem_singleton_iff] at h
          rcases h with rfl | rfl <;> simp [meaning, leftErasers, skjAlgebra, ht]
        · intro z w
          change (x ⊔ y) ⬝ z = (x ⊔ y) ⬝ w
          unfold Hstar.Algebra.app
          rw [OrderedAlgebra.sup_app, OrderedAlgebra.sup_app]
          exact congrArg₂ (· ⊔ ·) (hx z w) (hy z w)

theorem erasers : (table ht hb).Erasers l r where
  left b x h := by
    cases b
    · exact h
    · change x = Top.top at h
      subst x
      simp [skjAlgebra]
  right b y h := by
    cases b
    · exact False.elim h
    · change y = Top.top at h
      subst y
      simp [skjAlgebra]

def nodes : SKJEvent → Finset SKJNode
  | empty => ∅
  | top => {.top}
  | head => {.top, .bot, .k}
  | eraser => skjAppErasers

def seed (G : Grammar SKJGen SKJOp) (N : ℕ) (i : SKJEvent) : ℝ :=
  ∑ e ∈ nodes i, (skjEGraph D ht hb).iter G N e

theorem seed_sound (G : Grammar SKJGen SKJOp) (N : ℕ) :
    (table ht hb).Floors G N (seed ht hb G N) := by
  apply (table ht hb).graph G (skjEGraph D ht hb) N nodes
  intro i e h
  cases i <;> cases e <;> simp [nodes, skjAppErasers] at h
  all_goals simp [table, meaning, leftErasers, skjEGraph, SKJNode.val,
    skjAlgebra, ht, hb, CombinatoryAlgebra.app_k]

/-- Any graph or other sound seed can be used in place of the ten nodes. -/
theorem certify (G : Grammar SKJGen SKJOp) {N : ℕ} {v : SKJEvent → ℝ}
    (hv : (table ht hb).Floors G N v) (k : ℕ) (hp : 0 < G.p) (hl : G.p < 1)
    (hs : PredicateTable.rate G l r ((table ht hb).iter G v k) < 1) :
    BoundedEntropy G (skjAlgebra D) ∧
    ∃ μ : D → ℝ, (∀ x, Tendsto (fun n => (evolve G (skjAlgebra D) n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  have : Finite SKJOp := Finite.of_surjective (fun b : Bool => if b then SKJOp.app else .join)
    (by rintro (_|_) <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩)
  exact (erasers ht hb).certify hv k hp hl hs

end SKJEvent

end Hstar.Diffusion.Quadratic
