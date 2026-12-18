module

public import Hstar.Diffusion.Quadratic.Predicate
import Hstar.Diffusion.Quadratic.Mass

/-!
# Compiling order witnesses and extracting bounds on observations
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X I E : Type}

/-- One checked binary entry in a predicate table. -/
structure Witness (P : I → Set X) (f : X → X → X) (a : I) where
  gate : Gate I
  valid : gate.valid P
  sound : ∀ x y, gate.hits P x y → f x y ∈ P a

namespace Witness

variable {P : I → Set X} {f : X → X → X} {a : I}

def miss : Witness P f a where
  gate := .miss
  valid := trivial
  sound _ _ := False.elim

def best (s t : Witness P f a) : Witness P f a where
  gate := .best s.gate t.gate
  valid := ⟨s.valid, t.valid⟩
  sound x y h := Or.elim h (s.sound x y) (t.sound x y)

def disjoint (s t : Witness P f a)
    (h : ∀ x y, s.gate.hits P x y → ¬ t.gate.hits P x y) : Witness P f a where
  gate := .disjoint s.gate t.gate
  valid := ⟨s.valid, t.valid, h⟩
  sound x y h := Or.elim h (s.sound x y) (t.sound x y)

def rectangle (i j : I) (h : ∀ x ∈ P i, ∀ y ∈ P j, f x y ∈ P a) : Witness P f a where
  gate := .both i j
  valid := trivial
  sound x y hxy := h x hxy.1 y hxy.2

def compile (M : Algebra A B X) (P : I → Set X) (gen : I → A → Bool)
    (hg : ∀ i a, gen i a → M.gen a ∈ P i)
    (rules : ∀ i b, Witness P (M.op b) i) : PredicateTable M I where
  event := P
  gen := gen
  gen_sound := hg
  rule i b := (rules i b).gate
  valid i b := (rules i b).valid
  sound i b := (rules i b).sound

section Order

variable [Preorder X] {x y z : X}

/-- Only the comparison at the corner of the rectangle needs a graph proof. -/
def lower (i j : I) (hi : P i ⊆ Set.Iic x) (hj : P j ⊆ Set.Iic y)
    (ha : Set.Iic z ⊆ P a) (hf : ∀ u v, u ≤ x → v ≤ y → f u v ≤ f x y)
    (h : f x y ≤ z) : Witness P f a :=
  rectangle i j fun u hu v hv => ha ((hf u v (hi hu) (hj hv)).trans h)

def upper (i j : I) (hi : P i ⊆ Set.Ici x) (hj : P j ⊆ Set.Ici y)
    (ha : Set.Ici z ⊆ P a) (hf : ∀ u v, x ≤ u → y ≤ v → f x y ≤ f u v)
    (h : z ≤ f x y) : Witness P f a :=
  rectangle i j fun u hu v hv => ha (h.trans (hf u v (hi hu) (hj hv)))

end Order

def joinLower [SemilatticeSup X] {z : X} (h : P a = Set.Iic z) :
    Witness P (· ⊔ ·) a :=
  rectangle a a (by rw [h]; exact fun _ hx _ hy => sup_le hx hy)

def joinUpper [SemilatticeSup X] {z : X} (h : P a = Set.Ici z) :
    Witness P (· ⊔ ·) a where
  gate := .either a a
  valid := trivial
  sound x y hxy := by
    simp only [Gate.hits, h, Set.mem_Ici] at hxy ⊢
    exact hxy.elim (fun hx => hx.trans le_sup_left) (fun hy => hy.trans le_sup_right)

end Witness

namespace PredicateTable

variable {M : Algebra A B X} {T : PredicateTable M I} {G : Grammar A B}
  {N : ℕ} {v : I → ℝ}

/-- Observed atom probabilities from two order events. No meet closure,
independence of the two events, or injectivity of graph values is required. -/
theorem Floors.atom [PartialOrder X] (hv : T.Floors G N v) (i j : I) (a : X)
    (hi : T.event i = Set.Iic a) (hj : T.event j = Set.Ici a) (n : ℕ) (hn : N ≤ n) :
    max 0 (v i + v j - 1) ≤ (evolve G M n).mass a := by
  classical
  let u := evolve G M n
  apply max_le (Law.mass_nonneg _ _)
  rw [sub_le_iff_le_add]
  refine (add_le_add ((hv i).2 n hn) ((hv j).2 n hn)).trans ?_
  rw [hi, hj, Law.prob, Law.prob, Law.mass, ← Law.expect_add]
  refine le_trans ?_ (congrArg (_ + ·) (u.expect_const 1)).le
  rw [← Law.expect_add]
  apply Law.mono; intro x
  simp only [Set.mem_Iic, Set.mem_Ici]
  by_cases h : x = a
  · simp [h]
  by_cases hx : x ≤ a
  · simp [h, hx, show ¬ a ≤ x from fun ha => h (le_antisymm hx ha)]
  simp only [hx, h, ↓reduceIte]
  split <;> simp

/-- A singleton floor also bounds its limiting corpus probability. -/
theorem Floors.limit_lower (hv : T.Floors G N v) {μ : X → ℝ}
    (hμ : ∀ x, Filter.Tendsto (fun n => (evolve G M n).mass x)
      Filter.atTop (nhds (μ x))) (i : I) (a : X) (ha : T.event i = {a}) :
    v i ≤ μ a := by
  apply ge_of_tendsto (hμ a)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h := (hv i).2 n hn
  rw [ha] at h
  exact h

end PredicateTable

end Hstar.Diffusion.Quadratic
