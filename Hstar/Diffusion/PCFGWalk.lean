module

public import Hstar.Diffusion.LeafEdit
public import Hstar.ForMathlib.MarkovSearch
public import Hstar.ForMathlib.MarkovTilt
import Mathlib.Algebra.BigOperators.Field

/-!
# Grammar-weighted leaf edits on a finite syntax space

The proposal chooses a leaf and one of the two other primitive labels
uniformly. A proposal outside the chosen finite set is rejected. Metropolis
correction gives the law obtained by normalizing the grammar weights on that
set. The two selector wrappers give explicitly weighted transitions.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Term

/-- Enumerate the results of replacing one leaf by a different primitive. -/
def leafNeighbors : Term → Finset Term
  | .s => {.k, .j}
  | .k => {.s, .j}
  | .j => {.s, .k}
  | .app f x => (f.leafNeighbors.image (fun g => .app g x)) ∪
      (x.leafNeighbors.image (.app f))

theorem mem_leafNeighbors {lhs rhs : Term} : rhs ∈ lhs.leafNeighbors ↔ lhs.SingleLeafEdit rhs := by
  constructor
  · intro member
    induction lhs generalizing rhs with
    | s | k | j =>
      simp only [leafNeighbors, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> exact .leaf ⟨trivial, trivial, Term.noConfusion⟩
    | app f x ihf ihx =>
      simp only [leafNeighbors, Finset.mem_union, Finset.mem_image] at member
      rcases member with ⟨g, hg, rfl⟩ | ⟨y, hy, rfl⟩
      · exact (ihf hg).left x
      · exact (ihx hy).right f
  · intro edit
    induction edit with
    | @leaf lhs rhs h =>
      cases lhs <;> cases rhs <;> simp_all [leafNeighbors, IsLeaf]
    | left _ x ih =>
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun g => Term.app g x) ih)
    | right f _ ih =>
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem (Term.app f) ih)

theorem SingleLeafEdit.symm {lhs rhs : Term} (edit : lhs.SingleLeafEdit rhs) :
    rhs.SingleLeafEdit lhs := by
  induction edit with
  | leaf h => exact .leaf ⟨h.2.1, h.1, Ne.symm h.2.2⟩
  | left _ x ih => exact ih.left x
  | right f _ ih => exact ih.right f

theorem SingleLeafEdit.ne {lhs rhs : Term} (edit : lhs.SingleLeafEdit rhs) : lhs ≠ rhs := by
  induction edit with
  | leaf h => exact h.2.2
  | left _ _ ih => exact fun eq => ih (Term.app.inj eq).1
  | right _ _ ih => exact fun eq => ih (Term.app.inj eq).2

/-- Each leaf permits two replacements in the three-symbol alphabet. A
binary application tree has one more leaf than application nodes. -/
def leafChoices (t : Term) : ℕ := 2 * (t.appCount + 1)

theorem card_leafNeighbors (t : Term) : t.leafNeighbors.card = t.leafChoices := by
  induction t with
  | s | k | j => decide
  | app f x ihf ihx =>
    have disjoint : Disjoint (f.leafNeighbors.image (fun g => Term.app g x))
        (x.leafNeighbors.image (Term.app f)) := by
      refine Finset.disjoint_left.mpr fun t ht htx => ?_
      obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp ht
      obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp htx
      exact (mem_leafNeighbors.mp hg).ne (Term.app.inj (hgx.trans hfy.symm)).1.symm
    simp only [leafNeighbors, Finset.card_union_of_disjoint disjoint,
      Finset.card_image_of_injective f.leafNeighbors (fun _ _ h => (Term.app.inj h).1),
      Finset.card_image_of_injective x.leafNeighbors (fun _ _ h => (Term.app.inj h).2),
      ihf, ihx, leafChoices, appCount]
    omega

end Hstar.Term

namespace Hstar.Diffusion

/-- Positive weights of the four productions in the grammar of raw terms. -/
structure GrammarWeights where
  s : ℝ
  k : ℝ
  j : ℝ
  app : ℝ
  s_pos : 0 < s
  k_pos : 0 < k
  j_pos : 0 < j
  app_pos : 0 < app

namespace GrammarWeights

variable (G : GrammarWeights) {α β : Type*} [Fintype α] [Fintype β]

/-- Product of production weights over a raw term. -/
noncomputable def weight : Term → ℝ
  | .s => G.s
  | .k => G.k
  | .j => G.j
  | .app f x => G.app * (weight f * weight x)

theorem weight_pos (t : Term) : 0 < G.weight t := by
  induction t with
  | s => exact G.s_pos
  | k => exact G.k_pos
  | j => exact G.j_pos
  | app f x hf hx => exact mul_pos G.app_pos (mul_pos hf hx)

/-- The partition function of the chosen finite syntax space. -/
noncomputable def partition (read : α → Term) : ℝ := ∑ x, G.weight (read x)

theorem partition_pos [Nonempty α] (read : α → Term) : 0 < G.partition read :=
  Finset.sum_pos (fun x _ => G.weight_pos (read x)) Finset.univ_nonempty

/-- The grammar law on the chosen finite syntax space. -/
noncomputable def mass (read : α → Term) (x : α) : ℝ := G.weight (read x) / G.partition read

theorem mass_pos [Nonempty α] (read : α → Term) (x : α) : 0 < G.mass read x :=
  div_pos (G.weight_pos _) (G.partition_pos read)

theorem mass_sum [Nonempty α] (read : α → Term) : ∑ x, G.mass read x = 1 := by
  simp only [mass, ← Finset.sum_div]
  exact div_self (G.partition_pos read).ne'

end GrammarWeights

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The off-diagonal part of the proposal, including only edits whose result
belongs to the chosen finite space. -/
noncomputable def leafProposal (read : α → Term) (x y : α) : ℝ :=
  if read y ∈ (read x).leafNeighbors then ((read x).leafChoices : ℝ)⁻¹ else 0

private theorem leafChoices_pos (t : Term) : 0 < (t.leafChoices : ℝ) := by
  exact_mod_cast (show 0 < t.leafChoices by simp [Term.leafChoices])

omit [Fintype α] in
theorem leafProposal_nonneg (read : α → Term) (x y : α) : 0 ≤ leafProposal read x y := by
  unfold leafProposal
  split
  · exact inv_nonneg.mpr (leafChoices_pos _).le
  · exact le_rfl

omit [Fintype α] in
theorem leafProposal_symmetric (read : α → Term) (x y : α) :
    leafProposal read x y = leafProposal read y x := by
  by_cases h : read y ∈ (read x).leafNeighbors
  · have edit := Term.mem_leafNeighbors.mp h
    simp only [leafProposal, ite_eq_left h, ite_eq_left (Term.mem_leafNeighbors.mpr edit.symm),
      Term.leafChoices, Term.appCount_eq_of_singleLeafEdit edit]
  · have backwards : read x ∉ (read y).leafNeighbors := fun h' =>
      h (Term.mem_leafNeighbors.mpr (Term.mem_leafNeighbors.mp h').symm)
    simp only [leafProposal, ite_eq_right h, ite_eq_right backwards]

theorem leafProposal_row_le (read : α ↪ Term) (x : α) : ∑ y, leafProposal read x y ≤ 1 := by
  let allowed := Finset.univ.filter fun y => read y ∈ (read x).leafNeighbors
  have count : allowed.card ≤ (read x).leafChoices := calc
    _ = (allowed.map read).card := (Finset.card_map read).symm
    _ ≤ (read x).leafNeighbors.card := by
      apply Finset.card_le_card
      rintro _ hy
      obtain ⟨y, hmem, rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hmem).2
    _ = _ := Term.card_leafNeighbors _
  simp only [leafProposal, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact (div_le_iff₀ (leafChoices_pos _)).mpr (by rw [one_mul]; exact_mod_cast count)

namespace GrammarWeights

variable (G : GrammarWeights)

/-- The finite grammar-weighted walk with rejected proposals held in place. -/
noncomputable def leafWalk [Nonempty α] (read : α ↪ Term) : ReversibleChain α :=
  ReversibleChain.metropolis (G.mass read) (G.mass_pos read) (G.mass_sum read)
    (leafProposal read) (leafProposal_nonneg read) (leafProposal_symmetric read) (leafProposal_row_le read)

theorem leafWalk_mass [Nonempty α] (read : α ↪ Term) (x : α) :
    (G.leafWalk read).mass x = G.mass read x := rfl

/-- The finite grammar posterior assigns each state its production weight
times the exponential of its negative loss, divided by the total. -/
theorem tilt_leafWalk_mass [Nonempty α] (read : α ↪ Term) (loss : α → ℝ) (x : α) :
    ((G.leafWalk read).tilt loss).mass x =
      G.weight (read x) * Real.exp (-loss x) / ∑ y, G.weight (read y) * Real.exp (-loss y) := by
  change G.mass read x * Real.exp (-loss x) / (G.leafWalk read).mean (fun y => Real.exp (-loss y)) = _
  have normalizer : (G.leafWalk read).mean (fun y => Real.exp (-loss y)) =
      (∑ y, G.weight (read y) * Real.exp (-loss y)) / G.partition read := by
    simp only [ReversibleChain.mean, G.leafWalk_mass, mass, div_mul_eq_mul_div, Finset.sum_div]
  rw [normalizer, mass, div_mul_eq_mul_div, div_div_div_cancel_right₀ (G.partition_pos read).ne']

theorem leafWalk_flow_ne [Nonempty α] (read : α ↪ Term) {x y : α} (h : x ≠ y) :
    (G.leafWalk read).flow x y = min (G.mass read x) (G.mass read y) * leafProposal read x y :=
  ReversibleChain.metropolis_flow_ne _ _ _ _ _ _ _ h

/-- Put a selector in front of the two arguments of a witnessed edit. -/
def wrap (selector x y : Term) : Term := .app (.app selector x) y

/-- The extra production weight contributed by applying a selector to both arguments. -/
noncomputable def selectorFactor (selector : Term) : ℝ := G.app ^ 2 * G.weight selector

theorem weight_wrap (selector x y : Term) : G.weight (wrap selector x y) =
    G.selectorFactor selector * (G.weight x * G.weight y) := by
  simp only [wrap, weight, selectorFactor]
  ring

/-- The coefficient of the product of the two argument masses in a selector edit. -/
noncomputable def bridgeCoefficient (read : α → Term) (x y : α) : ℝ :=
  min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector) *
    G.partition read / ((wrap Term.firstSelector (read x) (read y)).leafChoices : ℝ)

/-- Exact stationary flow of the Metropolis edit between the two wrapped terms. -/
theorem selector_flow_eq [Nonempty α] (read : α ↪ Term) (x y : α) {u v : α}
    (left : read u = wrap Term.firstSelector (read x) (read y))
    (right : read v = wrap Term.secondSelector (read x) (read y)) :
    (G.leafWalk read).flow u v = G.bridgeCoefficient read x y * G.mass read x * G.mass read y := by
  have edit : (read u).SingleLeafEdit (read v) := by
    rw [left, right]
    exact (Term.selector_leafEdit.left (read x)).left (read y)
  have proposal : leafProposal read u v = ((wrap Term.firstSelector (read x) (read y)).leafChoices : ℝ)⁻¹ := by
    rw [leafProposal, ite_eq_left (Term.mem_leafNeighbors.mpr edit), left]
  rw [G.leafWalk_flow_ne read (fun eq => edit.ne (congrArg read eq)), proposal]
  simp only [mass, left, right, weight_wrap, min_div_div_right (G.partition_pos read).le,
    ← min_mul_of_nonneg _ _ (mul_nonneg (G.weight_pos _).le (G.weight_pos _).le), bridgeCoefficient]
  field_simp [(G.partition_pos read).ne', (leafChoices_pos _).ne']

/-- The wrapper contributes five applications and thus a total of six
leaves in addition to the two argument application counts. -/
theorem wrapped_leafChoices (x y : Term) : (wrap Term.firstSelector x y).leafChoices =
    2 * (x.appCount + y.appCount + 6) := by
  simp only [wrap, Term.firstSelector, Term.leafChoices, Term.appCount]
  omega

theorem selectorFactors_eq :
    G.selectorFactor Term.firstSelector = G.app ^ 5 * G.s ^ 2 * G.k ^ 2 ∧
      G.selectorFactor Term.secondSelector = G.app ^ 5 * G.s * G.k ^ 3 := by
  constructor <;> simp only [selectorFactor, Term.firstSelector, Term.secondSelector, weight] <;> ring

/-- A common application budget gives a uniform coefficient for all
selector edits that fit. -/
theorem bridgeCoefficient_ge_of_budget [Nonempty α] (read : α → Term) (budget : ℕ) (x y : α)
    (fits : (read x).appCount + (read y).appCount + 5 ≤ budget) :
    min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector) *
      G.partition read / (2 * (budget + 1) : ℝ) ≤ G.bridgeCoefficient read x y := by
  have factor_pos (selector : Term) : 0 ≤ G.selectorFactor selector :=
    mul_nonneg (sq_nonneg _) (G.weight_pos selector).le
  apply div_le_div_of_nonneg_left (mul_nonneg (le_min (factor_pos _) (factor_pos _))
    (G.partition_pos read).le) (leafChoices_pos _)
  rw [wrapped_leafChoices]
  exact_mod_cast (show 2 * ((read x).appCount + (read y).appCount + 6) ≤ 2 * (budget + 1) by omega)

omit [Fintype α] [Fintype β] in
/-- A finite syntax space covering the budget contains both required
wrappers. An exact classification on that space certifies their class labels. -/
theorem selector_pair_available_of_budget {D : Type*} (read : α → Term) (q : α → β)
    (classOf : Term → D) (label : β → D) (injective : Function.Injective label)
    (agrees : ∀ z, label (q z) = classOf (read z)) (sound : ∀ {lhs rhs}, Step lhs rhs → classOf lhs = classOf rhs)
    (budget : ℕ) (covers : ∀ t, t.appCount ≤ budget → ∃ z, read z = t) (x y : α)
    (fits : (read x).appCount + (read y).appCount + 5 ≤ budget) :
    ∃ u v, read u = wrap Term.firstSelector (read x) (read y) ∧
      read v = wrap Term.secondSelector (read x) (read y) ∧ q u = q x ∧ q v = q y := by
  have reduce {lhs rhs : Term} (h : Reduces lhs rhs) : classOf lhs = classOf rhs := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (sound step)
  have firstFits : (wrap Term.firstSelector (read x) (read y)).appCount ≤ budget := by
    simp only [wrap, Term.firstSelector, Term.appCount]
    omega
  have secondFits : (wrap Term.secondSelector (read x) (read y)).appCount ≤ budget := by
    simp only [wrap, Term.secondSelector, Term.appCount]
    omega
  obtain ⟨u, hu⟩ := covers _ firstFits
  obtain ⟨v, hv⟩ := covers _ secondFits
  refine ⟨u, v, hu, hv, injective ?_, injective ?_⟩
  · rw [agrees, agrees, hu]
    exact reduce (Term.firstSelector_apply _ _)
  · rw [agrees, agrees, hv]
    exact reduce (Term.secondSelector_apply _ _)

/-- The raw grammar mass of a set of eligible representatives. -/
noncomputable def eligibleMass (read : α → Term) (eligible : Finset α) : ℝ :=
  ∑ x ∈ eligible, G.mass read x

/-- Sum the flows over a Cartesian product of eligible representatives.
The two arguments are recoverable from the first wrapped endpoint, so
distinct argument pairs yield distinct directed witness edges. -/
theorem quotient_selector_flow_ge [Nonempty α] (read : α ↪ Term) (q : α → β)
    (hq : Function.Surjective q) (a b : β) (left right : Finset α) (c : ℝ)
    (available : ∀ x ∈ left, ∀ y ∈ right, ∃ u v,
      read u = wrap Term.firstSelector (read x) (read y) ∧
      read v = wrap Term.secondSelector (read x) (read y) ∧ q u = a ∧ q v = b)
    (coefficient : ∀ x ∈ left, ∀ y ∈ right, c ≤ G.bridgeCoefficient read x y) :
    c * G.eligibleMass read left * G.eligibleMass read right ≤
      ((G.leafWalk read).quotient q hq).flow a b := by
  classical
  let pairs := left ×ˢ right
  let valid (e w : α × α) : Prop :=
    read w.1 = wrap Term.firstSelector (read e.1) (read e.2) ∧
    read w.2 = wrap Term.secondSelector (read e.1) (read e.2) ∧ q w.1 = a ∧ q w.2 = b
  have existsWitness (e : α × α) (he : e ∈ pairs) : ∃ w, valid e w := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp he
    obtain ⟨u, v, hu, hv, hqa, hqb⟩ := available e.1 hx e.2 hy
    exact ⟨(u, v), hu, hv, hqa, hqb⟩
  let witness (e : α × α) := if he : e ∈ pairs then Classical.choose (existsWitness e he) else e
  have spec (e : α × α) (he : e ∈ pairs) : valid e (witness e) := by
    simpa [witness, he] using Classical.choose_spec (existsWitness e he)
  have distinct : Set.InjOn witness (pairs : Set (α × α)) := by
    intro e he e' he' eq
    have wrapped := (spec e he).1.symm.trans
      ((congrArg (fun w => read w.1) eq).trans (spec e' he').1)
    exact Prod.ext (read.injective (Term.app.inj (Term.app.inj wrapped).1).2)
      (read.injective (Term.app.inj wrapped).2)
  calc
    _ = ∑ e ∈ pairs, c * G.mass read e.1 * G.mass read e.2 := by
      rw [Finset.sum_product]
      unfold eligibleMass
      rw [Finset.mul_sum left _ c, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ ≤ ∑ e ∈ pairs, (G.leafWalk read).flow (witness e).1 (witness e).2 := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hu, hv, _, _⟩ := spec e he
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp he
      rw [G.selector_flow_eq read e.1 e.2 hu hv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (coefficient e.1 hx e.2 hy) (G.mass_pos read _).le) (G.mass_pos read _).le
    _ = ∑ w ∈ pairs.image witness, (G.leafWalk read).flow w.1 w.2 :=
      (Finset.sum_image (f := fun w : α × α => (G.leafWalk read).flow w.1 w.2) distinct).symm
    _ ≤ _ := (G.leafWalk read).sum_flow_le_quotient_flow q hq a b _ (by
      intro w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      exact (spec e he).2.2)

/-- Uniform eligible mass and coefficient bounds give a lower bound on the
quotient flow by a multiple of independent redraw flow. -/
theorem quotient_flow_lower_bound_of_selector_coverage [Nonempty α]
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q) (eligible : β → Finset α)
    {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (coverage : ∀ a, ρ * ((G.leafWalk read).quotient q hq).mass a ≤ G.eligibleMass read (eligible a))
    (available : ∀ a b, a ≠ b → ∀ x ∈ eligible a, ∀ y ∈ eligible b, ∃ u v,
      read u = wrap Term.firstSelector (read x) (read y) ∧
      read v = wrap Term.secondSelector (read x) (read y) ∧ q u = a ∧ q v = b)
    (coefficient : ∀ a b, a ≠ b → ∀ x ∈ eligible a, ∀ y ∈ eligible b,
      c ≤ G.bridgeCoefficient read x y) :
    let chain := (G.leafWalk read).quotient q hq
    ∀ a b, a ≠ b → c * ρ ^ 2 * chain.mass a * chain.mass b ≤ chain.flow a b := by
  intro chain a b different
  calc
    _ = c * (ρ * chain.mass a) * (ρ * chain.mass b) := by ring
    _ ≤ c * G.eligibleMass read (eligible a) * G.eligibleMass read (eligible b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (coverage a) hc) (coverage b)
        (mul_nonneg hρ (chain.mass_pos b).le)
        (mul_nonneg hc ((mul_nonneg hρ (chain.mass_pos a).le).trans (coverage a)))
    _ ≤ _ := G.quotient_selector_flow_ge read q hq a b (eligible a) (eligible b) c
      (available a b different) (coefficient a b different)

/-- Uniform eligible mass and coefficient bounds give a spectral gap and an
upper bound on the mean time to any nonempty target in the quotient. -/
theorem quotient_search_bounds_of_selector_coverage [Nonempty α] [DecidableEq β]
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q) (eligible : β → Finset α)
    {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (small : c * ρ ^ 2 ≤ 1)
    (coverage : ∀ a, ρ * ((G.leafWalk read).quotient q hq).mass a ≤ G.eligibleMass read (eligible a))
    (available : ∀ a b, a ≠ b → ∀ x ∈ eligible a, ∀ y ∈ eligible b, ∃ u v,
      read u = wrap Term.firstSelector (read x) (read y) ∧
      read v = wrap Term.secondSelector (read x) (read y) ∧ q u = a ∧ q v = b)
    (coefficient : ∀ a b, a ≠ b → ∀ x ∈ eligible a, ∀ y ∈ eligible b,
      c ≤ G.bridgeCoefficient read x y) :
    let chain := (G.leafWalk read).quotient q hq
    ((c * ρ ^ 2 : ℝ) : EReal) ≤ chain.spectralGap ∧
      ∀ target : Finset β, target.Nonempty → ∀ a,
        chain.hittingTime target a ≤ (c * ρ ^ 2 * ∑ b ∈ target, chain.mass b)⁻¹ := by
  let chain := (G.leafWalk read).quotient q hq
  have lower := G.quotient_flow_lower_bound_of_selector_coverage read q hq eligible
    hc.le hρ.le coverage available coefficient
  exact ⟨chain.le_spectralGap_of_flow_lower_bound _ lower, fun target htarget a =>
    chain.hittingTime_le_of_flow_lower_bound target (mul_pos hc (pow_pos hρ _)) small htarget lower a⟩

end GrammarWeights
end Hstar.Diffusion
