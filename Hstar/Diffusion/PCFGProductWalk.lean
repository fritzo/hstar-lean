module

public import Hstar.Diffusion.PCFGWalk
public import Hstar.Diffusion.ChurchProductWalk
import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovMixing

/-!
# Grammar-weighted walks on Church tuples

A finite grammar slice keeps both selector variants in every field.
Every state has the same number of leaves. With equal weights for the
two primitive labels used in a selector edit, the grammar law on these
distinct representatives is the fair product law.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion

open ReversibleChain Observation

/-- Grammar weight outside the editable slot of a Church tuple. -/
noncomputable def tupleContextWeight (G : GrammarWeights) : Term.TupleContext → ℝ
  | .hole => 1
  | .left c t | .right t c => G.app ^ 2 * G.weight Term.pair * G.weight t * tupleContextWeight G c

theorem weight_tupleContext_fill (G : GrammarWeights) (c : Term.TupleContext) (t : Term) :
    G.weight (c.fill t) = tupleContextWeight G c * G.weight t := by
  induction c with
  | hole => simp only [Term.TupleContext.fill, tupleContextWeight, one_mul]
  | left c u ih | right u c ih =>
    simp only [Term.TupleContext.fill, tupleContextWeight, GrammarWeights.weight, ih]
    ring

/-- A contextual selector edit pays for the second argument and the
selector productions. The common context cancels relative to the mass
of its unwrapped source representative. -/
theorem slot_selector_flow_eq (G : GrammarWeights) {α : Type*} [Fintype α] [Nonempty α]
    (read : α ↪ Term) (c : Term.TupleContext) (x y : Term) (source u v : α)
    (base : read source = c.fill x)
    (left : read u = c.fill (GrammarWeights.wrap Term.firstSelector x y))
    (right : read v = c.fill (GrammarWeights.wrap Term.secondSelector x y)) :
    (G.leafWalk read).flow u v =
      (min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector) * G.weight y) *
        G.mass read source / ((read u).leafChoices : ℝ) := by
  have edit : (read u).SingleLeafEdit (read v) := by
    rw [left, right]
    exact c.singleLeafEdit ((Term.selector_leafEdit.left x).left y)
  have factors (selector : Term) : G.weight (c.fill (GrammarWeights.wrap selector x y)) =
      (G.selectorFactor selector * G.weight y) * G.weight (c.fill x) := by
    rw [weight_tupleContext_fill, weight_tupleContext_fill, G.weight_wrap]
    ring
  have p (selector : Term) : G.weight (c.fill (GrammarWeights.wrap selector x y)) / G.partition read =
      (G.selectorFactor selector * G.weight y) * G.mass read source := by
    rw [factors, GrammarWeights.mass, base, mul_div_assoc]
  rw [G.leafWalk_flow_ne read (fun eq => edit.ne (congrArg read eq)), leafProposal,
    ite_eq_left (Term.mem_leafNeighbors.mpr edit)]
  have massU : G.mass read u = (G.selectorFactor Term.firstSelector * G.weight y) * G.mass read source := by
    rw [GrammarWeights.mass, left]
    exact p _
  have massV : G.mass read v = (G.selectorFactor Term.secondSelector * G.weight y) * G.mass read source := by
    rw [GrammarWeights.mass, right]
    exact p _
  rw [massU, massV, ← min_mul_of_nonneg _ _ (G.mass_pos read source).le,
    ← min_mul_of_nonneg _ _ (G.weight_pos y).le, div_eq_mul_inv]

/-- An injectively indexed family of slot edits gives a linear coverage
factor. Each witness must provide its conditional proposal weight. -/
theorem quotient_slot_flow_ge (G : GrammarWeights) {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q) (a b : β)
    (eligible : Finset α) (edge : α → α × α) {ρ c : ℝ} (hc : 0 ≤ c)
    (distinct : Set.InjOn edge eligible)
    (coverage : ρ * ((G.leafWalk read).quotient q hq).mass a ≤ G.eligibleMass read eligible)
    (witness : ∀ x ∈ eligible, q (edge x).1 = a ∧ q (edge x).2 = b ∧
      c * G.mass read x ≤ (G.leafWalk read).flow (edge x).1 (edge x).2) :
    c * ρ * ((G.leafWalk read).quotient q hq).mass a ≤ ((G.leafWalk read).quotient q hq).flow a b := by
  classical
  calc
    _ ≤ c * G.eligibleMass read eligible := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left coverage hc
    _ = ∑ x ∈ eligible, c * G.mass read x := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ eligible, (G.leafWalk read).flow (edge x).1 (edge x).2 :=
      Finset.sum_le_sum fun x hx => (witness x hx).2.2
    _ = ∑ uv ∈ eligible.image edge, (G.leafWalk read).flow uv.1 uv.2 :=
      (Finset.sum_image (f := fun uv : α × α => (G.leafWalk read).flow uv.1 uv.2) distinct).symm
    _ ≤ _ := (G.leafWalk read).sum_flow_le_quotient_flow q hq a b _ (by
      intro uv hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨(witness x hx).1, (witness x hx).2.1⟩)

/-- The two syntax alternatives have a common pair of arguments. -/
def wrappedBit (b : Bool) : Term :=
  GrammarWeights.wrap (if b then Term.secondSelector else Term.firstSelector) (boolTerm false) (boolTerm true)

/-- A Church tuple whose fields are displayed in editable selector form. -/
def wrappedTuple : (n : ℕ) → ProductState (fun _ => Bool) n → Term
  | 0 => wrappedBit
  | n + 1 => fun p => .app (.app .pair (wrappedBit p.1)) (wrappedTuple n p.2)

theorem wrappedBit_reduces (b : Bool) : Reduces (wrappedBit b) (boolTerm b) := by
  cases b
  · exact Term.firstSelector_apply _ _
  · exact Term.secondSelector_apply _ _

theorem wrappedTuple_reduces (n : ℕ) (p : ProductState (fun _ => Bool) n) :
    Reduces (wrappedTuple n p) (boolTuple n p) := by
  induction n with
  | zero => exact wrappedBit_reduces p
  | succ n ih =>
    exact (((wrappedBit_reduces p.1).app_right .pair).app_left _).trans
      ((ih p.2).app_right (.app .pair (boolTerm p.1)))

/-- Two different raw labels in the finite slice denote different behaviors. -/
theorem denote_wrappedTuple_injective (n : ℕ) :
    Function.Injective (fun p => (Algebra.denote (wrappedTuple n p) : Behavior)) := by
  intro x y eq
  change (Algebra.denote (wrappedTuple n x) : Behavior) = Algebra.denote (wrappedTuple n y) at eq
  rw [Algebra.reduces_sound (wrappedTuple_reduces n x),
    Algebra.reduces_sound (wrappedTuple_reduces n y)] at eq
  exact denote_boolTuple_injective n eq

/-- The finite slice is included in raw syntax without duplicating terms. -/
def wrappedTupleEmbedding (n : ℕ) : ProductState (fun _ => Bool) n ↪ Term :=
  ⟨wrappedTuple n, fun _ _ eq => denote_wrappedTuple_injective n (congrArg Algebra.denote eq)⟩

theorem wrappedBit_edit {a b : Bool} (ne : a ≠ b) : (wrappedBit a).SingleLeafEdit (wrappedBit b) := by
  cases a <;> cases b
  · contradiction
  · exact (Term.selector_leafEdit.left _).left _
  · exact Term.SingleLeafEdit.symm ((Term.selector_leafEdit.left _).left _)
  · contradiction

theorem wrappedBit_appCount (a : Bool) : (wrappedBit a).appCount = (wrappedBit false).appCount := by
  cases a
  · rfl
  · exact Term.appCount_eq_of_singleLeafEdit (wrappedBit_edit (by decide : true ≠ false))

/-- The size of a wrapped bit plus the Church-pair overhead per field. -/
def tupleFieldCost : ℕ := (wrappedBit false).appCount + (Term.pair : Term).appCount + 2

theorem wrappedTuple_appCount (n : ℕ) (p : ProductState (fun _ => Bool) n) :
    (wrappedTuple n p).appCount = n * tupleFieldCost + (wrappedBit false).appCount := by
  induction n with
  | zero => simpa only [wrappedTuple, Nat.zero_mul, Nat.zero_add] using wrappedBit_appCount p
  | succ n ih =>
    simp only [wrappedTuple, Term.appCount, wrappedBit_appCount, ih, Nat.succ_mul, tupleFieldCost]
    omega

theorem wrappedTuple_leafChoices (n : ℕ) (p : ProductState (fun _ => Bool) n) :
    (wrappedTuple n p).leafChoices = 2 * (n * tupleFieldCost + (wrappedBit false).appCount + 1) := by
  rw [Term.leafChoices, wrappedTuple_appCount]

private theorem wrappedBit_weight (G : GrammarWeights) (equal : G.s = G.k) (a : Bool) :
    G.weight (wrappedBit a) = G.weight (wrappedBit false) := by
  cases a
  · rfl
  · change G.weight (GrammarWeights.wrap Term.secondSelector _ _) =
      G.weight (GrammarWeights.wrap Term.firstSelector _ _)
    rw [G.weight_wrap, G.weight_wrap, G.selectorFactors_eq.1, G.selectorFactors_eq.2, equal]
    ring

theorem wrappedTuple_weight_eq (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ)
    (x y : ProductState (fun _ => Bool) n) : G.weight (wrappedTuple n x) = G.weight (wrappedTuple n y) := by
  induction n with
  | zero => exact (wrappedBit_weight G equal x).trans (wrappedBit_weight G equal y).symm
  | succ n ih =>
    simp only [wrappedTuple, GrammarWeights.weight, wrappedBit_weight G equal, ih x.2 y.2]

instance bitProductNonempty (n : ℕ) : Nonempty (ProductState (fun _ => Bool) n) := ⟨allPassing n⟩

theorem fairProduct_mass (n : ℕ) (x : ProductState (fun _ => Bool) n) :
    (uniformProduct (fun _ => fairBit) n).mass x = (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [uniformProduct, fairBit, ReversibleChain.ofKernel]
  | succ n ih =>
    change (1 / 2 : ℝ) * (uniformProduct (fun _ => fairBit) n).mass x.2 = _
    rw [ih, pow_succ' (1 / 2 : ℝ) (n + 1)]

theorem wrappedTuple_mass (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ) :
    (G.leafWalk (wrappedTupleEmbedding n)).mass = (uniformProduct (fun _ => fairBit) n).mass := by
  funext x
  let w := G.weight (wrappedTuple n x)
  let N : ℝ := Fintype.card (ProductState (fun _ => Bool) n)
  have partition : G.partition (wrappedTupleEmbedding n) = N * w := by
    unfold GrammarWeights.partition
    calc
      _ = ∑ _ : ProductState (fun _ => Bool) n, w := Finset.sum_congr rfl fun y _ => wrappedTuple_weight_eq G equal n y x
      _ = _ := by simp [N]
  have total := (uniformProduct (fun _ => fairBit) n).mass_sum
  simp only [fairProduct_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have total' : N * (uniformProduct (fun _ => fairBit) n).mass x = 1 := by
    rw [fairProduct_mass]
    exact total
  rw [G.leafWalk_mass, GrammarWeights.mass, partition]
  change w / (N * w) = _
  have wpos : 0 < w := G.weight_pos _
  have npos : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := ProductState (fun _ => Bool) n)
  apply (div_eq_iff (mul_pos npos wpos).ne').mpr
  rw [← mul_assoc, mul_comm _ N, total', one_mul]

private theorem wrappedTuple_edit_of_flow (n : ℕ) (x y : ProductState (fun _ => Bool) n)
    (positive : 0 < (uniformProduct (fun _ => fairBit) n).flow x y) (different : x ≠ y) :
    (wrappedTuple n x).SingleLeafEdit (wrappedTuple n y) := by
  induction n with
  | zero => exact wrappedBit_edit different
  | succ n ih =>
    rw [uniformProduct] at positive
    by_cases left : x.1 = y.1
    · have right : x.2 ≠ y.2 := fun h => different (Prod.ext left h)
      simp only [coordinateProduct, ite_eq_right right, left, ite_true, mul_zero, zero_add] at positive
      have tail : 0 < (uniformProduct (fun _ => fairBit) n).flow x.2 y.2 := by
        by_contra! h
        have zero := le_antisymm h ((uniformProduct (fun _ => fairBit) n).flow_nonneg _ _)
        rw [zero, mul_zero, mul_zero] at positive
        exact (lt_irrefl 0) positive
      simpa only [wrappedTuple, left] using (ih _ _ tail right).right (.app .pair (wrappedBit x.1))
    · have right : x.2 = y.2 := by
        by_contra h
        simp only [coordinateProduct, ite_eq_right left, ite_eq_right h, mul_zero, add_zero] at positive
        exact (lt_irrefl 0) positive
      simpa only [wrappedTuple, right] using ((wrappedBit_edit left).right .pair).left (wrappedTuple n x.2)

private theorem fairProduct_flow_le (n : ℕ) (x y : ProductState (fun _ => Bool) n) (diff : x ≠ y) :
    (uniformProduct (fun _ => fairBit) n).flow x y ≤
      (uniformProduct (fun _ => fairBit) n).mass x / (2 * (n + 1 : ℝ)) := by
  classical
  induction n with
  | zero => norm_num [uniformProduct, fairBit, ReversibleChain.ofKernel]
  | succ n ih =>
    let C := uniformProduct (fun _ => fairBit) n
    have scalar : (1 - 1 / (n + 2 : ℝ)) / (2 * (n + 1 : ℝ)) = 1 / (2 * (n + 2 : ℝ)) := by
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hm : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hn, hm]
      ring
    rw [uniformProduct]
    simp only [Nat.cast_succ, add_assoc, one_add_one_eq_two, coordinateProduct]
    have bitMass (b : Bool) : fairBit.mass b = 1 / 2 := rfl
    have bitFlow (a b : Bool) : fairBit.flow a b = 1 / 4 := by
      norm_num [fairBit, ReversibleChain.ofKernel]
    simp only [bitMass, bitFlow]
    change (1 / (n + 2 : ℝ)) * (if x.2 = y.2 then (1 / 4 : ℝ) * C.mass x.2 else 0) +
        (1 - 1 / (n + 2 : ℝ)) * (if x.1 = y.1 then 1 / 2 * C.flow x.2 y.2 else 0) ≤
      ((1 / 2) * C.mass x.2) / (2 * (n + 2 : ℝ))
    by_cases left : x.1 = y.1
    · have right : x.2 ≠ y.2 := fun eq => diff (Prod.ext left eq)
      simp only [ite_eq_right right, left, ite_true, mul_zero, zero_add]
      calc
        _ ≤ (1 - 1 / (n + 2 : ℝ)) * (1 / 2 * (C.mass x.2 / (2 * (n + 1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih _ _ right) (by norm_num))
            (sub_nonneg.mpr (coordinateWeight_le_one n))
        _ = 1 / 2 * C.mass x.2 * ((1 - 1 / (n + 2 : ℝ)) / (2 * (n + 1 : ℝ))) := by ring
        _ = _ := by rw [scalar]; ring
    · by_cases right : x.2 = y.2
      · simp only [right, ite_true, ite_eq_right left, mul_zero, add_zero]
        apply le_of_eq
        have hn : (n + 2 : ℝ) ≠ 0 := by positivity
        field_simp [hn]
        ring
      · simp only [ite_eq_right left, ite_eq_right right, mul_zero, add_zero]
        exact div_nonneg (mul_nonneg (by norm_num) (C.mass_pos _).le) (by positivity)

/-- Every edge of the fair coordinate walk is present, with a uniform
comparison factor paid only for the leaf-selection denominator. -/
theorem wrappedTuple_dirichlet_compare (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ)
    (f : ProductState (fun _ => Bool) n → ℝ) :
    (2 * (n + 1 : ℝ) / (wrappedTuple n (allPassing n)).leafChoices) *
      (uniformProduct (fun _ => fairBit) n).dirichlet f f ≤
      (G.leafWalk (wrappedTupleEmbedding n)).dirichlet f f := by
  apply dirichlet_compare_of_flow
  intro x y diff
  let C := uniformProduct (fun _ => fairBit) n
  by_cases h : 0 < C.flow x y
  · have edit := wrappedTuple_edit_of_flow n x y h diff
    have member : (wrappedTupleEmbedding n) y ∈ ((wrappedTupleEmbedding n) x).leafNeighbors :=
      Term.mem_leafNeighbors.mpr edit
    rw [G.leafWalk_flow_ne _ diff]
    unfold leafProposal
    rw [ite_eq_left member]
    rw [← G.leafWalk_mass (wrappedTupleEmbedding n), ← G.leafWalk_mass (wrappedTupleEmbedding n),
      wrappedTuple_mass G equal n, fairProduct_mass, fairProduct_mass, min_self]
    let L : ℝ := (↑(2 * (n * tupleFieldCost + (wrappedBit false).appCount + 1)) : ℝ)
    change (2 * (n + 1 : ℝ) / (wrappedTuple n (allPassing n)).leafChoices) * C.flow x y ≤
      (1 / 2 : ℝ) ^ (n + 1) * ((wrappedTuple n x).leafChoices : ℝ)⁻¹
    rw [wrappedTuple_leafChoices, wrappedTuple_leafChoices]
    rw [← fairProduct_mass n x]
    have nonnegative : 0 ≤ 2 * (n + 1 : ℝ) / L := by dsimp [L]; positivity
    calc
      _ ≤ (2 * (n + 1 : ℝ) / L) * (C.mass x / (2 * (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (fairProduct_flow_le n x y diff) nonnegative
      _ = _ := by
        have hn : 2 * (n + 1 : ℝ) ≠ 0 := by positivity
        rw [div_eq_mul_inv (2 * (n + 1 : ℝ)), div_eq_mul_inv (C.mass x)]
        rw [show 2 * (n + 1 : ℝ) * L⁻¹ * (C.mass x * (2 * (n + 1 : ℝ))⁻¹) =
          (2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹) * (C.mass x * L⁻¹) by ring,
          mul_inv_cancel₀ hn, one_mul]
  · have zero := le_antisymm (le_of_not_gt h) (C.flow_nonneg x y)
    change _ * C.flow x y ≤ _
    rw [zero, mul_zero]
    exact (G.leafWalk (wrappedTupleEmbedding n)).flow_nonneg _ _

/-- The probability of flipping the free bit when every test is retained. -/
theorem wrappedTuple_retained_kernel (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ)
    (tests : ProductState (fun _ => Bool) n) {x y : Bool} (diff : x ≠ y) :
    (fixedSecond (G.leafWalk (wrappedTupleEmbedding (n + 1))) tests).kernel x y =
      ((wrappedTuple (n + 1) (true, tests)).leafChoices : ℝ)⁻¹ := by
  let C := G.leafWalk (wrappedTupleEmbedding (n + 1))
  have different : (x, tests) ≠ (y, tests) := fun h => diff (congrArg Prod.fst h)
  have same : C.mass (x, tests) = C.mass (y, tests) := by
    simp only [C, wrappedTuple_mass G equal, fairProduct_mass]
  have member : (wrappedTupleEmbedding (n + 1)) (y, tests) ∈
      ((wrappedTupleEmbedding (n + 1)) (x, tests)).leafNeighbors := by
    apply Term.mem_leafNeighbors.mpr
    change (wrappedTuple (n + 1) (x, tests)).SingleLeafEdit (wrappedTuple (n + 1) (y, tests))
    exact ((wrappedBit_edit diff).right Term.pair).left (wrappedTuple n tests)
  change (fixedSecond C tests).kernel x y = _
  rw [fixedSecond_kernel_ne _ _ diff, kernel]
  rw [show C.flow (x, tests) (y, tests) = _ from G.leafWalk_flow_ne _ different]
  change min (C.mass (x, tests)) (C.mass (y, tests)) * _ / C.mass (x, tests) = _
  rw [← same, min_self, mul_div_cancel_left₀ _ (C.mass_pos _).ne']
  rw [leafProposal, ite_eq_left member]
  change ((wrappedTuple (n + 1) (x, tests)).leafChoices : ℝ)⁻¹ = _
  rw [wrappedTuple_leafChoices, wrappedTuple_leafChoices]

private theorem retained_mass (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ)
    (tests : ProductState (fun _ => Bool) n) (x : Bool) :
    (fixedSecond (G.leafWalk (wrappedTupleEmbedding (n + 1))) tests).mass x = 1 / 2 := by
  let C := G.leafWalk (wrappedTupleEmbedding (n + 1))
  let L : ℝ := (wrappedTuple (n + 1) (true, tests)).leafChoices
  have Lpos : 0 < L := by dsimp [L]; rw [wrappedTuple_leafChoices]; positivity
  let D := fixedSecond C tests
  have balance := D.detailedBalance false true
  rw [wrappedTuple_retained_kernel G equal n tests (by decide : false ≠ true),
    wrappedTuple_retained_kernel G equal n tests (by decide : true ≠ false)] at balance
  have same : D.mass false = D.mass true := mul_right_cancel₀ (inv_ne_zero Lpos.ne') balance
  have total := D.mass_sum
  rw [Fintype.sum_bool, same] at total
  change D.mass x = _
  cases x
  · rw [same]; linarith
  · linarith

/-- The grammar-weighted walk on the finite slice has linear conditioned
first-hit time. Redrawing its stationary law and rejecting failed tests
has exponential conditional first-hit time. -/
theorem wrappedTuple_retention_times (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ) :
    let C := G.leafWalk (wrappedTupleEmbedding (n + 1))
    let tests := allPassing n
    (fixedSecond C tests).hittingTime {true} false = (wrappedTuple (n + 1) (true, tests)).leafChoices ∧
      (fixedSecond C.redraw tests).hittingTime {true} false = (2 : ℝ) ^ (n + 2) := by
  intro C tests
  let L : ℝ := (wrappedTuple (n + 1) (true, tests)).leafChoices
  change (fixedSecond C tests).hittingTime {true} false = L ∧ _
  have Lge : 1 ≤ L := by
    dsimp [L]
    rw [wrappedTuple_leafChoices]
    exact_mod_cast (show 1 ≤ 2 * ((n + 1) * tupleFieldCost + (wrappedBit false).appCount + 1) by omega)
  have Lpos : 0 < L := zero_lt_one.trans_le Lge
  constructor
  · rw [← inv_inv L]
    refine hittingTime_eq_inv_of_constant_entry _ _ (inv_pos.mpr Lpos)
      ((inv_le_one₀ Lpos).mpr Lge) ?_ (by simp)
    intro b outside
    have diff : b ≠ true := fun eq => outside (eq.symm ▸ Finset.mem_singleton_self _)
    simpa only [Finset.sum_singleton] using wrappedTuple_retained_kernel G equal n tests diff
  · have redraw : C.redraw = (uniformProduct (fun _ => fairBit) (n + 1)).redraw := by
      apply ReversibleChain.ext
      · exact wrappedTuple_mass G equal (n + 1)
      · simp only [ReversibleChain.redraw, C, wrappedTuple_mass G equal]
    rw [redraw]
    exact (fair_test_retention_times n).1

/-- Both relaxation constants retain a bound of inverse linear order after
all tests pass. The constants use the fair two-state law. -/
theorem wrappedTuple_retention_constants (G : GrammarWeights) (equal : G.s = G.k) (n : ℕ) :
    let D := fixedSecond (G.leafWalk (wrappedTupleEmbedding (n + 1))) (allPassing n)
    let L : ℝ := (wrappedTuple (n + 1) (true, allPassing n)).leafChoices
    ((2 / L : ℝ) : EReal) ≤ D.spectralGap ∧
      ((2 / L / (10 + 16 * Real.log 2) : ℝ) : EReal) ≤ D.logSobolevConst := by
  intro D L
  have Lpos : 0 < L := by dsimp [L]; rw [wrappedTuple_leafChoices]; positivity
  have lower (x y : Bool) (diff : x ≠ y) : 2 / L * D.mass x * D.mass y ≤ D.flow x y := by
    rw [← D.mass_mul_kernel, show D.mass x = 1 / 2 from retained_mass G equal n _ x,
      show D.mass y = 1 / 2 from retained_mass G equal n _ y,
      show D.kernel x y = L⁻¹ from wrappedTuple_retained_kernel G equal n _ diff]
    rw [div_eq_mul_inv (2 : ℝ)]
    apply le_of_eq
    ring
  refine ⟨D.le_spectralGap_of_flow_lower_bound _ lower, ?_⟩
  have bound := D.le_logSobolevConst_of_flow_lower_bound (by positivity : 0 ≤ 2 / L)
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
      (fun x => (retained_mass G equal n _ x).ge) lower
  simpa only [one_div, inv_inv] using bound

end Hstar.Diffusion
