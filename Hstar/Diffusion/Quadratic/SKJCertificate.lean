module

public import Hstar.Algebra
public import Hstar.Diffusion.Quadratic.EGraphCertificate

/-!
# Concrete E-graph and Horn-table subcriticality certificate for SKJ + join

Instantiates `EGraph` and `HornTable` on any `Hstar.OrderedAlgebra D` with
`BoundedOrder D` and absorbing `TOP`/`BOT` application (`TOP ⬝ x = TOP`, `BOT ⬝ x = BOT`).

Demonstrates:
1. A 10-node finite E-graph (`s, k, j, top, bot` plus `K · g` for all 5 generators)
   with certified left-erasing edges for `app` and `join`.
2. A 2-class Horn-conditional `HornTable` partitioned by the lower cone `{x | x ≤ val a}`
   of any E-node `a`, discharging the order-absorption floor automatically from
   `v_N(bot)` via `EGraph.prob_ge_of_mem_iter`.
3. End-to-end `BoundedEntropy` theorems (both the 2-class matrix certificate and the
   1-class scalar specialization) valid on every such ordered combinatory algebra.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Hstar.Algebra

/-- Nullary generators for the SKJ + bounded-join signature. -/
inductive SKJGen : Type
  | s | k | j | top | bot
  deriving DecidableEq

/-- Binary operations: combinatory application and lattice join. -/
inductive SKJOp : Type
  | app | join
  deriving DecidableEq

/-- The SKJ + bounded-join algebra on any `OrderedAlgebra D` with `BoundedOrder D`. -/
def skjAlgebra (D : Type) [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D] :
    Algebra SKJGen SKJOp D where
  gen
    | .s => CombinatoryAlgebra.s
    | .k => CombinatoryAlgebra.k
    | .j => CombinatoryAlgebra.j
    | .top => Top.top
    | .bot => ⊥
  op
    | .app, x, y => x ⬝ y
    | .join, x, y => x ⊔ y

/-- 10-node finite E-graph covering the 5 generators and `K · g` for each generator `g`. -/
inductive SKJNode : Type
  | s | k | j | top | bot | ks | kk | kj | ktop | kbot
  deriving DecidableEq

instance : Fintype SKJNode where
  elems := {.s, .k, .j, .top, .bot, .ks, .kk, .kj, .ktop, .kbot}
  complete x := by cases x <;> simp

/-- Interpretation of the 10 E-nodes in `D`. Not assumed injective. -/
def SKJNode.val {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D] :
    SKJNode → D
  | .s => CombinatoryAlgebra.s
  | .k => CombinatoryAlgebra.k
  | .j => CombinatoryAlgebra.j
  | .top => Top.top
  | .bot => ⊥
  | .ks => CombinatoryAlgebra.k ⬝ CombinatoryAlgebra.s
  | .kk => CombinatoryAlgebra.k ⬝ CombinatoryAlgebra.k
  | .kj => CombinatoryAlgebra.k ⬝ CombinatoryAlgebra.j
  | .ktop => CombinatoryAlgebra.k ⬝ Top.top
  | .kbot => CombinatoryAlgebra.k ⬝ ⊥

/-- Sound 10-node E-graph for `skjAlgebra D` (requiring `TOP ⬝ x = TOP` and `BOT ⬝ x = BOT`). -/
def skjEGraph (D : Type) [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
    (htop : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hbot : ∀ x : D, (⊥ : D) ⬝ x = ⊥) :
    EGraph (skjAlgebra D) SKJNode where
  val := SKJNode.val
  genE
    | .s => some .s
    | .k => some .k
    | .j => some .j
    | .top => some .top
    | .bot => some .bot
  opE
    | .app, .k, .s => some .ks
    | .app, .k, .k => some .kk
    | .app, .k, .j => some .kj
    | .app, .k, .top => some .ktop
    | .app, .k, .bot => some .kbot
    | .join, .bot, e => some e
    | .join, e, .bot => some e
    | .join, _, .top => some .top
    | .join, e1, e2 => if e1 = e2 then some e1 else none
    | _, _, _ => none
  eraseL
    | .app, .top => some .top
    | .app, .bot => some .bot
    | .app, .ks => some .s
    | .app, .kk => some .k
    | .app, .kj => some .j
    | .app, .ktop => some .top
    | .app, .kbot => some .bot
    | .join, .top => some .top
    | _, _ => none
  eraseR _ _ := none
  genE_sound a e h := by cases a <;> injection h with h <;> subst h <;> rfl
  opE_sound b e1 e2 e h := by
    cases b
    · cases e1 <;> cases e2 <;>
        (first | contradiction | (injection h with h; subst h; rfl))
    · cases e1 <;> cases e2 <;>
        (first
          | contradiction
          | (injection h with h; subst h; simp [skjAlgebra, SKJNode.val]))
  eraseL_sound b e1 e h y := by
    cases b
    · cases e1 <;> (first | contradiction | (injection h with h; subst h))
      · exact (htop y).symm
      · exact (hbot y).symm
      · exact (CombinatoryAlgebra.app_k _ y).symm
      · exact (CombinatoryAlgebra.app_k _ y).symm
      · exact (CombinatoryAlgebra.app_k _ y).symm
      · exact (CombinatoryAlgebra.app_k _ y).symm
      · exact (CombinatoryAlgebra.app_k _ y).symm
    · cases e1 <;> (first | contradiction | (injection h with h; subst h; exact (top_sup_eq y).symm))
  eraseR_sound _ _ _ h := by contradiction
  erase_disjoint _ := Or.inr fun _ => rfl

/-- Left-erasing E-nodes for `app` in `skjEGraph`. -/
def skjAppErasers : Finset SKJNode := {.top, .bot, .ks, .kk, .kj, .ktop, .kbot}

open Classical in
/-- Two-class partition by the lower cone `{x | x ≤ a.val}` of a chosen E-node `a`. -/
def skjConeClass {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
    (a : SKJNode) (x : D) : Bool :=
  if x ≤ a.val then true else false

/-- Concrete 2-class `HornTable` on `skjAlgebra D` combining:
- Total left-erasing on `app` (`top, bot, ks, kk, kj, ktop, kbot`),
- Two-sided total erasing on `join` (`top`),
- Horn-conditional order absorption on `join` (`y ≤ a.val → a.val ⊔ y = a.val`
  and `x ≤ a.val → x ⊔ a.val = a.val`), with floor `v_N(bot)` discharged automatically
  by `EGraph.prob_ge_of_mem_iter`,
- Exact order-monotonicity class filter (`¬(x ≤ a.val) → ¬(x ⊔ y ≤ a.val)`). -/
def skjHornTable {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
    (htop : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hbot : ∀ x : D, (⊥ : D) ⬝ x = ⊥)
    (G : Grammar SKJGen SKJOp) (a : SKJNode) (N : ℕ)
    (hbot_pos : 0 < (skjEGraph D htop hbot).iter G N .bot) :
    HornTable G (skjAlgebra D) (skjEGraph D htop hbot) (skjConeClass a) N where
  certR
    | .app, _ => skjAppErasers
    | .join, true => {.top, a}
    | .join, false => {.top}
  certL
    | .app, _ => ∅
    | .join, true => {.top, a}
    | .join, false => {.top}
  absorbR
    | .app, _ => Set.univ
    | .join, e => if e = .top then Set.univ else {y | y ≤ e.val}
  absorbL
    | .app, _ => Set.univ
    | .join, e => if e = .top then Set.univ else {x | x ≤ e.val}
  canL
    | .app, _, _ => True
    | .join, false, true => False
    | .join, _, _ => True
  canR
    | .app, _, _ => True
    | .join, false, true => False
    | .join, _, _ => True
  floor := (skjEGraph D htop hbot).iter G N .bot
  floor_pos := hbot_pos
  floor_le_one := by
    have h1 : (skjEGraph D htop hbot).iter G N .bot ≤
        ∑ e : SKJNode, (skjEGraph D htop hbot).iter G N e * (1 : ℝ) := by
      have hmem := Finset.single_le_sum
        (f := fun e : SKJNode => (skjEGraph D htop hbot).iter G N e * (1 : ℝ))
        (fun e _ => mul_nonneg ((skjEGraph D htop hbot).iter_nonneg G N e) zero_le_one)
        (Finset.mem_univ SKJNode.bot)
      simpa using hmem
    exact h1.trans (((skjEGraph D htop hbot).iter_expect_le G N (f := fun _ => 1)
      (fun _ => zero_le_one)).trans_eq (Law.expect_const _ _))
  memR b j e he y hy := by
    cases b
    · trivial
    · cases j
      · simp only [Finset.mem_singleton] at he; subst he; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · simp
        · by_cases h : e = .top
          · simp [h]
          · simp only [h, ↓reduceIte, Set.mem_ofPred_eq]
            unfold skjConeClass at hy
            split at hy
            · assumption
            · contradiction
  eqR b j e he y hy y' hy' := by
    cases b
    · simp only [skjAppErasers, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [skjAlgebra, skjEGraph, SKJNode.val, htop]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, hbot]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
    · by_cases h : e = .top
      · subst h; simp [skjAlgebra, skjEGraph, SKJNode.val]
      · simp only [h, ↓reduceIte, Set.mem_ofPred_eq] at hy hy'
        change e.val ⊔ y' = e.val ⊔ y
        rw [sup_eq_left.mpr hy', sup_eq_left.mpr hy]
  probR_ge b j e he n hn := by
    apply (skjEGraph D htop hbot).prob_ge_of_mem_iter G .bot _ hn
    cases b
    · trivial
    · by_cases h : e = .top
      · simp [h]
      · simp [h, skjEGraph, SKJNode.val]
  memL b j e he x hx := by
    cases b
    · simp at he
    · cases j
      · simp only [Finset.mem_singleton] at he; subst he; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · simp
        · by_cases h : e = .top
          · simp [h]
          · simp only [h, ↓reduceIte, Set.mem_ofPred_eq]
            unfold skjConeClass at hx
            split at hx
            · assumption
            · contradiction
  eqL b j e he x hx x' hx' := by
    cases b
    · simp at he
    · by_cases h : e = .top
      · subst h; simp [skjAlgebra, skjEGraph, SKJNode.val]
      · simp only [h, ↓reduceIte, Set.mem_ofPred_eq] at hx hx'
        change x' ⊔ e.val = x ⊔ e.val
        rw [sup_eq_right.mpr hx', sup_eq_right.mpr hx]
  probL_ge b j e he n hn := by
    apply (skjEGraph D htop hbot).prob_ge_of_mem_iter G .bot _ hn
    cases b
    · trivial
    · by_cases h : e = .top
      · simp [h]
      · simp [h, skjEGraph, SKJNode.val]
  canL_sound b x y _ := by
    cases b
    · trivial
    · dsimp only [skjAlgebra]
      cases hx : skjConeClass a x
      · cases hxy : skjConeClass a (x ⊔ y)
        · trivial
        · exfalso
          unfold skjConeClass at hx hxy
          split at hx
          · contradiction
          · split at hxy
            · next hnot hle => exact hnot (le_sup_left.trans hle)
            · contradiction
      · trivial
  canR_sound b x y _ := by
    cases b
    · trivial
    · dsimp only [skjAlgebra]
      cases hy : skjConeClass a y
      · cases hxy : skjConeClass a (x ⊔ y)
        · trivial
        · exfalso
          unfold skjConeClass at hy hxy
          split at hy
          · contradiction
          · split at hxy
            · next hnot hle => exact hnot (le_sup_right.trans hle)
            · contradiction
      · trivial

/-- End-to-end 2-class spectral subcriticality certificate for any `OrderedAlgebra D`
with absorbing `TOP`/`BOT`: if `skjHornTable`'s non-double-counting weighted rate admits
positive weights `w > 0` and `r < 1` with `T.weightedRate v_N w j ≤ r * w j` for both
classes `j`, then `BoundedEntropy G (skjAlgebra D)` holds. -/
theorem skj_boundedEntropy {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
    (htop : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hbot : ∀ x : D, (⊥ : D) ⬝ x = ⊥)
    (G : Grammar SKJGen SKJOp) (hp : 0 < G.p) (hl : G.p < 1)
    (a : SKJNode) (N : ℕ) (hbot_pos : 0 < (skjEGraph D htop hbot).iter G N .bot)
    (w : Bool → ℝ) (hw : ∀ i, 0 < w i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j : Bool,
      (skjHornTable htop hbot G a N hbot_pos).weightedRate
        ((skjEGraph D htop hbot).iter G N) w j ≤ r * w j) :
    BoundedEntropy G (skjAlgebra D) :=
  (skjHornTable htop hbot G a N hbot_pos).boundedEntropy hp hl w hw hr0 hr1 hspec

/-- 1-class `HornTable` on `skjAlgebra D` using total left-erasing on `app`
(`top, bot, ks, kk, kj, ktop, kbot`) and two-sided erasing on `join` (`top`). -/
def skjScalarTable {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
    (htop : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hbot : ∀ x : D, (⊥ : D) ⬝ x = ⊥)
    (G : Grammar SKJGen SKJOp) (N : ℕ) :
    HornTable G (skjAlgebra D) (skjEGraph D htop hbot) (fun _ : D => ()) N where
  certR
    | .app, _ => skjAppErasers
    | .join, _ => {.top}
  certL
    | .app, _ => ∅
    | .join, _ => {.top}
  absorbR _ _ := Set.univ
  absorbL _ _ := Set.univ
  canL _ _ _ := True
  canR _ _ _ := True
  floor := 1
  floor_pos := zero_lt_one
  floor_le_one := le_rfl
  memR _ _ _ _ _ _ := trivial
  eqR b _ e he y _ y' _ := by
    cases b
    · simp only [skjAppErasers, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [skjAlgebra, skjEGraph, SKJNode.val, htop]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, hbot]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
      · simp [skjAlgebra, skjEGraph, SKJNode.val, CombinatoryAlgebra.app_k]
    · simp only [Finset.mem_singleton] at he; subst he
      simp [skjAlgebra, skjEGraph, SKJNode.val]
  probR_ge _ _ _ _ _ _ := by simp [Law.prob, Law.expect_const]
  memL _ _ _ _ _ _ := trivial
  eqL b _ e he x _ x' _ := by
    cases b
    · simp at he
    · simp only [Finset.mem_singleton] at he; subst he
      simp [skjAlgebra, skjEGraph, SKJNode.val]
  probL_ge _ _ _ _ _ _ := by simp [Law.prob, Law.expect_const]
  canL_sound _ _ _ _ := trivial
  canR_sound _ _ _ _ := trivial

/-- Explicit 1-class scalar subcriticality certificate on any `OrderedAlgebra D`
with absorbing `TOP`/`BOT`:
`p * (ρ(app) * (2 - ∑_{e ∈ skjAppErasers} v_N(e)) + ρ(join) * (2 - 2 * v_N(top))) < 1`
certifies `BoundedEntropy G (skjAlgebra D)`. -/
theorem skj_boundedEntropy_scalar {D : Type} [SemilatticeSup D] [BoundedOrder D]
    [Hstar.OrderedAlgebra D]
    (htop : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hbot : ∀ x : D, (⊥ : D) ⬝ x = ⊥)
    (G : Grammar SKJGen SKJOp) (hp : 0 < G.p) (hl : G.p < 1) (N : ℕ)
    (hsub : G.p * (G.operations.mass .app *
        (2 - ∑ e ∈ skjAppErasers, (skjEGraph D htop hbot).iter G N e) +
      G.operations.mass .join *
        (2 - 2 * (skjEGraph D htop hbot).iter G N .top)) < 1) :
    BoundedEntropy G (skjAlgebra D) := by
  let EG := skjEGraph D htop hbot
  let v := EG.iter G N
  let T := skjScalarTable htop hbot G N
  let r : ℝ := max 0 (T.weightedRate v (fun _ => 1) ())
  have hexp : ∀ f : SKJOp → ℝ,
      G.operations.expect f = G.operations.mass .app * f .app + G.operations.mass .join * f .join := by
    intro f
    obtain ⟨s, hs⟩ := G.operations.finite_sum
    have hsub_u : s ⊆ {.app, .join} := fun b _ => by cases b <;> simp
    rw [hs {.app, .join} hsub_u]
    simp
  have hmat : T.weightedRate v (fun _ => 1) () =
      G.p * (G.operations.mass .app * (2 - ∑ e ∈ skjAppErasers, v e) +
        G.operations.mass .join * (2 - 2 * v .top)) := by
    simp only [HornTable.weightedRate, HornTable.weightedRateL, HornTable.weightedRateR,
      HornTable.maxWeightL, HornTable.maxWeightR, hexp]
    simp [T, skjScalarTable]
    ring
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt zero_lt_one (by rwa [hmat])
  exact T.boundedEntropy hp hl (fun _ => 1) (fun _ => zero_lt_one) hr0 hr1 (fun _ => by
    simp only [mul_one]
    exact le_max_right _ _)

end Hstar.Diffusion.Quadratic
