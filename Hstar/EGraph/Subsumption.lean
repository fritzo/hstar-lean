module

public import Hstar.EGraph.Distill
public import Mathlib.Data.Finset.Lattice.Fold
import Hstar.Constants

/-!
# Flattened n-ary `JOIN` subsumption pruning and coherence

Formalizes pairwise subsumption pruning on flattened `n`-ary joins modeled as
`Finset Term` with exact `H*` denotation `denoteJoin S = S.sup denoteTerm`:

1. **Certified transitive order oracle (`SubsumptionOracle`, `strictSub`):**
   Combining a sound transitive preorder `le : Term → Term → Bool` with the
   total simplification order `termCmp` yields an irreflexive, transitive strict
   subsumption order (`strictSub_irrefl`, `strictSub_trans`) that breaks ties
   between `le`-equivalent terms in favor of the `termLt`-smaller representative.
2. **Pairwise subsumption pruning (`pruneSubsumed`):**
   - Exact `H*` denotation preservation (`denoteJoin_pruneSubsumed`).
   - Unique-antichain property (`pruneSubsumed_antichain`).
   - Idempotence and order-independent incremental union confluence
     (`pruneSubsumed_idem`, `pruneSubsumed_union_left`,
     `pruneSubsumed_union_both`).
   - Strict branching-width reduction whenever a subsumed branch is present
     (`pruneSubsumed_card_le`, `pruneSubsumed_card_lt`).
3. **Binary-only `join2` failure vs. flattened `n`-ary pruning
   (`binary_join_misses_subsumption`):**
   Exhibits three concrete SKJ terms `a, b, c` with `a ⊑ c` where `(a, b)` and
   `(a ⊔ b, c)` are both `H*`-incomparable, so binary-only pairwise checks on
   `(a ⊔ b) ⊔ c` miss the subsumption while flattened `pruneSubsumed` on
   `{a, b, c}` reduces cardinality strictly from `3` to `2`.
4. **Necessity of transitivity (`non_transitive_filter_empties_join`):**
   Shows that an unclosed equivalence cycle `x₁ ⊑ x₂ ⊑ x₃ ⊑ x₁` causes naive
   asymmetric subsumption filtering to erase all three branches to `∅` (`⊥`),
   demonstrating why transitivity or prior E-class canonicalization is needed.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)

/-! ### 1. Flattened `n`-ary join semantics -/

/-- Exact `H*` denotation of a flattened `n`-ary join `S : Finset Term`. -/
def denoteJoin (S : Finset Term) : Behavior :=
  S.sup denoteTerm

theorem denoteJoin_empty : denoteJoin ∅ = ⊥ :=
  Finset.sup_empty

theorem denoteJoin_singleton (t : Term) : denoteJoin {t} = denoteTerm t :=
  Finset.sup_singleton

theorem denoteJoin_union (S T : Finset Term) :
    denoteJoin (S ∪ T) = denoteJoin S ⊔ denoteJoin T :=
  Finset.sup_union

theorem denoteTerm_le_denoteJoin {S : Finset Term} {t : Term} (ht : t ∈ S) :
    denoteTerm t ≤ denoteJoin S :=
  Finset.le_sup (f := denoteTerm) ht

/-! ### 2. Certified transitive subsumption oracle and strict pruning order -/

/-- A sound, transitive Boolean preorder oracle on `Term` certified modulo `H*`. -/
structure SubsumptionOracle where
  le : Term → Term → Bool
  sound : ∀ a b, le a b = true → denoteTerm a ≤ denoteTerm b
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true

/-- Strict subsumption test: `a` is pruned by `b` if `a ⊑ b`, and either
`b ⋢ a` strictly or `b` is strictly `termLt`-smaller than `a`. -/
def strictSub (O : SubsumptionOracle) (a b : Term) : Bool :=
  O.le a b && (!O.le b a || (termCmp b a == .lt))

theorem strictSub_eq_true_iff (O : SubsumptionOracle) (a b : Term) :
    strictSub O a b = true ↔ O.le a b = true ∧ (O.le b a = false ∨ termLt b a) := by
  unfold strictSub termLt
  cases hab : O.le a b <;> cases hba : O.le b a <;> cases hcmp : termCmp b a <;> simp

theorem strictSub_sound (O : SubsumptionOracle) {a b : Term} (h : strictSub O a b = true) :
    denoteTerm a ≤ denoteTerm b :=
  O.sound a b ((strictSub_eq_true_iff O a b).mp h).1

theorem strictSub_irrefl (O : SubsumptionOracle) (a : Term) :
    strictSub O a a = false := by
  cases h : strictSub O a a with
  | false => rfl
  | true =>
    obtain ⟨haa, hne | hlt⟩ := (strictSub_eq_true_iff O a a).mp h
    · rw [haa] at hne; cases hne
    · exact (termLt_irrefl a hlt).elim

theorem strictSub_trans (O : SubsumptionOracle) {a b c : Term}
    (hab : strictSub O a b = true) (hbc : strictSub O b c = true) :
    strictSub O a c = true := by
  obtain ⟨hle_ab, hstr_ab⟩ := (strictSub_eq_true_iff O a b).mp hab
  obtain ⟨hle_bc, hstr_bc⟩ := (strictSub_eq_true_iff O b c).mp hbc
  have hle_ac : O.le a c = true := O.trans a b c hle_ab hle_bc
  rw [strictSub_eq_true_iff]
  refine ⟨hle_ac, ?_⟩
  cases hle_ca : O.le c a with
  | false => exact Or.inl rfl
  | true =>
    have hle_cb : O.le c b = true := O.trans c a b hle_ca hle_ab
    have hle_ba : O.le b a = true := O.trans b c a hle_bc hle_ca
    rcases hstr_ab with hba_f | hlt_ba
    · rw [hle_ba] at hba_f; cases hba_f
    · rcases hstr_bc with hcb_f | hlt_cb
      · rw [hle_cb] at hcb_f; cases hcb_f
      · exact Or.inr (termLt_trans hlt_cb hlt_ba)

/-! ### 3. Pairwise subsumption pruning on flattened `n`-ary joins -/

/-- Pairwise subsumption pruning: retain precisely the elements of `S` not
strictly subsumed by any element of `S`. -/
def pruneSubsumed (O : SubsumptionOracle) (S : Finset Term) : Finset Term :=
  S.filter fun a => ∀ b ∈ S, strictSub O a b = false

theorem mem_pruneSubsumed_iff (O : SubsumptionOracle) (S : Finset Term) (a : Term) :
    a ∈ pruneSubsumed O S ↔ a ∈ S ∧ ∀ b ∈ S, strictSub O a b = false := by
  simp [pruneSubsumed]

theorem pruneSubsumed_subset (O : SubsumptionOracle) (S : Finset Term) :
    pruneSubsumed O S ⊆ S :=
  Finset.filter_subset _ S

/-- Every element of `S` is either retained in `pruneSubsumed O S` or strictly
subsumed by some retained element. -/
theorem exists_maximal_in_pruneSubsumed (O : SubsumptionOracle) (S : Finset Term) :
    ∀ a ∈ S, ∃ m ∈ pruneSubsumed O S, a = m ∨ strictSub O a m = true := by
  have haux : ∀ k : Nat, ∀ a ∈ S,
      (S.filter fun x => strictSub O a x = true).card = k →
      ∃ m ∈ pruneSubsumed O S, a = m ∨ strictSub O a m = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a ha hcard
      by_cases hempty : (S.filter fun x => strictSub O a x = true) = ∅
      · refine ⟨a, (mem_pruneSubsumed_iff O S a).mpr ⟨ha, fun b hb => ?_⟩, Or.inl rfl⟩
        cases hsub : strictSub O a b with
        | false => rfl
        | true =>
          have hb_mem : b ∈ S.filter (fun x => strictSub O a x = true) :=
            Finset.mem_filter.mpr ⟨hb, hsub⟩
          rw [hempty] at hb_mem
          exact (Finset.notMem_empty b hb_mem).elim
      · obtain ⟨b, hb_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb_mem
        have hssub : (S.filter fun x => strictSub O b x = true) ⊂
            (S.filter fun x => strictSub O a x = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · obtain ⟨hxS, hbx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, strictSub_trans O hab hbx⟩
          · have hb_in : b ∈ S.filter (fun x => strictSub O b x = true) := by
              rw [heq]; exact hb_mem
            have hbb := (Finset.mem_filter.mp hb_in).2
            rw [strictSub_irrefl] at hbb
            cases hbb
        have hlt : (S.filter fun x => strictSub O b x = true).card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hssub
        obtain ⟨m, hm, hbm⟩ := ih _ hlt b hbS rfl
        refine ⟨m, hm, Or.inr ?_⟩
        rcases hbm with rfl | hbm'
        · exact hab
        · exact strictSub_trans O hab hbm'
  intro a ha
  exact haux _ a ha rfl

/-- **Exact `H*` denotation preservation** under pairwise subsumption pruning. -/
theorem denoteJoin_pruneSubsumed (O : SubsumptionOracle) (S : Finset Term) :
    denoteJoin (pruneSubsumed O S) = denoteJoin S := by
  apply le_antisymm
  · exact Finset.sup_mono (pruneSubsumed_subset O S)
  · refine Finset.sup_le fun a ha => ?_
    obtain ⟨m, hm, ham⟩ := exists_maximal_in_pruneSubsumed O S a ha
    have hle : denoteTerm a ≤ denoteTerm m := by
      rcases ham with rfl | hsub
      · exact le_rfl
      · exact strictSub_sound O hsub
    exact hle.trans (denoteTerm_le_denoteJoin hm)

/-- **Antichain property:** no element of `pruneSubsumed O S` is strictly
subsumed by another, and no two distinct elements are `O.le`-equivalent. -/
theorem pruneSubsumed_antichain (O : SubsumptionOracle) (S : Finset Term) :
    (∀ a ∈ pruneSubsumed O S, ∀ b ∈ pruneSubsumed O S, strictSub O a b = false) ∧
    (∀ a ∈ pruneSubsumed O S, ∀ b ∈ pruneSubsumed O S,
      O.le a b = true → O.le b a = true → a = b) := by
  have hno : ∀ a ∈ pruneSubsumed O S, ∀ b ∈ pruneSubsumed O S, strictSub O a b = false := by
    intro a ha b hb
    exact ((mem_pruneSubsumed_iff O S a).mp ha).2 b (pruneSubsumed_subset O S hb)
  refine ⟨hno, fun a ha b hb hab hba => ?_⟩
  rcases termLt_total a b with hlt | heq | hgt
  · have hsub : strictSub O b a = true :=
      (strictSub_eq_true_iff O b a).mpr ⟨hba, Or.inr hlt⟩
    rw [hno b hb a ha] at hsub
    cases hsub
  · exact heq
  · have hsub : strictSub O a b = true :=
      (strictSub_eq_true_iff O a b).mpr ⟨hab, Or.inr hgt⟩
    rw [hno a ha b hb] at hsub
    cases hsub

/-- **Idempotence** of pairwise subsumption pruning. -/
theorem pruneSubsumed_idem (O : SubsumptionOracle) (S : Finset Term) :
    pruneSubsumed O (pruneSubsumed O S) = pruneSubsumed O S := by
  ext a
  simp only [mem_pruneSubsumed_iff]
  constructor
  · intro h; exact h.1
  · intro ha
    exact ⟨ha, fun b hb => ha.2 b hb.1⟩

/-- **Incremental union confluence (left):** pruning a sub-join before taking a
union produces the exact same maximal antichain as pruning the full union. -/
theorem pruneSubsumed_union_left (O : SubsumptionOracle) (S T : Finset Term) :
    pruneSubsumed O (pruneSubsumed O S ∪ T) = pruneSubsumed O (S ∪ T) := by
  ext a
  rw [mem_pruneSubsumed_iff, mem_pruneSubsumed_iff]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨ha_l | ha_r, hmax⟩
    · refine ⟨Or.inl (pruneSubsumed_subset O S ha_l), fun b hb => ?_⟩
      rcases hb with hbS | hbT
      · cases hsub : strictSub O a b with
        | false => rfl
        | true =>
          obtain ⟨m, hm, hbm⟩ := exists_maximal_in_pruneSubsumed O S b hbS
          have ham : strictSub O a m = true := by
            rcases hbm with rfl | hbm'
            · exact hsub
            · exact strictSub_trans O hsub hbm'
          rw [hmax m (Or.inl hm)] at ham
          cases ham
      · exact hmax b (Or.inr hbT)
    · refine ⟨Or.inr ha_r, fun b hb => ?_⟩
      rcases hb with hbS | hbT
      · cases hsub : strictSub O a b with
        | false => rfl
        | true =>
          obtain ⟨m, hm, hbm⟩ := exists_maximal_in_pruneSubsumed O S b hbS
          have ham : strictSub O a m = true := by
            rcases hbm with rfl | hbm'
            · exact hsub
            · exact strictSub_trans O hsub hbm'
          rw [hmax m (Or.inl hm)] at ham
          cases ham
      · exact hmax b (Or.inr hbT)
  · rintro ⟨haS | haT, hmax⟩
    · have haP : a ∈ pruneSubsumed O S :=
        (mem_pruneSubsumed_iff O S a).mpr ⟨haS, fun b hb => hmax b (Or.inl hb)⟩
      refine ⟨Or.inl haP, fun b hb => ?_⟩
      rcases hb with hbP | hbT
      · exact hmax b (Or.inl (pruneSubsumed_subset O S hbP))
      · exact hmax b (Or.inr hbT)
    · refine ⟨Or.inr haT, fun b hb => ?_⟩
      rcases hb with hbP | hbT
      · exact hmax b (Or.inl (pruneSubsumed_subset O S hbP))
      · exact hmax b (Or.inr hbT)

/-- **Full associativity/commutativity confluence** of pairwise subsumption
pruning over unions. -/
theorem pruneSubsumed_union_both (O : SubsumptionOracle) (S T : Finset Term) :
    pruneSubsumed O (pruneSubsumed O S ∪ pruneSubsumed O T) = pruneSubsumed O (S ∪ T) := by
  rw [pruneSubsumed_union_left, Finset.union_comm, pruneSubsumed_union_left, Finset.union_comm]

/-- Branching width never increases under subsumption pruning. -/
theorem pruneSubsumed_card_le (O : SubsumptionOracle) (S : Finset Term) :
    (pruneSubsumed O S).card ≤ S.card :=
  Finset.card_le_card (pruneSubsumed_subset O S)

/-- **Strict branching-width reduction:** whenever any element of `S` is strictly
subsumed by another, `pruneSubsumed O S` has strictly fewer branches than `S`. -/
theorem pruneSubsumed_card_lt (O : SubsumptionOracle) {S : Finset Term}
    {a b : Term} (ha : a ∈ S) (hb : b ∈ S) (hsub : strictSub O a b = true) :
    (pruneSubsumed O S).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨pruneSubsumed_subset O S, fun heq => ?_⟩
  have haP : a ∈ pruneSubsumed O S := by rw [heq]; exact ha
  have hfalse := ((mem_pruneSubsumed_iff O S a).mp haP).2 b hb
  rw [hsub] at hfalse
  cases hfalse

/-! ### 4. Concrete separation: binary `join2` misses subsumption in `{a, b, c}` -/

/-- Three pairwise incomparable basis combinators:
`proj1 x y z = x z`, `proj2 x y z = y`, `proj3 x y z = z`. -/
def proj1Term : Term := .k
def proj2Term : Term := .app .k .k
def proj3Term : Term := .app .k (.app .k (.app (.app .s .k) .k))

private theorem app_s_behav (f g x : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) f) g) x =
      Behavior.app (Behavior.app f x) (Behavior.app g x) :=
  CombinatoryAlgebra.app_s f g x

private theorem app_k_behav (x y : Behavior) :
    Behavior.app (Behavior.app (denoteTerm .k) x) y = x :=
  CombinatoryAlgebra.app_k x y

private theorem proj1_eval (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denoteTerm proj1Term) x) y) z =
      Behavior.app x z := by
  change Behavior.app (Behavior.app (Behavior.app (denoteTerm .k) x) y) z = Behavior.app x z
  rw [app_k_behav]

private theorem proj2_eval (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denoteTerm proj2Term) x) y) z = y := by
  change Behavior.app (Behavior.app (Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .k)) x) y) z = y
  rw [app_k_behav, app_k_behav]

private theorem proj3_eval (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denoteTerm proj3Term) x) y) z = z := by
  change Behavior.app (Behavior.app (Behavior.app
    (Behavior.app (denoteTerm .k)
      (Behavior.app (denoteTerm .k)
        (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k))))
    x) y) z = z
  rw [app_k_behav, app_k_behav, app_s_behav, app_k_behav]

private theorem apply3_mono {f g : Behavior} (h : f ≤ g) (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app f x) y) z ≤
      Behavior.app (Behavior.app (Behavior.app g x) y) z :=
  Behavior.app_mono (Behavior.app_mono (Behavior.app_mono h le_rfl) le_rfl) le_rfl

private theorem apply3_sup (f g x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (f ⊔ g) x) y) z =
      Behavior.app (Behavior.app (Behavior.app f x) y) z ⊔
        Behavior.app (Behavior.app (Behavior.app g x) y) z := by
  rw [Behavior.sup_app, Behavior.sup_app, Behavior.sup_app]

/-- **Binary-only `join2` misses subsumption in a 3-way join:**
for `a = proj1Term`, `b = proj2Term`, and `c = J proj1Term proj3Term`:
- `a ⊑ c` in `H*`,
- `(a, b)` are `H*`-incomparable and `(a ⊔ b, c)` are `H*`-incomparable (so
  binary-only `join2` subsumption checks on `(a ⊔ b) ⊔ c` never fire),
- yet flattened `n`-ary `pruneSubsumed` on `{a, b, c}` reduces cardinality from
  `3` to `2` while preserving the exact `H*` denotation. -/
theorem binary_join_misses_subsumption :
    ∃ (a b c : Term) (O : SubsumptionOracle),
      denoteTerm a ≤ denoteTerm c ∧
      ¬ denoteTerm c ≤ denoteTerm a ∧
      ¬ denoteTerm a ≤ denoteTerm b ∧
      ¬ denoteTerm b ≤ denoteTerm a ∧
      ¬ (denoteTerm a ⊔ denoteTerm b ≤ denoteTerm c) ∧
      ¬ (denoteTerm c ≤ denoteTerm a ⊔ denoteTerm b) ∧
      ({a, b, c} : Finset Term).card = 3 ∧
      (pruneSubsumed O {a, b, c}).card = 2 ∧
      denoteJoin (pruneSubsumed O {a, b, c}) = denoteJoin {a, b, c} := by
  let a : Term := proj1Term
  let b : Term := proj2Term
  let c : Term := .app (.app .j proj1Term) proj3Term
  let ktop : Behavior := Behavior.app (denoteTerm .k) Top.top
  have hden_c : denoteTerm c = denoteTerm a ⊔ denoteTerm proj3Term := rfl
  have hac : denoteTerm a ≤ denoteTerm c := by
    rw [hden_c]; exact le_sup_left
  have hca : ¬ denoteTerm c ≤ denoteTerm a := by
    intro h
    have h3 := apply3_mono h ⊥ ⊥ Top.top
    rw [hden_c, apply3_sup, proj1_eval, proj3_eval, Behavior.bot_apply, bot_sup_eq] at h3
    exact Behavior.bot_ne_top (le_antisymm bot_le h3)
  have hab : ¬ denoteTerm a ≤ denoteTerm b := by
    intro h
    have h1 := apply3_mono h ktop ⊥ ⊥
    rw [proj1_eval, proj2_eval] at h1
    dsimp only [ktop] at h1
    rw [app_k_behav] at h1
    exact Behavior.bot_ne_top (le_antisymm bot_le h1)
  have hba : ¬ denoteTerm b ≤ denoteTerm a := by
    intro h
    have h2 := apply3_mono h ⊥ Top.top ⊥
    rw [proj2_eval, proj1_eval, Behavior.bot_apply] at h2
    exact Behavior.bot_ne_top (le_antisymm bot_le h2)
  have hab_c : ¬ (denoteTerm a ⊔ denoteTerm b ≤ denoteTerm c) := by
    intro h
    have h2 := apply3_mono h ⊥ Top.top ⊥
    rw [hden_c, apply3_sup, apply3_sup, proj1_eval, proj2_eval, proj3_eval,
      Behavior.bot_apply, bot_sup_eq, bot_sup_eq] at h2
    exact Behavior.bot_ne_top (le_antisymm bot_le h2)
  have hc_ab : ¬ (denoteTerm c ≤ denoteTerm a ⊔ denoteTerm b) := by
    intro h
    have h3 := apply3_mono h ⊥ ⊥ Top.top
    rw [hden_c, apply3_sup, apply3_sup, proj1_eval, proj2_eval, proj3_eval,
      Behavior.bot_apply, bot_sup_eq, bot_sup_eq] at h3
    exact Behavior.bot_ne_top (le_antisymm bot_le h3)
  let O : SubsumptionOracle :=
    { le := fun x y => decide (x = y ∨ (x = a ∧ y = c))
      sound := fun x y h => by
        rcases of_decide_eq_true h with rfl | ⟨rfl, rfl⟩
        · exact le_rfl
        · exact hac
      trans := fun x y z h1 h2 => by
        apply decide_eq_true
        rcases of_decide_eq_true h1 with rfl | ⟨rfl, rfl⟩
        · exact of_decide_eq_true h2
        · rcases of_decide_eq_true h2 with rfl | ⟨hca', rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hca (by rw [hca'])).elim }
  have hcard3 : ({a, b, c} : Finset Term).card = 3 := by decide
  have hprune_eq : pruneSubsumed O {a, b, c} = {b, c} := by
    ext x
    simp only [mem_pruneSubsumed_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmax⟩
      · have hsub : strictSub O a c = true := by
          rw [strictSub_eq_true_iff]
          refine ⟨by simp [O], Or.inl ?_⟩
          have hne_ca : c ≠ a := by decide
          simp [O, hne_ca]
        have hf := hmax c (Or.inr (Or.inr rfl))
        rw [hsub] at hf
        cases hf
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl
        · have : b ≠ a := by decide
          simp [strictSub, O, this]
        · exact strictSub_irrefl O b
        · have h1 : b ≠ c := by decide
          have h2 : b ≠ a := by decide
          simp [strictSub, O, h1, h2]
      · refine ⟨Or.inr (Or.inr rfl), fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl
        · have : c ≠ a := by decide
          simp [strictSub, O, this]
        · have h1 : c ≠ b := by decide
          have h2 : c ≠ a := by decide
          simp [strictSub, O, h1, h2]
        · exact strictSub_irrefl O c
  have hcard2 : (pruneSubsumed O {a, b, c}).card = 2 := by
    rw [hprune_eq]; decide
  exact ⟨a, b, c, O, hac, hca, hab, hba, hab_c, hc_ab, hcard3, hcard2,
    denoteJoin_pruneSubsumed O {a, b, c}⟩

/-! ### 5. Necessity of transitivity (unclosed equivalence cycle) -/

/-- Without transitivity (or prior E-class canonicalization), a sound cyclic
oracle `x₁ ⊑ x₂ ⊑ x₃ ⊑ x₁` causes naive asymmetric filtering to erase every
element of `{x₁, x₂, x₃}` to `∅`, collapsing denotation to `⊥`. -/
theorem non_transitive_filter_empties_join :
    ∃ (x₁ x₂ x₃ : Term) (le : Term → Term → Bool),
      (∀ u v, le u v = true → denoteTerm u ≤ denoteTerm v) ∧
      ({x₁, x₂, x₃} : Finset Term).filter
        (fun a => ∀ b ∈ ({x₁, x₂, x₃} : Finset Term), !(le a b && !le b a)) = ∅ ∧
      denoteJoin ({x₁, x₂, x₃} : Finset Term) ≠ ⊥ := by
  let x₁ : Term := .app (.app .s .k) .k
  let x₂ : Term := .app (.app .s .k) .s
  let x₃ : Term := .app (.app .s .k) .j
  let le : Term → Term → Bool := fun u v =>
    decide ((u = x₁ ∧ v = x₂) ∨ (u = x₂ ∧ v = x₃) ∨ (u = x₃ ∧ v = x₁))
  have hden_eq : ∀ y : Term, denoteTerm (.app (.app .s .k) y) = denoteTerm x₁ := by
    intro y
    apply Behavior.ext
    intro z
    change Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm y)) z =
      Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k)) z
    rw [app_s_behav, app_s_behav, app_k_behav, app_k_behav]
  have hsound : ∀ u v, le u v = true → denoteTerm u ≤ denoteTerm v := by
    intro u v h
    rcases of_decide_eq_true h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hden_eq .s]
    · rw [hden_eq .s, hden_eq .j]
    · rw [hden_eq .j]
  have hempty : ({x₁, x₂, x₃} : Finset Term).filter
      (fun a => ∀ b ∈ ({x₁, x₂, x₃} : Finset Term), !(le a b && !le b a)) = ∅ := by
    decide
  have hne_bot : denoteJoin ({x₁, x₂, x₃} : Finset Term) ≠ ⊥ := by
    intro h
    have hx₁ : denoteTerm x₁ ≤ ⊥ := h ▸ denoteTerm_le_denoteJoin (by simp : x₁ ∈ ({x₁, x₂, x₃} : Finset Term))
    have happ : Behavior.app (denoteTerm x₁) Top.top ≤ Behavior.app (⊥ : Behavior) Top.top :=
      Behavior.app_mono hx₁ le_rfl
    have h1 : Behavior.app (denoteTerm x₁) Top.top = Top.top := by
      change Behavior.app (Behavior.app (Behavior.app (denoteTerm .s) (denoteTerm .k)) (denoteTerm .k)) Top.top = Top.top
      rw [app_s_behav, app_k_behav]
    rw [h1, Behavior.bot_apply] at happ
    exact Behavior.bot_ne_top (le_antisymm bot_le happ)
  exact ⟨x₁, x₂, x₃, le, hsound, hempty, hne_bot⟩

end Hstar.EGraph
