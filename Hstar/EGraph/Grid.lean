module

public import Hstar.EGraph.GrammarStorage
public import Hstar.ConvergenceUndecidable
import Mathlib.Computability.Halting

/-!
# Adversarial application tables from a shared partial computation
-/

@[expose] public section
namespace Hstar.EGraph.Grid

open PartrecCompiler Observation Observation.Behavior Occupancy Compression

/-- On success select numeral i, on divergence return bottom. -/
def gated (t : Term) (i : Nat) : Term :=
  .app (.app t (numTerm i)) (.app .k (numTerm i))

theorem gated_bot {t : Term} (h : denoteTerm t = ⊥) (i : Nat) :
    denoteTerm (gated t i) = ⊥ := by
  change app (app (denoteTerm t) _) _ = _
  rw [h, bot_apply, bot_apply]

theorem gated_num {t : Term} {m : Nat} (h : denoteTerm t = num m) (i : Nat) :
    denoteTerm (gated t i) = num i := by
  change app (app (denoteTerm t) (Algebra.denote (numTerm i)))
    (app (Algebra.denote .k) (Algebra.denote (numTerm i))) = _
  rw [h, denote_numTerm]
  cases m with
  | zero => exact k_apply _ _
  | succ m => rw [num_succ_apply, k_apply]

theorem num_injective : Function.Injective num := by
  intro i j h
  by_contra hn
  have ht := congrArg (app (natTest i)) h
  rw [natTest_num, natTest_num, ite_eq_left rfl, ite_eq_right hn] at ht
  exact Plotkin.idB_ne_bot ht

variable {X : Type}

/-- An engine can change keys with the input and the workload size. -/
def Collision (key : Term → Nat → Term → X) (U : Term) (c : Nat.Partrec.Code) : Prop :=
  ∃ n i j : Nat, i < n ∧ j < n ∧ i ≠ j ∧
    key (haltTerm U c) n (gated (haltTerm U c) i) =
    key (haltTerm U c) n (gated (haltTerm U c) j)

def Sound (key : Term → Nat → Term → X) : Prop :=
  ∀ t n i j, i < n → j < n → key t n (gated t i) = key t n (gated t j) →
    denoteTerm (gated t i) = denoteTerm (gated t j)

theorem missed (key : Term → Nat → Term → X) (hs : Sound key)
    (effective : ∀ U, REPred (Collision key U)) :
    ∃ t, denoteTerm t = ⊥ ∧ ∀ n, Set.InjOn (fun i => key t n (gated t i)) (Set.Iio n) := by
  obtain ⟨U, hU⟩ := exists_universal
  have he (c : Nat.Partrec.Code) : denoteTerm (haltTerm U c) = natCode.val (c.eval 0) := by
    change app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU]
  by_contra! hn
  refine ComputablePred.halting_problem_not_re 0 ((effective U).of_eq fun c => ?_)
  constructor
  · rintro ⟨n, i, j, hi, hj, ne, eq⟩ hd
    have hx := hs _ _ _ _ hi hj eq
    have hm := (he c).trans (natCode.val_of_mem (Part.get_mem hd))
    change denoteTerm _ = num _ at hm
    rw [gated_num hm, gated_num hm] at hx
    exact ne (num_injective hx)
  · intro hd
    obtain ⟨n, h⟩ := hn _ ((he c).trans (natCode.val_of_not_dom hd))
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨i, hi, j, hj, eq, ne⟩ := h
    exact ⟨n, i, j, hi, hj, ne, eq⟩

def family (t : Term) (n : Nat) := (Finset.range n).image (gated t)

def square (t : Term) (n : Nat) := family t n ×ˢ family t n

/-- All application subterms needed for the two child lists. -/
def support (t : Term) (n : Nat) := (family t n).biUnion applications

def workload (t : Term) (n : Nat) := square t n ∪ support t n

def fixedPart (t : Term) := applications t ∪ applications .inr

theorem support_bound (t : Term) (n : Nat) :
    (support t n).card ≤ (fixedPart t).card + 4 * n := by
  let nums := (Finset.range n).image fun i => (Term.inr, numTerm i)
  have num_sub (i : Nat) (hi : i ≤ n) :
      applications (numTerm i) ⊆ fixedPart t ∪ nums := by
    induction i with
    | zero => simp [numTerm, applications]
    | succ i ih =>
      rw [numTerm, applications]
      exact Finset.insert_subset (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
        (Finset.union_subset (Finset.Subset.trans Finset.subset_union_right
          Finset.subset_union_left) (ih (by omega)))
  let extra (i : Nat) : Work :=
    {(.app t (numTerm i), .app .k (numTerm i)), (t, numTerm i), (.k, numTerm i)}
  have sub : support t n ⊆ fixedPart t ∪ nums ∪ (Finset.range n).biUnion extra := by
    intro p hp
    obtain ⟨x, hx, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hm : extra i ⊆ (Finset.range n).biUnion extra :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
    have hnum := num_sub i (Finset.mem_range.mp hi).le
    simp only [gated, applications, Finset.mem_insert, Finset.mem_union,
      Finset.notMem_empty, false_or] at hp
    have hfix : applications t ⊆ fixedPart t ∪ nums :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    rcases hp with h | ((h | h | h) | h | h)
    · exact Finset.mem_union_right _ (hm (by simp [extra, h]))
    · exact Finset.mem_union_right _ (hm (by simp [extra, h]))
    · exact Finset.mem_union_left _ (hfix h)
    · exact Finset.mem_union_left _ (hnum h)
    · exact Finset.mem_union_right _ (hm (by simp [extra, h]))
    · exact Finset.mem_union_left _ (hnum h)
  have hn : nums.card ≤ n := Finset.card_image_le.trans (Finset.card_range _).le
  have he := Finset.card_biUnion_le_card_mul (Finset.range n) extra 3
    (by
      intro i _
      unfold extra
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le _ _).trans (by simp))
  rw [Finset.card_range] at he
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le (fixedPart t) nums
  omega


theorem semantic_bound {t : Term} (ht : denoteTerm t = ⊥) (names n : Nat) :
    optimal names (workload t n) ≤ names + 1 + (fixedPart t).card + 4 * n := by
  classical
  have hs : keys denoteTerm (square t n) ⊆ {(⊥, ⊥)} := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    exact Finset.mem_singleton.mpr (Prod.ext
      (hi ▸ gated_bot ht i : denoteTerm q.1 = ⊥)
      (hj ▸ gated_bot ht j : denoteTerm q.2 = ⊥))
  have h₁ := Finset.card_le_card hs
  rw [Finset.card_singleton] at h₁
  have h₂ : (keys denoteTerm (support t n)).card ≤ (fixedPart t).card + 4 * n :=
    Finset.card_image_le.trans (support_bound t n)
  unfold optimal nodes workload
  rw [Finset.image_union]
  apply (Nat.add_le_add_left (Finset.card_union_le _ _) _).trans
  unfold keys at *
  omega

theorem stored_bound [DecidableEq X] {t : Term} {n : Nat} (names : Nat)
    (key : Term → X) (hin : Set.InjOn (fun i => key (gated t i)) (Set.Iio n)) :
    names + n ^ 2 ≤ nodes names (workload t n) key := by
  have he : ((family t n).image key).card = n := by
    rw [family, Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
    exact fun _ ha _ hb => hin (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hs : square t n ⊆ workload t n := Finset.subset_union_left
  have h := nodes_subset hs key names
  rw [square, nodes_dense, he] at h
  exact h

/-- The workload contains exactly the application nodes of the requested
programs, including all their subterms. -/
theorem workload_eq (t : Term) (n : Nat) :
    workload t n = (square t n).biUnion fun p => applications (.app p.1 p.2) := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_biUnion.mpr ⟨p, h, by simp [applications]⟩
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩,
        by simp [applications, hpx]⟩
  · intro hp
    obtain ⟨⟨x, y⟩, h, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    simp only [applications, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | hp | hp
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hp⟩)

theorem exceeds {t : Term} (ht : denoteTerm t = ⊥) (names factor n : Nat)
    (hn : max (names + 1 + (fixedPart t).card) (5 * factor + 1) ≤ n) :
    factor * optimal names (workload t n) < names + n ^ 2 := by
  have h₁ : optimal names (workload t n) ≤ 5 * n := by
    have := semantic_bound ht names n
    omega
  calc
    _ ≤ factor * (5 * n) := Nat.mul_le_mul_left _ h₁
    _ = 5 * factor * n := by ring
    _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ names + n ^ 2 := by rw [sq]; omega

/-- No fixed factor suffices uniformly over all finite application workloads.
The repeated input t works simultaneously for all sizes and all factors. -/
theorem unbounded [DecidableEq X] (key : Term → Nat → Term → X) (hs : Sound key)
    (effective : ∀ U, REPred (Collision key U)) :
    ∃ t, ∀ names factor : Nat, ∃ cutoff : Nat, ∀ n ≥ cutoff,
      factor * optimal names (workload t n) < nodes names (workload t n) (key t n) := by
  obtain ⟨t, ht, hi⟩ := missed key hs effective
  refine ⟨t, fun names factor => ⟨max (names + 1 + (fixedPart t).card) (5 * factor + 1),
    fun n hn => ?_⟩⟩
  exact (exceeds ht names factor n hn).trans_le (stored_bound names _ (hi n))

/-- Even an upper estimate that returns only a number, without producing
a graph or equality proofs, cannot guarantee a constant factor. -/
theorem count_obstruction (names : Nat) (estimate : Nat × Nat → Nat)
    (computable : Computable estimate)
    (upper : ∀ t n, optimal names (workload t n) ≤ estimate (encodeTerm t, n)) :
    ∃ t, denoteTerm t = ⊥ ∧ ∀ n, names + n ^ 2 ≤ estimate (encodeTerm t, n) := by
  classical
  obtain ⟨U, hU⟩ := exists_universal
  have he (c : Nat.Partrec.Code) : denoteTerm (haltTerm U c) = natCode.val (c.eval 0) := by
    change app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU]
  let test := fun (c : Nat.Partrec.Code) (n : Nat) =>
    estimate (encodeTerm (haltTerm U c), n) < names + n * n
  have hc : Computable₂ fun c n => decide (test c n) :=
    Primrec.nat_lt.decide.to_comp.comp
      (computable.comp (((computable_haltTerm U).comp Computable.fst).pair Computable.snd))
      (Primrec.nat_add.to_comp.comp (Computable.const names)
        (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd))
  have hp : Partrec fun c => Nat.rfind fun n => Part.some (decide (test c n)) :=
    Partrec.rfind (Computable.partrec hc).to₂
  by_contra! hn
  refine ComputablePred.halting_problem_not_re 0 (hp.dom_re.of_eq fun c => ?_)
  constructor
  · intro hd hh
    obtain ⟨n, hmem⟩ := Part.dom_iff_mem.mp hd
    have heq : test c n := by simpa using Nat.rfind_spec hmem
    have hm := (he c).trans (natCode.val_of_mem (Part.get_mem hh))
    change denoteTerm _ = num _ at hm
    have hin : Set.InjOn (fun i => denoteTerm (gated (haltTerm U c) i)) (Set.Iio n) := by
      intro i _ j _ eq
      dsimp only at eq
      rw [gated_num hm, gated_num hm] at eq
      exact num_injective eq
    have low := (stored_bound names denoteTerm hin).trans (upper _ n)
    rw [sq] at low
    exact heq.not_ge low
  · intro hd
    obtain ⟨n, h⟩ := hn _ ((he c).trans (natCode.val_of_not_dom hd))
    rw [sq] at h
    refine Nat.rfind_dom.mpr ⟨n, ?_, fun _ => by simp⟩
    simpa using (show test c n from h)

theorem no_constant_factor (names : Nat) (estimate : Nat × Nat → Nat)
    (computable : Computable estimate)
    (upper : ∀ t n, optimal names (workload t n) ≤ estimate (encodeTerm t, n)) :
    ∃ t, ∀ factor : Nat, ∃ cutoff : Nat, ∀ n ≥ cutoff,
      factor * optimal names (workload t n) < estimate (encodeTerm t, n) := by
  obtain ⟨t, ht, low⟩ := count_obstruction names estimate computable upper
  exact ⟨t, fun factor => ⟨_, fun n hn => (exceeds ht names factor n hn).trans_le (low n)⟩⟩

end Hstar.EGraph.Grid
