module

public import Hstar.Oracle.Boundedness

/-! # Which local comparison laws force induction? -/

@[expose] public noncomputable section

namespace Hstar.QLess

open EffectiveHierarchy OrdinalApprox

variable {α : Type}

/-- Introduction only at the final table, and necessity tested by deleting
one child from that table. No requirements on hypothetical extra rows. -/
structure TreeLaws (F : Set α →o Set α) (q : Nat → α) (child : Nat → Nat → Prop) : Prop where
  intro : ∀ n, (∀ i, child i n → q i ∈ F.lfp) → q n ∈ F.lfp
  delete : ∀ n i, child i n → q n ∉ F (F.lfp \ {q i})

namespace TreeLaws

variable {F : Set α →o Set α} {q : Nat → α} {child : Nat → Nat → Prop}

theorem necessary (h : TreeLaws F q child) {R : Set α} (hr : R ⊆ F.lfp)
    {n : Nat} (hn : q n ∈ F R) (i : Nat) (hi : child i n) : q i ∈ R := by
  by_contra hm
  apply h.delete n i hi
  exact F.mono (show R ⊆ F.lfp \ {q i} from fun a ha =>
    ⟨hr ha, fun he => hm ((show a = q i from he) ▸ ha)⟩) hn

theorem mem_iff (h : TreeLaws F q child) (n : Nat) : q n ∈ F.lfp ↔ Acc child n := by
  constructor
  · intro hn
    let R := {a | a ∈ F.lfp ∧ ∀ i, q i = a → Acc child i}
    have sub : R ⊆ F.lfp := fun _ ha => ha.1
    have closed : F R ≤ R := by
      intro a ha
      refine ⟨?_, ?_⟩
      · simpa only [OrderHom.map_lfp] using (F.mono sub ha : a ∈ F F.lfp)
      · intro i hi
        subst a
        exact .intro i fun j hj => (h.necessary sub ha j hj).2 j rfl
    exact (F.lfp_le closed hn).2 n rfl
  · intro hn
    induction hn with
    | intro i _ ih => exact h.intro i ih

theorem hard {code : α → Nat} (hc : Function.Injective code)
    (laws : ∀ e : Nat → Bool, Primrec e → ∃ q : Nat → α, Primrec (code ∘ q) ∧
      TreeLaws F q (fun i n => e (Nat.pair n i) = true))
    {P : Nat → Prop} (hp : Coanalytic P) :
    ∃ f : Nat → Nat, Primrec f ∧ ∀ n, f n ∈ code '' F.lfp ↔ P n := by
  obtain ⟨e, r, he, hr, ha⟩ := hp.has_computable_accessibility
  obtain ⟨q, hq, h⟩ := laws e he
  exact ⟨_, hq.comp hr, fun n => hc.mem_set_image.trans ((h.mem_iff _).trans (ha n).symm)⟩

/-- Final-table unfolding alone admits a spurious self-loop. -/
theorem unfolding_insufficient :
    ∃ F : Set Nat →o Set Nat, (∀ n, n ∈ F.lfp ↔ ∀ i, i = n → i ∈ F.lfp) ∧
      0 ∈ F.lfp ∧ ¬ Acc (fun i n : Nat => i = n) 0 := by
  let G : Set Nat →o Set Nat := ⟨fun _ => Set.univ, monotone_const⟩
  refine ⟨G, by simp, ?_, ?_⟩
  · rw [← OrderHom.map_lfp G]
    exact Set.mem_univ _
  · intro h
    exact (h.rank_lt_of_rel rfl).false

end TreeLaws

open Trees

theorem treeLaws {edge : Observation.Behavior} {child : Nat → Nat → Prop} (he : ComputesChild edge child) :
    TreeLaws step (query edge) child where
  intro n h := by
    have hm := (query_mem_step_iff he step.lfp n).mpr h
    rwa [OrderHom.map_lfp] at hm
  delete n i hi h := ((query_mem_step_iff he _ n).mp h i hi).2 rfl

/-- Every primitive recursive tree has a primitive recursive family of
row names satisfying the two weaker laws. -/
theorem treeLaws_uniform (e : Nat → Bool) (he : Primrec e) :
    ∃ q : Nat → Term × Term, Primrec (pairIndex ∘ q) ∧
      TreeLaws step q (fun i n => e (Nat.pair n i) = true) := by
  obtain ⟨c, hc⟩ := exists_computesChild he.to_comp
  exact ⟨_, primrec_query c, treeLaws hc⟩

theorem mem_stage_iff (o : Ordinal.{0}) (p : Term × Term) :
    p ∈ stage o ↔ ∃ i < o, p ∈ step (stage i) := by
  rw [stage, lfpApprox, sup_of_le_right bot_le]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop, stage]

theorem query_stage_iff {edge : Observation.Behavior} {child : Nat → Nat → Prop}
    (he : ComputesChild edge child) (o : Ordinal.{0}) (n : Nat) :
    query edge n ∈ stage o ↔ ∃ h : Acc child n, h.rank < o := by
  induction o using WellFoundedLT.induction generalizing n with
  | ind o ih =>
    rw [mem_stage_iff]
    constructor
    · rintro ⟨i, hi, hm⟩
      have hc := fun j hj => (ih i hi j).mp ((query_mem_step_iff he _ n).mp hm j hj)
      refine ⟨.intro n (fun j hj => (hc j hj).choose), lt_of_le_of_lt ?_ hi⟩
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun j => Order.succ_le_iff.mpr (hc j.val j.property).choose_spec
    · rintro ⟨h, hl⟩
      exact ⟨_, hl, (query_mem_step_iff he _ n).mpr fun j hj =>
        (ih _ hl j).mpr ⟨h.inv hj, h.rank_lt_of_rel hj⟩⟩

end Hstar.QLess
