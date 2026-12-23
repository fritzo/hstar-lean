module

public import Hstar.KappaDomain.ExtBasic

/-! # The least fixed point of join in the extensional domain -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

local notation "TOP" => Top.top

private lemma miss_loop {z : K.Base} (hz : K.code (K.emptySmall, z) = z)
    {f : K.Dom} (h : K.app f ∅ ⊆ {x | x ≠ z}) : f ⊆ {x | x ≠ z} := by
  intro x hf heq
  subst x
  exact h ⟨K.emptySmall, Set.empty_subset _, hz.symm ▸ hf⟩ rfl

/-- Closing a graph that omits the least atom still omits it. -/
theorem closed_compl_loop {z : K.Base} (hz : K.code (K.emptySmall, z) = z) :
    K.app K.extRetract {x | x ≠ z} = {x | x ≠ z} := by
  let p : K.Dom := {x | x ≠ z}
  refine Set.Subset.antisymm ?_ (K.le_app_extRetract _)
  apply K.extGen.lfp_induction (p := fun e => K.app e p ⊆ p)
  · intro e he hle
    have hb : K.app e ∅ = ∅ :=
      Set.subset_empty_iff.mp ((K.app_mono_left ∅ hle).trans K.app_extRetract_bot.le)
    have hp : K.app p ∅ ⊆ p := by
      rintro x ⟨w, hw, h⟩ heq
      subst x
      have hw' : w = K.emptySmall := Subtype.ext (Set.subset_empty_iff.mp hw)
      exact h (hw' ▸ hz)
    change K.app (K.combFun ∪ K.extStep e ∪ K.selfComp e) p ⊆ p
    rw [K.app_union_left, K.app_union_left, K.app_selfComp]
    refine Set.union_subset (Set.union_subset (K.miss_loop hz ?_) (K.miss_loop hz ?_))
      ((K.app_mono_right e he).trans he)
    · rw [K.app_combFun_app]
      exact hp
    · rw [K.app_extStep_app, hb]
      exact (K.app_mono_right e hp).trans he
  · rintro s h b ⟨w, hw, g⟩
    obtain ⟨e, he, hg⟩ := Set.mem_sUnion.mp g
    exact h e he ⟨w, hw, hg⟩

theorem appE_combY_combJ_ne_top : K.appE K.combY_E K.combJ_E ≠ TOP := by
  obtain ⟨z, hz⟩ := K.exists_empty_loop
  let p : K.ExtDomain := ⟨{x | x ≠ z}, K.closed_compl_loop hz⟩
  have hp : K.appE K.combJ_E p ≤ p := by
    rw [combJ_E, K.appE_toExt]
    exact (K.app_mono_right K.extRetract (K.join_prefix hz)).trans_eq p.property
  intro h
  have he := K.appE_combY_le hp
  rw [h] at he
  exact (show (TOP : K.ExtDomain).val ⊆ p.val from he) (Set.mem_univ z) rfl

theorem appE_joinFix (x : K.ExtDomain) :
    K.appE (K.appE K.combY_E K.combJ_E) x = K.appE K.combY_E K.combJ_E ⊔ x := by
  exact (congrArg (fun f => K.appE f x) (K.appE_combY_fix K.combJ_E).symm).trans
    (K.appE_combJ _ _)

/-- A graph can return itself on two bottom arguments and be strictly
between the two extremes. -/
theorem exists_intermediate_fixed :
    ∃ x : K.ExtDomain, x = K.appE (K.appE x ⊥) ⊥ ∧ x ≠ ⊥ ∧ x ≠ TOP := by
  refine ⟨K.appE K.combY_E K.combJ_E, ?_, ?_, K.appE_combY_combJ_ne_top⟩
  · rw [K.appE_joinFix, sup_bot_eq, K.appE_joinFix, sup_bot_eq]
  · intro h
    have he := K.appE_joinFix TOP
    rw [h, K.appE_bot, sup_top_eq] at he
    have he' := congrArg Subtype.val he
    rw [K.val_topE, K.val_botE] at he'
    exact (show K.baseZero ∈ (∅ : K.Dom) from he'.symm ▸ Set.mem_univ K.baseZero)

end Hstar.KappaDomain.KappaCard
