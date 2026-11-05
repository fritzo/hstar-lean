module

public import Hstar.ProbeTags
import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

/-! Type regions and variable sharing during comparison with an eta-expanded head. -/

@[expose] public section

namespace Hstar

structure EtaScope {n : Nat} (Γ : Fin n → TypeTag) (v : Fin n) (xs : List (Fin n)) : Prop where
  leaf_injective : Function.Injective (fun i => (Γ i).leaf)
  height_bound : xs.length ≤ (Γ v).height
  argument_type : ∀ k (hk : k < xs.length), Γ xs[k] = (Γ v).domain k
  region : ∀ i, (Γ v).path <+: (Γ i).leaf → i = v ∨ i ∈ xs

namespace EtaScope

def extendTypes {n : Nat} (Γ : Fin n → TypeTag) (v : Fin n) (xs : List (Fin n)) :
    Fin (n + 1) → TypeTag := Fin.cases ((Γ v).domain xs.length) Γ

theorem fresh_domain {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (hh : xs.length < (Γ v).height) (j : Fin n) :
    ((Γ v).domain xs.length).leaf ≠ (Γ j).leaf := by
  intro he
  have hp := ((Γ v).path_prefix_domain xs.length).trans
    (((Γ v).domain xs.length).path_prefix_leaf)
  rw [he] at hp
  rcases h.region j hp with hj | hj
  · subst j
    have hd := ((Γ v).domain xs.length).path_prefix_leaf
    rw [he] at hd
    exact (Γ v).domain_not_prefix_leaf xs.length hh hd
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj
    have ht : Γ j = (Γ v).domain k := by rw [← hget]; exact h.argument_type k hk
    have hd := ((Γ v).domain xs.length).path_prefix_leaf
    rw [he, ht] at hd
    exact (Γ v).domain_regions_disjoint xs.length k (by omega)
      (List.replicate ((Γ v).domain k).height true) hd

theorem extend {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (hh : xs.length < (Γ v).height) :
    EtaScope (extendTypes Γ v xs) v.succ (xs.map Fin.succ ++ [0]) := by
  have hfresh := h.fresh_domain hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j he => False.elim (hfresh j he)) j
    · refine Fin.cases (fun he => False.elim (hfresh i he.symm))
        (fun j he => congrArg Fin.succ (h.leaf_injective he)) j
  · simpa only [List.length_append, List.length_map, List.length_singleton,
      extendTypes, Fin.cases_succ] using Nat.succ_le_of_lt hh
  · intro k hk
    have hk' : k < xs.length + 1 := by simpa only [List.length_append,
      List.length_map, List.length_singleton] using hk
    by_cases hlt : k < xs.length
    · have hm : k < (xs.map Fin.succ).length := by simpa only [List.length_map] using hlt
      rw [List.getElem_append_left hm, List.getElem_map]
      exact h.argument_type k hlt
    · have he : k = xs.length := by omega
      subst k
      rw [List.getElem_concat_length (by simp) hk]
      rfl
  · intro i
    refine Fin.cases ?_ (fun i hp => ?_) i
    · intro _hp
      exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
    · rcases h.region i hp with hi | hi
      · exact Or.inl (congrArg Fin.succ hi)
      · exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hi, rfl⟩)))

theorem child {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (k : Nat) (hk : k < xs.length) :
    EtaScope Γ xs[k] [] := by
  have ht := h.argument_type k hk
  refine ⟨h.leaf_injective, Nat.zero_le _, ?_, ?_⟩
  · intro i hi
    cases hi
  · intro j hj
    have hp : (Γ v).path <+: (Γ j).leaf := by
      have hp := (Γ v).path_prefix_domain k
      rw [← ht] at hp
      exact hp.trans hj
    rcases h.region j hp with hv | hmem
    · subst j
      rw [ht] at hj
      have hb := h.height_bound
      exact False.elim ((Γ v).domain_not_prefix_leaf k (by omega) hj)
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have htj : Γ j = (Γ v).domain i := by rw [← hget]; exact h.argument_type i hi
      by_cases he : i = k
      · apply Or.inl
        apply h.leaf_injective
        change (Γ j).leaf = (Γ xs[k]).leaf
        rw [htj, ht, he]
      · rw [ht, htj] at hj
        exact False.elim ((Γ v).domain_regions_disjoint k i (Ne.symm he)
          (List.replicate ((Γ v).domain i).height true) hj)

theorem initial (t : TypeTag) : EtaScope (fun _ : Fin 1 => t) 0 [] := by
  refine ⟨?_, Nat.zero_le _, ?_, ?_⟩
  · intro i j _h
    exact Subsingleton.elim i j
  · intro k hk
    cases hk
  · intro i _h
    exact Or.inl (Subsingleton.elim i 0)

theorem type_split {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (pre post : List (Fin n)) (i : Fin n)
    (he : xs = pre ++ i :: post) : Γ i = (Γ v).domain pre.length := by
  have hk : pre.length < xs.length := by rw [he, List.length_append, List.length_cons]; omega
  have hg : xs[pre.length] = i := by simp [he]
  have ht := h.argument_type pre.length hk
  rw [hg] at ht
  exact ht

theorem child_split {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (pre post : List (Fin n)) (i : Fin n)
    (he : xs = pre ++ i :: post) : EtaScope Γ i [] := by
  have hk : pre.length < xs.length := by rw [he, List.length_append, List.length_cons]; omega
  have hg : xs[pre.length] = i := by simp [he]
  simpa only [hg] using h.child pre.length hk

theorem head_clash {n : Nat} {Γ : Fin n → TypeTag} {v : Fin n} {xs : List (Fin n)}
    (h : EtaScope Γ v xs) (w : Fin n) (k : Nat) (hk : k ≤ (Γ w).height)
    (hbad : w ≠ v ∨ k ≠ xs.length) :
    Observation.Behavior.TypeClash ((Γ v).drop xs.length).type ((Γ w).drop k).type := by
  apply TypeTag.clash_of_ne
  intro he
  have hl := congrArg TypeTag.leaf he
  rw [TypeTag.leaf_drop _ _ h.height_bound, TypeTag.leaf_drop _ _ hk] at hl
  have hw := h.leaf_injective hl
  subst w
  have hd := congrArg TypeTag.height he
  rw [TypeTag.height_drop, TypeTag.height_drop] at hd
  rcases hbad with hv | hn
  · exact hv rfl
  · apply hn
    have hb := h.height_bound
    omega

end EtaScope
end Hstar
