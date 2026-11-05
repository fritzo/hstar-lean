module

public import Hstar.EtaDecoration
public import Hstar.EtaCompare
public import Hstar.EtaErrors
public import Hstar.EtaScope
import Hstar.HeadReadback
import Mathlib.Order.Fin.Basic

/-!
# Extracting a shared exact assignment from a failed eta comparison

The environment is universal after the probes are chosen. Scope invariants
keep distinct bound variables distinguishable, while exactness cancels
matching type wrappers. A single failing child becomes an eta-error pattern.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def EtaSeparates {n : Nat} (Γ : Fin n → TypeTag) (v : Fin n) (xs : List (Fin n))
    (b : Bohm n) : Prop :=
  ∃ ρ : List Bool → PairData,
    (∀ i, GeneratedPair (ρ i)) ∧
    (∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity) ∧
    ∃ e : EtaError, ∀ env : Fin n → Behavior,
      applyList (app (etaError e) (env v)) (xs.map env) ≤
        decorate ρ Γ ((Γ v).drop xs.length) b env

theorem eta_wrong_head {n : Nat} (Γ : Fin n → TypeTag) (v w : Fin n)
    (xs : List (Fin n)) (bs : BohmArgs n) (hs : EtaScope Γ v xs)
    (hk : bs.elems.length ≤ (Γ w).height)
    (hbad : w ≠ v ∨ bs.elems.length ≠ xs.length) : EtaSeparates Γ v xs (.head w bs) := by
  obtain ⟨ρ, hg, he, hc⟩ := hs.head_clash w bs.elems.length hk hbad
  refine ⟨ρ, hg, he, .top, ?_⟩
  intro env
  rw [decorate_head _ _ _ _ _ _ hk]
  have ht (x : Behavior) :
      app (probePair ρ ((Γ v).drop xs.length).type).1
        (app (probePair ρ ((Γ w).drop bs.elems.length).type).2 x) = ⊤ := by
    have h := congrArg (fun q : Behavior => app q x) hc
    simpa only [comp_apply, top_apply] using h
  rw [ht, etaError, top_apply, applyList_top]

private theorem extend_height {n : Nat} (Γ : Fin n → TypeTag) (v : Fin n)
    (xs : List (Fin n)) (N fuel : Nat) (hx : xs.length ≤ N)
    (hh : ∀ i, (N + 2) * (fuel + 1) ≤ (Γ i).height) :
    ∀ i, (N + 2) * fuel ≤ (EtaScope.extendTypes Γ v xs i).height := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · have hv := hh v
    simp only [Nat.mul_add, Nat.mul_one] at hv
    change (N + 2) * fuel ≤ ((Γ v).domain xs.length).height
    rw [TypeTag.height_domain]
    omega
  · have hi := hh i
    simp only [Nat.mul_add, Nat.mul_one] at hi
    exact Nat.le_trans (by omega) hi

private theorem reduce_height {n : Nat} (Γ : Fin n → TypeTag) (N fuel : Nat)
    (hh : ∀ i, (N + 2) * (fuel + 1) ≤ (Γ i).height) :
    ∀ i, (N + 2) * fuel ≤ (Γ i).height := by
  intro i
  have hi := hh i
  simp only [Nat.mul_add, Nat.mul_one] at hi
  omega

theorem eta_failure_extract (fuel N : Nat) {n : Nat} (b : Bohm n)
    (Γ : Fin n → TypeTag) (v : Fin n) (xs : List (Fin n))
    (hs : EtaScope Γ v xs) (hw : b.weight ≤ fuel)
    (hN : xs.length + b.weight ≤ N)
    (hΓ : ∀ i, (N + 2) * fuel ≤ (Γ i).height)
    (hf : etaCompare fuel b v xs = false) : EtaSeparates Γ v xs b := by
  induction fuel generalizing n b Γ v xs with
  | zero => have hp := b.weight_pos; omega
  | succ fuel ih =>
    have hxN : xs.length ≤ N := by omega
    have hv := hΓ v
    simp only [Nat.mul_add, Nat.mul_one] at hv
    have hh : xs.length < (Γ v).height := by omega
    have hout : 0 < ((Γ v).drop xs.length).height := by rw [TypeTag.height_drop]; omega
    cases b with
    | bot => cases hf
    | top =>
      let ρ : List Bool → PairData := fun _ => (push, pull)
      refine ⟨ρ, fun _ => push_pull_generated, fun _ => push_pull_pair, .top, ?_⟩
      intro env
      change applyList (app ⊤ (env v)) (xs.map env) ≤
        app (probePair ρ ((Γ v).drop xs.length).type).1 ((Bohm.top).denote _)
      rw [top_apply, applyList_top, Bohm.denote_top,
        probe_retraction_top ρ (fun _ => (push_apply ⊤).trans (top_apply ⊥))]
    | join a b =>
      have ha : a.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
      have hb : b.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
      have hNa : xs.length + a.weight ≤ N := by simp only [Bohm.weight] at hN; omega
      have hNb : xs.length + b.weight ≤ N := by simp only [Bohm.weight] at hN; omega
      rcases Bool.and_eq_false_iff.mp hf with hfa | hfb
      · obtain ⟨ρ, hg, he, e, hee⟩ := ih a Γ v xs hs ha hNa (reduce_height Γ N fuel hΓ) hfa
        refine ⟨ρ, hg, he, e, ?_⟩
        intro env
        apply (hee env).trans
        unfold decorate
        rw [Bohm.denote_join]
        exact app_mono le_rfl le_sup_left
      · obtain ⟨ρ, hg, he, e, hee⟩ := ih b Γ v xs hs hb hNb (reduce_height Γ N fuel hΓ) hfb
        refine ⟨ρ, hg, he, e, ?_⟩
        intro env
        apply (hee env).trans
        unfold decorate
        rw [Bohm.denote_join]
        exact app_mono le_rfl le_sup_right
    | lam b =>
      let Δ := EtaScope.extendTypes Γ v xs
      let ys := xs.map Fin.succ ++ [0]
      have hb : b.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
      have hNb : ys.length + b.weight ≤ N := by
        simp only [ys, List.length_append, List.length_map, List.length_singleton]
        simp only [Bohm.weight] at hN
        omega
      obtain ⟨ρ, hg, he, e, hee⟩ := ih b Δ v.succ ys (hs.extend hh) hb hNb
        (extend_height Γ v xs N fuel hxN hΓ) hf
      have ho : (Δ v.succ).drop ys.length = ((Γ v).drop xs.length).right := by
        change (Γ v).drop (xs.map Fin.succ ++ [0]).length = _
        rw [List.length_append, List.length_map, List.length_singleton, ← TypeTag.drop_right]
      refine ⟨ρ, hg, he, e, ?_⟩
      intro env
      apply Algebra.le_of_app_le
      intro x
      change app (applyList (app (etaError e) (env v)) (xs.map env)) x ≤
        app (decorate ρ Γ ((Γ v).drop xs.length) (.lam b) env) x
      rw [decorate_lam_at _ _ _ _ _ _ hout]
      have ht := hee (Fin.cases x env)
      rw [ho] at ht
      simp only [ys, Fin.cases_succ, eta_values_extend, applyList_append, applyList] at ht
      exact ht
    | kon b =>
      let Δ := EtaScope.extendTypes Γ v xs
      let ys := xs.map Fin.succ ++ [0]
      have hb : (b.rename Fin.succ).weight ≤ fuel := by
        rw [Bohm.weight_rename]
        simp only [Bohm.weight] at hw
        omega
      have hNb : ys.length + (b.rename Fin.succ).weight ≤ N := by
        simp only [ys, List.length_append, List.length_map, List.length_singleton, Bohm.weight_rename]
        simp only [Bohm.weight] at hN
        omega
      obtain ⟨ρ, hg, he, e, hee⟩ := ih (b.rename Fin.succ) Δ v.succ ys (hs.extend hh) hb hNb
        (extend_height Γ v xs N fuel hxN hΓ) hf
      have ho : (Δ v.succ).drop ys.length = ((Γ v).drop xs.length).right := by
        change (Γ v).drop (xs.map Fin.succ ++ [0]).length = _
        rw [List.length_append, List.length_map, List.length_singleton, ← TypeTag.drop_right]
      refine ⟨ρ, hg, he, e, ?_⟩
      intro env
      apply Algebra.le_of_app_le
      intro x
      change app (applyList (app (etaError e) (env v)) (xs.map env)) x ≤
        app (decorate ρ Γ ((Γ v).drop xs.length) (.kon b) env) x
      rw [decorate_kon_at _ _ _ _ _ _ hout]
      have ht := hee (Fin.cases x env)
      rw [ho] at ht
      simp only [ys, Fin.cases_succ, eta_values_extend, applyList_append, applyList] at ht
      exact ht
    | head w bs =>
      have hk : bs.elems.length ≤ (Γ w).height := by
        have hl := bs.length_le_weight
        have hgw := hΓ w
        simp only [Nat.mul_add, Nat.mul_one] at hgw
        simp only [Bohm.weight] at hN
        omega
      by_cases hwv : w = v
      · subst w
        by_cases hlen : bs.elems.length = xs.length
        · have htest : bs.test (fun b i => etaCompare fuel b i []) xs = false := by
            simpa only [etaCompare, beq_self_eq_true, Bool.true_and] using hf
          obtain ⟨as, cs, pre, post, a, i, has, hxs, hpre, hpost, hfa⟩ :=
            bs.test_failed_argument (fun b i => etaCompare fuel b i []) xs hlen htest
          have ham : a ∈ bs.elems := by rw [has]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self))
          have haw := bs.weight_le_of_mem a ham
          have ha : a.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
          have hNa : 0 + a.weight ≤ N := by simp only [Bohm.weight] at hN; simp; omega
          obtain ⟨ρ, hg, he, e, hee⟩ := ih a Γ i [] (hs.child_split pre post i hxs) ha hNa
            (reduce_height Γ N fuel hΓ) hfa
          refine ⟨ρ, hg, he, .child pre.length post.length e, ?_⟩
          intro env
          rw [decorate_head _ _ _ _ _ _ hk, hlen, probe_roundtrip ρ he]
          rw [hxs, List.map_append, List.map_cons,
            etaError_child_apply e pre.length post.length _ _ (pre.map env) (post.map env)
              (List.length_map _) (List.length_map _)]
          rw [BohmArgs.values_elems, has, List.map_append, List.map_cons]
          have hc := hee env
          change app (etaError e) (env i) ≤
            app (probePair ρ (Γ i).type).1 (a.denote (decorateEnv ρ Γ env)) at hc
          rw [hs.type_split pre post i hxs] at hc
          have hb := tagRetractArgs_argument_bound ρ (Γ v)
            (as.map (Bohm.denote (decorateEnv ρ Γ env)))
            (cs.map (Bohm.denote (decorateEnv ρ Γ env)))
            (a.denote (decorateEnv ρ Γ env)) (app (etaError e) (env i)) (env v)
            (by simpa only [List.length_map, hpre] using hc)
          simpa only [List.length_map, hpre, hpost] using hb
        · exact eta_wrong_head Γ v v xs bs hs hk (Or.inr hlen)
      · exact eta_wrong_head Γ v w xs bs hs hk (Or.inl hwv)

private theorem singleton_decorate (ρ : List Bool → PairData) (t : TypeTag)
    (b : Bohm 1) (f : Behavior) :
    decorate ρ (fun _ : Fin 1 => t) t b (Fin.cases f Fin.elim0) =
      app (probePair ρ t.type).1
        (b.denote (Fin.cases (app (probePair ρ t.type).2 f) Fin.elim0)) := by
  unfold decorate
  congr 1
  apply congrArg (fun env => b.denote env)
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem eta_failure_clash_lambda (fuel : Nat) (b : Bohm 1) (hw : b.weight ≤ fuel)
    (hf : etaCompare fuel b 0 [] = false) :
    GeneratedClash ((Bohm.lam b).denote Fin.elim0) := by
  let t : TypeTag := ⟨(b.weight + 2) * fuel, []⟩
  obtain ⟨ρ, hg, he, e, hb⟩ := eta_failure_extract fuel b.weight b (fun _ : Fin 1 => t) 0 []
    (EtaScope.initial t) hw (by simp) (fun _ => Nat.le_refl _) hf
  let p := probePair ρ t.type
  have hp : GeneratedPair p := probePair_generated ρ hg t.type
  have hbound : etaError e ≤ pairConjugate p ((Bohm.lam b).denote Fin.elim0) := by
    apply Algebra.le_of_app_le
    intro f
    change app (etaError e) f ≤
      app (Algebra.comp p.1 (Algebra.comp ((Bohm.lam b).denote Fin.elim0) p.2)) f
    rw [comp_apply, comp_apply, Bohm.denote_lam_apply]
    have h := hb (Fin.cases f Fin.elim0)
    change app (etaError e) f ≤ decorate ρ (fun _ : Fin 1 => t) t b (Fin.cases f Fin.elim0) at h
    rw [singleton_decorate] at h
    exact h
  exact GeneratedClash.of_conjugate hp ((etaError_generatedClash e).mono hbound)

theorem identity_failure_clash (fuel : Nat) (b : Bohm 0) (hw : b.weight ≤ fuel)
    (hf : identityCompare fuel b = false) : GeneratedClash (b.denote Fin.elim0) := by
  induction fuel generalizing b with
  | zero => have hp := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => cases hf
    | top => rw [Bohm.denote_top]; exact etaError_generatedClash .top
    | join a b =>
      have ha : a.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
      have hb : b.weight ≤ fuel := by simp only [Bohm.weight] at hw; omega
      rcases Bool.and_eq_false_iff.mp hf with hfa | hfb
      · apply (ih a ha hfa).mono
        rw [Bohm.denote_join]
        exact le_sup_left
      · apply (ih b hb hfb).mono
        rw [Bohm.denote_join]
        exact le_sup_right
    | lam b =>
      apply eta_failure_clash_lambda fuel b ?_ hf
      simp only [Bohm.weight] at hw
      omega
    | kon b =>
      have hb : (b.rename (m := 1) Fin.elim0).weight ≤ fuel := by
        rw [Bohm.weight_rename]
        simp only [Bohm.weight] at hw
        omega
      have hc := eta_failure_clash_lambda fuel (b.rename (m := 1) Fin.elim0) hb hf
      have he : (Bohm.lam (b.rename (m := 1) Fin.elim0)).denote Fin.elim0 =
          (Bohm.kon b).denote Fin.elim0 := by
        apply ext
        intro x
        rw [Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_kon_apply]
        congr 1
        funext i
        exact Fin.elim0 i
      rw [he] at hc
      exact hc
    | head v _ => exact Fin.elim0 v

theorem bohm_not_le_identity_clash (b : Bohm 0)
    (hb : ¬ b.denote Fin.elim0 ≤ Algebra.denote .identity) : GeneratedClash (b.denote Fin.elim0) :=
  identity_failure_clash b.weight b le_rfl (identityCompare_false_of_not_le _ _ hb)

end Hstar.Observation.Behavior
