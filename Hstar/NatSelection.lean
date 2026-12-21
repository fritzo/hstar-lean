module

public import Hstar.TestableNat
public import Hstar.SelectionBound
import Hstar.SelectionData

/-!
# Scott naturals and two-input observations

A finite prefix closes the remaining tail to TOP. Every prefix has
selection bound two. A non-bottom test result supplies a depth at which
the prefix distinguishes the full value from every smaller closed value.
-/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

def natPrefix : Nat → Behavior
  | 0 => TOP
  | n + 1 => maybeType (natPrefix n)

theorem natPrefix_closure (n : Nat) : IsClosure (natPrefix n) := by
  cases n with
  | zero =>
    exact isClosure_of_extensive_idempotent (fun _ => by rw [natPrefix, top_apply]; exact _root_.le_top)
      (fun _ => by rw [natPrefix, top_apply, top_apply])
  | succ => exact closure_intersection _ _

theorem natPrefix_selection (n : Nat) : SelectionBound 2 (natPrefix n) := by
  induction n with
  | zero =>
    intro ι v
    refine ⟨∅, by simp, fun y hy _ _ => ?_⟩
    rw [natPrefix, top_apply] at hy
    exact _root_.le_top.trans_eq hy
  | succ n ih => exact SelectionBound.maybe ih (natPrefix_closure n)

private theorem prefix_inr_le (n : Nat) (u : Behavior) :
    app (natPrefix (n + 1)) (inr u) ≤ inr (app (natPrefix n) u) := by
  have h := natPrefix_closure n
  have he := (maybeType_fixed_iff h).mpr (.inr (.inr (.inr
    ⟨_, rfl, h.idempotent u⟩)))
  exact (app_mono le_rfl (app_mono le_rfl (h.extensive u))).trans_eq he

private theorem tag_test {x y : Behavior} (h : x ≤ y) (u v : Behavior) :
    app (app x u) v ≤ app (app y u) v := app_mono (app_mono h le_rfl) le_rfl

private theorem prefix_reflect (n : Nat) (x y : Behavior)
    (hx : app natType x = x) (hy : app natType y = y) (hle : y ≤ x)
    (ht : app (unfold natTestStep n) x ≠ ⊥) (hp : x ≤ app (natPrefix n) y) : x = y := by
  induction n generalizing x y with
  | zero => exact (ht (bot_apply _)).elim
  | succ n ih =>
    have hbot : app (natPrefix (n + 1)) ⊥ = ⊥ :=
      (maybeType_fixed_iff (natPrefix_closure n)).mpr (.inr (.inl rfl))
    have hk : app (natPrefix (n + 1)) K = K :=
      (maybeType_fixed_iff (natPrefix_closure n)).mpr (.inr (.inr (.inl rfl)))
    rcases (natType_fixed_iff y).mp hy with rfl | rfl | rfl | ⟨u, rfl, hu⟩
    · exact le_antisymm _root_.le_top hle
    · exact le_antisymm (hp.trans_eq hbot) hle
    · exact le_antisymm (hp.trans_eq hk) hle
    have hp' := hp.trans (prefix_inr_le n u)
    rcases (natType_fixed_iff x).mp hx with rfl | rfl | rfl | ⟨v, rfl, hv⟩
    · have := tag_test hp' ⊥ ⊥
      simp [top_apply, inr_apply, bot_apply] at this
    · exact le_antisymm _root_.bot_le hle
    · have := tag_test hp' TOP ⊥
      simp [k_apply, inr_apply, bot_apply] at this
    change app (app natTestStep (unfold natTestStep n)) (inr v) ≠ ⊥ at ht
    rw [natTestStep_apply, inr_apply] at ht
    have hv' : app (unfold natTestStep n) v ≠ ⊥ := fun he =>
      ht ((congrArg (app rawSemi) he).trans ((rawSemi_fixed_iff _).mpr (.inl rfl)))
    exact congrArg inr (ih _ _ hv hu (SelectionBound.inr_reflect _ _ hle) hv'
      (SelectionBound.inr_reflect _ _ hp'))

theorem natType_reflect (x : Behavior) (ht : app natTest (app natType x) ≠ ⊥) :
    ∃ n, ∀ y, y ≤ x → app (natPrefix n) x ≤ app (natPrefix n) y →
      app natType x = app natType y := by
  have he : ∃ n, app (unfold natTestStep n) (app natType x) ≠ ⊥ := by
    by_contra! h
    exact ht (le_bot_iff.mp ((fixed_app_le_iff_unfold _ _ _).mpr fun n => (h n).le))
  obtain ⟨n, hn⟩ := he
  have hf (m : Nat) (z : Behavior) (hz : app (natPrefix m) z = z) : app natType z = z := by
    induction m generalizing z with
    | zero =>
      rw [natPrefix, top_apply] at hz
      exact (natType_fixed_iff _).mpr (.inl hz.symm)
    | succ m ih =>
      apply (natType_fixed_iff _).mpr
      rcases (maybeType_fixed_iff (natPrefix_closure m)).mp hz with h | h | h | ⟨u, h, hu⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨_, h, ih _ hu⟩))
  refine ⟨n, fun y hy hp => prefix_reflect n _ _ (natType_isClosure.idempotent _)
    (natType_isClosure.idempotent _) (app_mono le_rfl hy) hn ?_⟩
  have hc := natPrefix_closure n
  have hl := (app_mono (le_refl natType) (hc.extensive x)).trans_eq (hf n _ (hc.idempotent x))
  exact hl.trans (hp.trans (app_mono le_rfl (natType_isClosure.extensive y)))

theorem natType_cover {ι : Type} (v : ι → Behavior) (x : Behavior)
    (hc : ∀ args, args ∈ x.traces ↔ ∃ i, args ∈ (v i).traces)
    (ht : app natTest (app natType x) ≠ ⊥) :
    ∃ s : Finset ι, s.card ≤ 2 ∧ app natType x = app natType (s.sup v) := by
  obtain ⟨n, hn⟩ := natType_reflect x ht
  obtain ⟨s, hs, he⟩ := (natPrefix_selection n).cover (natPrefix_closure n) v x hc
  exact ⟨s, hs, hn _ (Finset.sup_le fun i _ => (traces_le_iff _ _).mp
    fun args ha => (hc args).mpr ⟨i, ha⟩) he.le⟩

theorem natType_aConstructor (g : Behavior)
    (ht : app natTest (app natType (app Behavior.aConstructor g)) ≠ ⊥) :
    ∃ s : Finset JoinDegree.Instance, s.card ≤ 2 ∧
      app natType (app Behavior.aConstructor g) = app natType (s.sup (JoinDegree.callback g)) :=
  natType_cover _ _ (JoinDegree.callback_cover g) ht

theorem natType_degree_of_strict (g : Behavior)
    (hg : ∀ x, app natType x = x → app natTest x = ⊥ → app g x = ⊥) :
    JoinDegree 2 (Algebra.comp g natType) := by
  classical
  intro s z hn
  rw [Behavior.comp_apply] at hn
  have ht : app natTest (app natType (s.sup id)) ≠ ⊥ :=
    fun he => hn ((hg _ (natType_isClosure.idempotent _) he).le.trans _root_.bot_le)
  obtain ⟨n, hn'⟩ := natType_reflect _ ht
  obtain ⟨t, hs, he⟩ := natPrefix_selection n (fun i : ↥s => i.val)
  let u := t.image Subtype.val
  have hu : u ⊆ s := Finset.image_subset_iff.mpr (fun j _ => j.property)
  have hc := natPrefix_closure n
  have hl : s.sup id ≤ app (natPrefix n) (u.sup id) := by
    apply Finset.sup_le
    intro i hi
    refine he _ (hc.idempotent (u.sup id)) (fun j hj => ?_) ⟨i, hi⟩
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hj)).trans (hc.extensive _)
  have h := hn' (u.sup id) (Finset.sup_mono hu) ((app_mono le_rfl hl).trans_eq (hc.idempotent _))
  refine ⟨u, hu, Finset.card_image_le.trans hs, ?_⟩
  rwa [Behavior.comp_apply, ← h]

theorem nat_testOn_degree : JoinDegree 2 nat.testOn ∧ ¬ JoinDegree 1 nat.testOn := by
  refine ⟨natType_degree_of_strict natTest (fun _ _ h => h), ?_⟩
  intro hd
  have h := (joinDegree_one_iff _).mp hd (numeral 0) (numeral 1)
  have mix : app natType (numeral 0 ⊔ numeral 1) = TOP := by
    let x := numeral 0 ⊔ numeral 1
    have he : app (maybeType natType) (app natType x) = app natType x := by
      rw [← natType_unfold, natType_isClosure.idempotent]
    have hm := ((refine_fixed_iff closure_maybeCast).mp he).1
    have hl : K ⊔ inr ⊥ ≤ app natType x :=
      (show K ⊔ inr ⊥ ≤ K ⊔ inr K from sup_le_sup le_rfl (app_mono le_rfl _root_.bot_le)).trans
        (natType_isClosure.extensive x)
    exact le_antisymm _root_.le_top (maybeCast_mixed.ge.trans ((app_mono le_rfl hl).trans_eq hm))
  change app (Algebra.comp natTest natType) _ =
    app (Algebra.comp natTest natType) _ ⊔ app (Algebra.comp natTest natType) _ at h
  have hp (n : Nat) : app natTest (numeral n) = Algebra.denote Term.identity := natTest_numeral _
  simp only [Behavior.comp_apply, mix, natTest_top, natType_numeral, hp, sup_idem] at h
  exact Verdict.identity_ne_top h.symm

local notation "SUC" => (Algebra.denote Term.inr : Behavior)

private theorem partial_le_numeral {i n : Nat} (h : i ≤ n) :
    unfold SUC i ≤ numeral n := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact _root_.bot_le
  | succ n ih =>
    cases i with
    | zero => exact _root_.bot_le
    | succ i =>
      change inr (unfold SUC i) ≤ inr (numeral n)
      exact app_mono le_rfl (ih (by omega))

private theorem limit_not_le_numeral (n : Nat) : ¬ fixed SUC ≤ numeral n := by
  induction n with
  | zero =>
    intro h
    rw [fixed_unfold] at h
    have he := tag_test h ⊥ TOP
    change app (app (inr (fixed SUC)) ⊥) TOP ≤ app (app K ⊥) TOP at he
    simp [inr_apply, top_apply, k_apply] at he
  | succ n ih =>
    intro h
    rw [fixed_unfold] at h
    exact ih (SelectionBound.inr_reflect _ _ h)

theorem natLimit_cover (args : List Observation.Code) :
    args ∈ (fixed SUC).traces ↔ ∃ i, args ∈ (unfold SUC i).traces := by
  rw [traces_fixed, Set.mem_iUnion]

theorem natLimit_no_finite (s : Finset Nat) :
    app natType (fixed SUC) ≠ app natType (s.sup (unfold SUC)) := by
  intro h
  let n := s.sup id
  have hl : s.sup (unfold SUC) ≤ numeral n :=
    Finset.sup_le fun _ hi => partial_le_numeral (Finset.le_sup (f := id) hi)
  exact limit_not_le_numeral n ((natType_isClosure.extensive _).trans
    (h.le.trans ((app_mono le_rfl hl).trans_eq (natType_numeral _))))

theorem natLimit_test : app nat.testOn (fixed SUC) = ⊥ := by
  by_contra h
  obtain ⟨s, _, he⟩ := natType_cover _ _ natLimit_cover
    (fun e => h ((nat.testOn_apply _).trans e))
  exact natLimit_no_finite s he

theorem natType_no_selection (k : Nat) : ¬ SelectionBound k natType := by
  intro h
  obtain ⟨s, _, he⟩ := h.cover natType_isClosure _ _ natLimit_cover
  exact natLimit_no_finite s he

end Hstar.TypeConstruction
