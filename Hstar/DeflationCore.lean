module

public import Hstar.Eta.Projections
public import Hstar.ExactStrictness
import Hstar.CallbackObservations
import Hstar.ExactArityClashes

/-!
# One finite constant spine extracts identity from every nonzero deflation

For every definable e with BOT < e ≤ I, some lower/K power has L e K = I.
This strengthens the supremum repair theorem to one finite conjugation.
Applied to an admissible source pair it gives an exact source pair, without
claiming generation or preservation of the original pair's observations.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def ConstantCore (f : Behavior) (n : Nat) : Prop :=
  ∀ x : Behavior, applyList (app f ((app raise)^[n] x)) (List.replicate n ⊤) = x

theorem ConstantCore.mono {f g : Behavior} {n : Nat}
    (hf : ConstantCore f n) (hfg : f ≤ g) (hg : g ≤ Algebra.denote .identity) : ConstantCore g n := by
  intro x
  apply le_antisymm
  · have hh := applyList_mono (app_mono hg (le_rfl : (app raise)^[n] x ≤ _)) (List.replicate n ⊤)
    rw [identity_apply, raise_iterate_applyList n x _ (List.length_replicate)] at hh
    exact hh
  · exact (hf x).symm.le.trans (applyList_mono (app_mono hfg le_rfl) _)

def ConstantFix (f : Behavior) (n : Nat) : Prop :=
  ∀ x : Behavior, app f ((app raise)^[n] x) = (app raise)^[n] x

theorem ConstantFix.mono {f g : Behavior} {n : Nat}
    (hf : ConstantFix f n) (hfg : f ≤ g) (hg : g ≤ Algebra.denote .identity) : ConstantFix g n := by
  intro x
  apply le_antisymm
  · simpa only [identity_apply] using app_mono hg (le_rfl : (app raise)^[n] x ≤ _)
  · exact (hf x).symm.le.trans (app_mono hfg le_rfl)

theorem ConstantFix.at_larger {f : Behavior} {n : Nat} (h : ConstantFix f n)
    (m : Nat) (hnm : n ≤ m) : ConstantFix f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  intro x
  rw [Function.iterate_add_apply]
  exact h ((app raise)^[k] x)

theorem ConstantFix.core {f : Behavior} {n : Nat} (h : ConstantFix f n) : ConstantCore f n := by
  intro x
  rw [h x]
  exact raise_iterate_applyList n x _ (List.length_replicate)

theorem EtaProjection_constantFix (p : EtaProjection) (hp : p.denote ≠ ⊥) :
    ∃ n, ConstantFix p.denote n := by
  induction p with
  | bot => exact False.elim (hp rfl)
  | identity => exact ⟨0, fun x => identity_apply x⟩
  | join a b ha hb =>
    by_cases haz : a.denote = ⊥
    · have hbz : b.denote ≠ ⊥ := by simpa only [EtaProjection.denote, haz, bot_sup_eq] using hp
      obtain ⟨n, hn⟩ := hb hbz
      exact ⟨n, hn.mono le_sup_right (EtaProjection_le_identity (.join a b))⟩
    · obtain ⟨n, hn⟩ := ha haz
      exact ⟨n, hn.mono le_sup_left (EtaProjection_le_identity (.join a b))⟩
  | arrow a b _ hb =>
    have hbz : b.denote ≠ ⊥ := by
      intro hzero
      apply hp
      apply ext
      intro f
      apply ext
      intro x
      change app (app (projectionArrow a.denote b.denote) f) x = app (app (⊥ : Behavior) f) x
      rw [projectionArrow_apply, hzero, bot_apply, bot_apply, bot_apply]
    obtain ⟨n, hn⟩ := hb hbz
    refine ⟨n + 1, ?_⟩
    intro x
    apply ext
    intro y
    change app (app (projectionArrow a.denote b.denote) ((app raise)^[n + 1] x)) y =
      app ((app raise)^[n + 1] x) y
    rw [projectionArrow_apply, Function.iterate_succ_apply']
    have hk (z : Behavior) : app (app raise ((app raise)^[n] x)) z = (app raise)^[n] x := k_apply _ _
    rw [hk, hk]
    exact hn x

theorem EtaProjection_constantCore (p : EtaProjection) (hp : p.denote ≠ ⊥) :
    ∃ n, ConstantCore p.denote n := by
  obtain ⟨n, hn⟩ := EtaProjection_constantFix p hp
  exact ⟨n, hn.core⟩

theorem constantFix_of_le_identity {f : Behavior} (hf : f ≤ Algebra.denote .identity) (hn : f ≠ ⊥) :
    ∃ n, ConstantFix f n := by
  obtain ⟨b, hb, hpos⟩ := Context.bohm_ne_bot .hole hn
  obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans hf)
  have hpn : p.denote ≠ ⊥ := by rwa [hp] at hpos
  obtain ⟨n, hc⟩ := EtaProjection_constantFix p hpn
  exact ⟨n, hc.mono (hp ▸ hb) hf⟩

/-- A single finite generated conjugation, rather than only the aggregate,
repairs any nonzero map below identity exactly. -/
theorem constantCore_of_le_identity {f : Behavior} (hf : f ≤ Algebra.denote .identity) (hn : f ≠ ⊥) :
    ∃ n, ConstantCore f n := by
  obtain ⟨n, hc⟩ := constantFix_of_le_identity hf hn
  exact ⟨n, hc.core⟩

theorem constantCore_conjugate {f : Behavior} {n : Nat} (h : ConstantCore f n) :
    pairConjugate (lowerRaiseIter n) f = Algebra.denote .identity := by
  apply ext
  intro x
  rw [pairConjugate, comp_apply, comp_apply, lowerRaiseIter_apply, lowerRaiseIter_section, identity_apply]
  exact h x

/-- Every nonzero admissible composite has a finite exact source core.
No claim that this new pair covers the old pair is made. -/
theorem admissible_exact_source_core {r sec : Behavior} (hadm : Algebra.Admissible r sec)
    (hn : Algebra.comp r sec ≠ ⊥) :
    ∃ n, Algebra.comp (Algebra.comp (lowerRaiseIter n).1 r)
      (Algebra.comp sec (lowerRaiseIter n).2) = Algebra.denote .identity := by
  obtain ⟨n, hc⟩ := constantCore_of_le_identity hadm hn
  refine ⟨n, ?_⟩
  have hh := constantCore_conjugate hc
  apply ext
  intro x
  have he := congrArg (fun f : Behavior => app f x) hh
  simpa only [pairConjugate, comp_apply] using he

end Hstar.Observation.Behavior
