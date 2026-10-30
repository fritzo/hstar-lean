module

public import Hstar.EtaProjections
public import Hstar.ExactArityClashes
public import Hstar.CallbackObservations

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

theorem EtaProjection_constantCore (p : EtaProjection) (hp : p.denote ≠ ⊥) :
    ∃ n, ConstantCore p.denote n := by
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
    change applyList (app (projectionArrow a.denote b.denote) ((app raise)^[n + 1] x))
      (List.replicate (n + 1) ⊤) = x
    rw [List.replicate_succ, applyList, projectionArrow_apply, Function.iterate_succ_apply']
    have hk : app (app raise ((app raise)^[n] x)) (app a.denote ⊤) = (app raise)^[n] x := k_apply _ _
    rw [hk]
    exact hn x

/-- A single finite generated conjugation, rather than only the aggregate,
repairs any nonzero map below identity exactly. -/
theorem constantCore_of_le_identity {f : Behavior} (hf : f ≤ Algebra.denote .identity) (hn : f ≠ ⊥) :
    ∃ n, ConstantCore f n := by
  obtain ⟨b, hb, hpos⟩ := Context.bohm_ne_bot .hole hn
  obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans hf)
  have hpn : p.denote ≠ ⊥ := by rwa [hp] at hpos
  obtain ⟨n, hc⟩ := EtaProjection_constantCore p hpn
  exact ⟨n, hc.mono (hp ▸ hb) hf⟩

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
