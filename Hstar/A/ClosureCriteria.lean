module

import Hstar.A.Reduction
import Hstar.CallbackObservations
import Hstar.ObservationContinuity
public import Hstar.TypeConstructionExamples
import Hstar.JoinContinuity

/-! Sufficient closure criteria at the level of admissible callback
instances. Mixed composites control the second application of A g. -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

/-- If each admissible instance preserves joins, so does the raw A cast. -/
theorem aBind_preservesJoin_of_instances (g : Behavior)
    (h : ∀ r s, Algebra.Admissible r s → PreservesJoin (app (app g r) s)) :
    PreservesJoin (app aConstructor g) := by
  intro x y
  apply le_antisymm
  · apply (aConstructor_head_le_iff g [x ⊔ y] _).mpr
    intro r s hp
    change app (app (app g r) s) (x ⊔ y) ≤ _
    rw [h r s hp]
    exact sup_le_sup (aBind_instance_le g [x] hp) (aBind_instance_le g [y] hp)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

/-- One extensive instance gives extensivity. For idempotence it suffices
to bound every mixed composite of admissible instances by the raw cast.
The instances may be nonextensive or nonidempotent individually. -/
theorem isClosure_aBind_of_mixed_absorption (g : Behavior)
    (he : ∃ r s, Algebra.Admissible r s ∧ Algebra.denote .identity ≤ app (app g r) s)
    (hj : ∀ r s, Algebra.Admissible r s → PreservesJoin (app (app g r) s))
    (hm : ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
      Algebra.comp (app (app g r) s) (app (app g t) u) ≤ app aConstructor g) :
    IsClosure (app aConstructor g) := by
  have hext (x : Behavior) : x ≤ app (app aConstructor g) x := by
    obtain ⟨r, s, hp, he⟩ := he
    have h := app_mono he (le_refl x)
    rw [Behavior.identity_apply] at h
    exact h.trans (aBind_instance_le g [x] hp)
  apply isClosure_of_extensive_idempotent hext
  intro x
  apply le_antisymm ?_ (hext _)
  apply (aConstructor_head_le_iff g [app (app aConstructor g) x] _).mpr
  intro r s hp
  change app (app (app g r) s) (app (app aConstructor g) x) ≤ app (app aConstructor g) x
  have hb (t u : Behavior) (hq : Algebra.Admissible t u) :
      app (app (app g r) s) (app (app (app g t) u) x) ≤ app (app aConstructor g) x := by
    have h := app_mono (hm r s t u hp hq) (le_refl x)
    rwa [Behavior.comp_apply] at h
  apply (hj r s hp).app_le_of_trace_cover
  · exact ⟨_, hb _ _ Algebra.admissible_identity⟩
  · intro args hargs
    obtain ⟨t, u, hq, ht⟩ := (aConstructor_head_trace_iff g [x] args).mp hargs
    exact ⟨_, ht, hb t u hq⟩

/-- A sufficient instance-level test: an admissible instance absorbs each
mixed composite, and some admissible instance bounds identity. -/
theorem isClosure_aBind_of_instance_absorption (g : Behavior)
    (he : ∃ r s, Algebra.Admissible r s ∧ Algebra.denote .identity ≤ app (app g r) s)
    (hj : ∀ r s, Algebra.Admissible r s → PreservesJoin (app (app g r) s))
    (hm : ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
      ∃ v w, Algebra.Admissible v w ∧
        Algebra.comp (app (app g r) s) (app (app g t) u) ≤ app (app g v) w) :
    IsClosure (app aConstructor g) := by
  apply isClosure_aBind_of_mixed_absorption g he hj
  intro r s t u hp hq
  obtain ⟨v, w, hvw, hb⟩ := hm r s t u hp hq
  exact hb.trans (aBind_instance_le g [] hvw)

/-- Directedness combines the demands of a context on several copies of
an inner cast. No preservation of binary joins is required of the
function applied to the cast. -/
private theorem app_le_of_directed_instances (g x f z : Behavior)
    (hdir : ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
      ∃ v w, Algebra.Admissible v w ∧ app (app g r) s ≤ app (app g v) w ∧
        app (app g t) u ≤ app (app g v) w)
    (hb : ∀ r s, Algebra.Admissible r s → app f (app (app (app g r) s) x) ≤ z) :
    app f (app (app aConstructor g) x) ≤ z := by
  let family : Set Observation.Code :=
    { c | ∃ r s, Algebra.Admissible r s ∧ ofCode c = app (app (app g r) s) x }
  have rep (v : Behavior) : ∃ c : Observation.Code, ofCode c = v :=
    Quotient.inductionOn v (fun c => ⟨c, rfl⟩)
  have hn : family.Nonempty := by
    obtain ⟨c, hc⟩ := rep (app (app (app g (Algebra.denote .identity)) (Algebra.denote .identity)) x)
    exact ⟨c, _, _, Algebra.admissible_identity, hc⟩
  have hd : ∀ b ∈ family, ∀ c ∈ family,
      ∃ d ∈ family, Observation.Less b d ∧ Observation.Less c d := by
    rintro b ⟨r, s, hp, he⟩ c ⟨t, u, hq, hf⟩
    obtain ⟨v, w, hr, hl, hh⟩ := hdir r s t u hp hq
    obtain ⟨d, hg⟩ := rep (app (app (app g v) w) x)
    refine ⟨d, ⟨v, w, hr, hg⟩, ?_, ?_⟩
    · change ofCode b ≤ ofCode d
      rw [he, hg]
      exact app_mono hl le_rfl
    · change ofCode c ≤ ofCode d
      rw [hf, hg]
      exact app_mono hh le_rfl
  obtain ⟨a, ha⟩ := rep (app (app aConstructor g) x)
  obtain ⟨c, hc⟩ := rep f
  rw [← ha, ← hc]
  have hcover : ∀ args, Observation.Probe a args → ∃ b ∈ family, Observation.Probe b args := by
    intro args h
    have hh : args ∈ (app (app aConstructor g) x).traces := by rw [← ha]; exact h
    obtain ⟨r, s, hp, hobs⟩ := (aConstructor_head_trace_iff g [x] args).mp hh
    obtain ⟨b, he⟩ := rep (app (app (app g r) s) x)
    exact ⟨b, ⟨r, s, hp, he⟩, by change args ∈ (ofCode b).traces; rw [he]; exact hobs⟩
  obtain ⟨b, he⟩ := rep z
  rw [← he]
  change Observation.Less (.app c a) b
  intro ctx h
  let outer := ctx.compose (.appRight c .hole)
  have hobs : Observation.Converges (outer.fill a) := by
    simpa only [outer, Observation.Context.fill_compose, Observation.Context.fill] using h
  obtain ⟨d, ⟨r, s, hp, hd'⟩, hrun⟩ := Observation.context_profile_cover hn hd hcover outer hobs
  have hm : Observation.Less (.app c d) b := by
    change app (ofCode c) (ofCode d) ≤ ofCode b
    rw [hc, hd', he]
    exact hb r s hp
  exact hm ctx (by simpa only [outer, Observation.Context.fill_compose, Observation.Context.fill] using hrun)

/-- A directed family of closure instances yields a raw closure, even
when its instances can inspect joins in their arguments. -/
theorem isClosure_aBind_of_directed_closures (g : Behavior)
    (hclosure : ∀ r s, Algebra.Admissible r s → IsClosure (app (app g r) s))
    (hdir : ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
      ∃ v w, Algebra.Admissible v w ∧ app (app g r) s ≤ app (app g v) w ∧
        app (app g t) u ≤ app (app g v) w) :
    IsClosure (app aConstructor g) := by
  have he (x : Behavior) : x ≤ app (app aConstructor g) x :=
    ((hclosure _ _ Algebra.admissible_identity).extensive x).trans
      (aBind_instance_le g [x] Algebra.admissible_identity)
  apply isClosure_of_extensive_idempotent he
  intro x
  apply le_antisymm ?_ (he _)
  apply (aConstructor_head_le_iff g [app (app aConstructor g) x] _).mpr
  intro r s hp
  change app (app (app g r) s) (app (app aConstructor g) x) ≤ _
  apply app_le_of_directed_instances g x _ _ hdir
  intro t u hq
  obtain ⟨v, w, hr, hrv, htv⟩ := hdir r s t u hp hq
  exact (app_mono hrv (app_mono htv le_rfl)).trans
    (((hclosure v w hr).idempotent x).le.trans (aBind_instance_le g [x] hr))

/-- Extensivity and idempotence on finite Böhm sources imply
closure in the concrete contextual order. -/
theorem isClosure_of_finite_idempotent (cast : Behavior)
    (he : ∀ x, x ≤ app cast x)
    (hf : ∀ b : Bohm 0, app cast (app cast (b.denote Fin.elim0)) ≤ app cast (b.denote Fin.elim0)) :
    IsClosure cast := by
  apply isClosure_of_extensive_idempotent he
  intro x
  apply le_antisymm ?_ (he _)
  apply le_of_context_ne_bot
  intro c h
  obtain ⟨g, hg⟩ := c.represent
  obtain ⟨t, ht⟩ := exists_term g
  obtain ⟨u, hu⟩ := exists_term cast
  let d : Observation.Context :=
    .appRight (.ofTerm t) (.appRight (.ofTerm u) (.appRight (.ofTerm u) .hole))
  have hd (y : Behavior) : d.act y = c.act (app cast (app cast y)) := by
    change app (ofCode (.ofTerm t)) (app (ofCode (.ofTerm u)) (app (ofCode (.ofTerm u)) y)) = _
    rw [← denote_eq, ← denote_eq, ht, hu, hg]
  obtain ⟨b, hb, hobs⟩ := d.bohm_ne_bot (show d.act x ≠ ⊥ by rwa [hd])
  rw [hd] at hobs
  intro hz
  have hle := c.act_mono ((hf b).trans (app_mono le_rfl hb))
  exact hobs ((hle.trans_eq hz).antisymm _root_.bot_le)

/-- If the cast is the pointwise supremum of its instances, a single
attaining instance on each finite source suffices for mixed absorption.
Instances may inspect joins in their arguments. -/
theorem isClosure_of_finite_attainment {ι : Type} (cast : Behavior) (instanceMap : ι → Behavior)
    (he : ∀ x, x ≤ app cast x)
    (hsup : ∀ x z, app cast x ≤ z ↔ ∀ i, app (instanceMap i) x ≤ z)
    (hattain : ∀ b : Bohm 0, ∃ i, app cast (b.denote Fin.elim0) =
      app (instanceMap i) (b.denote Fin.elim0))
    (hmix : ∀ i j, Algebra.comp (instanceMap i) (instanceMap j) ≤ cast) : IsClosure cast := by
  apply isClosure_of_finite_idempotent cast he
  intro b
  obtain ⟨j, hj⟩ := hattain b
  apply (hsup _ _).mpr
  intro i
  conv_lhs => rw [hj, ← Behavior.comp_apply]
  exact app_mono (hmix i j) le_rfl

/-- An A generator gives a closure when its admissible instances include
an extensive one, attain the cast on finite sources and absorb mixed
composites into the cast. -/
theorem isClosure_aBind_of_finite_attainment (g : Behavior)
    (he : ∃ r s, Algebra.Admissible r s ∧ Algebra.denote .identity ≤ app (app g r) s)
    (hattain : ∀ b : Bohm 0, ∃ r s, Algebra.Admissible r s ∧
      app (app aConstructor g) (b.denote Fin.elim0) = app (app (app g r) s) (b.denote Fin.elim0))
    (hmix : ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
      Algebra.comp (app (app g r) s) (app (app g t) u) ≤ app aConstructor g) :
    IsClosure (app aConstructor g) := by
  let P := {rs : Behavior × Behavior // Algebra.Admissible rs.1 rs.2}
  apply isClosure_of_finite_attainment _ (fun rs : P => app (app g rs.val.1) rs.val.2)
  · intro x
    obtain ⟨r, s, hrs, hi⟩ := he
    have h := app_mono hi (le_refl x)
    rw [Behavior.identity_apply] at h
    exact h.trans (aBind_instance_le g [x] hrs)
  · intro x z
    have h := aConstructor_head_le_iff g [x] z
    refine ⟨fun hl i => h.mp hl i.val.1 i.val.2 i.property, fun hi => h.mpr ?_⟩
    exact fun r s hrs => hi ⟨(r, s), hrs⟩
  · intro b
    obtain ⟨r, s, hrs, h⟩ := hattain b
    exact ⟨⟨(r, s), hrs⟩, h⟩
  · intro i j
    exact hmix _ _ _ _ i.property j.property

/-- The extensive-instance premise excludes the known nonclosure
generator, independently of the join and absorption premises. -/
theorem Examples.badGenerator_no_extensive_instance :
    ¬ ∃ r s, Algebra.Admissible r s ∧
      Algebra.denote .identity ≤ app (app (Algebra.denote badGenerator) r) s := by
  rintro ⟨r, s, hp, he⟩
  have h := he.trans (aBind_instance_le (Algebra.denote badGenerator) [] hp)
  change Algebra.denote .identity ≤ app aConstructor (Algebra.denote badGenerator) at h
  rw [a_badGenerator] at h
  have hb := app_mono (app_mono (app_mono h (le_refl (Algebra.denote .identity : Behavior)))
    (le_refl (⊤ : Behavior))) (le_refl (⊥ : Behavior))
  rw [Behavior.identity_apply, Behavior.identity_apply, top_apply, k_apply, Behavior.identity_apply] at hb
  exact not_le_of_gt bot_lt_top hb

end Hstar.TypeConstruction
