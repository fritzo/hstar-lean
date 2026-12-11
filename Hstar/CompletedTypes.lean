module

public import Hstar.OracleTransfer
import Hstar.A.Leastness
public import Hstar.A.Applications

/-! # Closure and admissible-pair laws in the completed term model -/

@[expose] public noncomputable section

namespace Hstar.Observation.OTerm

open Behavior

variable {ι : Sort*} {X : ι → Behavior}

local notation "I" => (Algebra.denote Term.identity : Behavior)

theorem osem_eq_of_forall_interp {s t : OTerm} (h : ∀ o, interp o s = interp o t) :
    osem X s = osem X t :=
  (osem_le_of_forall_interp fun o => (h o).le).antisymm (osem_le_of_forall_interp fun o => (h o).ge)

theorem osem_eq_of_forall_app_eq [Nonempty ι] (hX : Directed (· ≤ ·) X) {s t : OTerm}
    (h : ∀ x : Code, osem X (.app s (.const (ofCode x))) = osem X (.app t (.const (ofCode x)))) :
    osem X s = osem X t :=
  ((osem_le_iff_app hX s t).mpr fun x => (h x).le).antisymm
    ((osem_le_iff_app hX t s).mpr fun x => (h x).ge)

theorem osem_app_of_embed [Nonempty ι] (hX : Directed (· ≤ ·) X) {f x : OTerm} {g y : Behavior}
    (hf : osem X f = Completion.embed g) (hx : osem X x = Completion.embed y) :
    osem X (.app f x) = Completion.embed (Behavior.app g y) :=
  (osem_app_congr hX (hf.trans (osem_const _).symm) (hx.trans (osem_const _).symm)).trans
    (osem_app_const_const g y)

/-- Composition of interpreted terms. -/
def compTerm (f g : OTerm) : OTerm := .app (.app (.const (Algebra.denote .b)) f) g

/-- Pairing of interpreted terms. -/
def pairTerm (r s : OTerm) : OTerm := .app (.app (.const (Algebra.denote .pair)) r) s

/-- Arrow formation on interpreted terms. -/
def arrowTerm (a b : OTerm) : OTerm := .app (.app (.const (Algebra.denote .typeArrow)) a) b

theorem osem_arrow_apply (a b f x : OTerm) :
    osem X (.app (.app (arrowTerm a b) f) x) = osem X (.app b (.app f (.app a x))) :=
  osem_eq_of_forall_interp fun o => TypeConstruction.arrow_apply
    (interp o a) (interp o b) (interp o f) (interp o x)

theorem osem_extensive_of_closure [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (ha : osem X (.app (.const V) a) = osem X a) (x : OTerm) : osem X x ≤ osem X (.app a x) :=
  (osem_le_of_forall_interp fun o => le_closure (interp o a) (interp o x)).trans
    (osem_app_le hX ha.le le_rfl)

theorem osem_idempotent_of_closure [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (ha : osem X (.app (.const V) a) = osem X a) (x : OTerm) :
    osem X (.app a (.app a x)) = osem X (.app a x) := by
  have hi := osem_eq_of_forall_interp (X := X) (s := .app (.app (.const V) a)
    (.app (.app (.const V) a) x)) (t := .app (.app (.const V) a) x)
    (fun o => closure_idempotent (interp o a) (interp o x))
  exact (osem_app_congr hX ha.symm (osem_app_congr hX ha.symm rfl)).trans
    (hi.trans (osem_app_congr hX ha rfl))

theorem osem_closure_of_extensive_idempotent [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (he : ∀ x, osem X x ≤ osem X (.app a x))
    (hi : ∀ x, osem X (.app a (.app a x)) = osem X (.app a x)) :
    osem X (.app (.const V) a) = osem X a := by
  apply osem_eq_of_forall_app_eq hX
  intro x
  exact ((osem_app_le hX le_rfl (he (.const (ofCode x)))).trans
    (osem_V_le hX (hi (.const (ofCode x))).le)).antisymm
    (osem_le_of_forall_interp fun o => (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _))

/-- The arrow cast is a closure when both domain and codomain are closures,
including when their meanings are supplied by completed terms. -/
theorem osem_arrow_closure [Nonempty ι] (hX : Directed (· ≤ ·) X) {a b : OTerm}
    (ha : osem X (.app (.const V) a) = osem X a)
    (hb : osem X (.app (.const V) b) = osem X b) :
    osem X (.app (.const V) (arrowTerm a b)) = osem X (arrowTerm a b) := by
  apply osem_closure_of_extensive_idempotent hX
  · intro f
    apply (osem_le_iff_app hX f (.app (arrowTerm a b) f)).mpr
    intro c
    rw [osem_arrow_apply]
    exact (osem_app_le hX le_rfl (osem_extensive_of_closure hX ha _)).trans
      (osem_extensive_of_closure hX hb _)
  · intro f
    apply osem_eq_of_forall_app_eq hX
    intro c
    rw [osem_arrow_apply, osem_arrow_apply]
    apply Eq.trans (osem_app_congr hX rfl (osem_arrow_apply _ _ _ _))
    exact (osem_idempotent_of_closure hX hb _).trans
      (osem_app_congr hX rfl (osem_app_congr hX rfl (osem_idempotent_of_closure hX ha _)))

/-- The least fixed point within the closures. -/
def muTerm (f : OTerm) : OTerm := .app (.const (Algebra.denote .closureFixedPoint)) f

theorem osem_mu_unfold (f : OTerm) :
    osem X (muTerm f) = osem X (.app (.const V) (.app f (muTerm f))) := by
  apply osem_eq_of_forall_interp
  intro o
  change Behavior.app (Algebra.denote .closureFixedPoint) (interp o f) =
    closure (Behavior.app (interp o f) (Behavior.app (Algebra.denote .closureFixedPoint) (interp o f)))
  simp only [TypeConstruction.closureFixedPoint_apply]
  exact TypeConstruction.closedFixedPoint_unfold _

theorem osem_mu_closure (f : OTerm) : osem X (.app (.const V) (muTerm f)) = osem X (muTerm f) := by
  apply osem_eq_of_forall_interp
  intro o
  change closure (Behavior.app (Algebra.denote .closureFixedPoint) (interp o f)) =
    Behavior.app (Algebra.denote .closureFixedPoint) (interp o f)
  rw [TypeConstruction.closureFixedPoint_apply]
  exact TypeConstruction.isClosure_closedFixedPoint _

theorem osem_mu_unfold_of_preserves (f : OTerm)
    (h : ∀ t, osem X (.app (.const V) t) = osem X t →
      osem X (.app (.const V) (.app f t)) = osem X (.app f t)) :
    osem X (muTerm f) = osem X (.app f (muTerm f)) :=
  (osem_mu_unfold f).trans (h (muTerm f) (osem_mu_closure f))

theorem osem_mu_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {f t : OTerm}
    (ht : osem X (.app (.const V) t) = osem X t) (hf : osem X (.app f t) ≤ osem X t) :
    osem X (muTerm f) ≤ osem X t := by
  have hm : osem X (muTerm f) = osem X (.app (.const Y) (compTerm (.const V) f)) :=
    osem_eq_of_forall_interp fun o => (TypeConstruction.closureFixedPoint_apply (interp o f)).trans
      (leastFixedPoint_apply _).symm
  rw [hm]
  apply osem_Y_le hX
  have hc : osem X (.app (compTerm (.const V) f) t) = osem X (.app (.const V) (.app f t)) :=
    osem_eq_of_forall_interp fun o => Observation.Behavior.comp_apply V (interp o f) (interp o t)
  exact hc.le.trans ((osem_app_le hX le_rfl hf).trans ht.le)

private theorem admissible_interp_of_osem [Nonempty ι] {r s : OTerm}
    (h : osem X (compTerm r s) ≤ osem X (.const I)) (i : ι) :
    Algebra.Admissible (interp (X i) r) (interp (X i) s) := by
  have hi := (embed_le_osem X (compTerm r s) i).trans h
  rw [osem_const, Completion.embed_le_iff] at hi
  exact hi

/-- A completed admissible pair is included in the concrete constructor. -/
theorem osem_pair_le_aConstructor [Nonempty ι] {r s : OTerm}
    (h : osem X (compTerm r s) ≤ osem X (.const I)) :
    osem X (pairTerm r s) ≤ osem X (.const aConstructor) := by
  rw [osem_const]
  refine iSup_le fun i => (Completion.embed_le_iff _ _).mpr ?_
  exact aSpec_aConstructor.2.2 _ _ (admissible_interp_of_osem h i)

theorem osem_admissible_strict [Nonempty ι] {r s : OTerm}
    (h : osem X (compTerm r s) ≤ osem X (.const I)) :
    osem X (.app r (.const ⊥)) = osem X (.const ⊥) := by
  rw [osem_const]
  apply le_antisymm
  · refine iSup_le fun i => (Completion.embed_le_iff _ _).mpr ?_
    exact (admissible_strict (admissible_interp_of_osem h i)).le
  · exact Completion.embed_bot_le _

theorem osem_aConstructor_bound (f : OTerm) :
    osem X (.app (.const aConstructor) f) ≤
      osem X (.app (.app f (.const div)) (.const (Top.top : Behavior))) :=
  osem_le_of_forall_interp fun o => aConstructor_callback_bound (interp o f)

/-- A closed representative satisfying the admissible-pair and
composition laws denotes the completed constructor supremum. -/
theorem osem_eq_A_of_closed_laws [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (hc : ∃ b, osem X a = Completion.embed b)
    (hb : osem X (.app a (.const (Algebra.denote .b))) ≤ osem X (.const I))
    (hnat : ∀ g f, osem X (.app a (compTerm (.app (.const (Algebra.denote .b)) g) f)) ≤
      osem X (.app g (.app a f)))
    (hpair : ∀ r s, osem X (compTerm r s) ≤ osem X (.const I) →
      osem X (pairTerm r s) ≤ osem X a) : osem X a = Completion.A := by
  obtain ⟨b, hc⟩ := hc
  have hb' : Behavior.app b (Algebra.denote .b) ≤ I := by
    rwa [osem_app_of_embed hX hc (osem_const _), osem_const, Completion.embed_le_iff] at hb
  have hn' (f g : Behavior) : Behavior.app b (Algebra.comp (Behavior.app (Algebra.denote .b) g) f) ≤
      Behavior.app g (Behavior.app b f) := by
    have h := hnat (.const g) (.const f)
    have hh : osem X (compTerm (.app (.const (Algebra.denote .b)) (.const g)) (.const f)) =
        Completion.embed (Algebra.comp (Behavior.app (Algebra.denote .b) g) f) := by
      simp only [compTerm, osem, interp, iSup_const]
      rfl
    rwa [osem_app_of_embed hX hc hh, osem_app_of_embed hX (osem_const _)
      (osem_app_of_embed hX hc (osem_const _)), Completion.embed_le_iff] at h
  have hp' (r s : Behavior) (h : Algebra.Admissible r s) : Algebra.pair r s ≤ b := by
    have hs : osem X (compTerm (.const r) (.const s)) ≤ osem X (.const I) := by
      simp only [compTerm, osem, interp, iSup_const, Completion.embed_le_iff]
      exact h
    have hp := hpair (.const r) (.const s) hs
    rw [hc] at hp
    simp only [pairTerm, osem, interp, iSup_const, Completion.embed_le_iff] at hp
    exact hp
  rw [hc, eq_aConstructor_of_aSpec ⟨hb', fun g f => hn' f g, hp'⟩]
  exact Completion.aConstructor_eq_A

end Hstar.Observation.OTerm
