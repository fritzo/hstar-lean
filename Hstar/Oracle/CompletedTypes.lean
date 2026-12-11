module

public import Hstar.Oracle.Transfer
import Hstar.A.Leastness
public import Hstar.A.Applications
import Hstar.AlgebraicTypes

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

theorem osem_comp_apply (f g x : OTerm) :
    osem X (.app (compTerm f g) x) = osem X (.app f (.app g x)) :=
  osem_eq_of_forall_interp fun o => Behavior.comp_apply (interp o f) (interp o g) (interp o x)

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

/-- The least closure above the two supplied behaviors. -/
def intersectionTerm (a b : OTerm) : OTerm :=
  .app (.app (.const (Algebra.denote .intersection)) a) b

theorem osem_intersection_closure (a b : OTerm) :
    osem X (.app (.const V) (intersectionTerm a b)) = osem X (intersectionTerm a b) := by
  apply osem_eq_of_forall_interp
  intro o
  simp only [intersectionTerm, interp, intersection_apply]
  exact closure_intersection _ _

/-- The common closure is bounded by any common postfixed point above the input. -/
theorem osem_intersection_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {a b x y : OTerm}
    (hxy : osem X x ≤ osem X y) (ha : osem X (.app a y) ≤ osem X y)
    (hb : osem X (.app b y) ≤ osem X y) : osem X (.app (intersectionTerm a b) x) ≤ osem X y := by
  let j : OTerm := .app (.app (.const (Algebra.denote .j)) a) b
  have hj : osem X (.app j y) ≤ osem X y := by
    refine iSup_le fun i => ?_
    change Completion.embed (Behavior.app (Behavior.app (Behavior.app (Algebra.denote .j)
      (interp (X i) a)) (interp (X i) b)) (interp (X i) y)) ≤ _
    rw [j_apply, sup_app, Completion.embed_sup_le_iff]
    exact ⟨(embed_le_osem X (.app a y) i).trans ha, (embed_le_osem X (.app b y) i).trans hb⟩
  have hp : osem X (intersectionTerm a b) = osem X (.app (.const V) j) := by
    apply osem_eq_of_forall_interp
    intro o
    simp only [intersectionTerm, j, interp, intersection_apply, intersection, j_apply]
    rfl
  exact (osem_app_le hX hp.le hxy).trans (osem_V_le hX hj)

/-- One-sided commutation identifies the intersection of two completed
closures with their composition. -/
theorem osem_intersection_eq_comp [Nonempty ι] (hX : Directed (· ≤ ·) X) {a b : OTerm}
    (ha : osem X (.app (.const V) a) = osem X a)
    (hb : osem X (.app (.const V) b) = osem X b)
    (hba : osem X (compTerm b a) ≤ osem X (compTerm a b)) :
    osem X (intersectionTerm a b) = osem X (compTerm a b) := by
  apply osem_eq_of_forall_app_eq hX
  intro c
  let x : OTerm := .const (ofCode c)
  change osem X (.app (intersectionTerm a b) x) = osem X (.app (compTerm a b) x)
  rw [osem_comp_apply]
  let y := OTerm.app b x
  let z := OTerm.app a y
  let p := OTerm.app (intersectionTerm a b) x
  change osem X p = osem X z
  have hxy : osem X x ≤ osem X y := osem_extensive_of_closure hX hb x
  have hxz := hxy.trans (osem_extensive_of_closure hX ha y)
  have haz : osem X (.app a z) ≤ osem X z := (osem_idempotent_of_closure hX ha y).le
  have hbz : osem X (.app b z) ≤ osem X z := by
    have h := osem_app_le hX hba (le_refl (osem X y))
    rw [osem_comp_apply, osem_comp_apply] at h
    exact h.trans (osem_app_le hX le_rfl (osem_idempotent_of_closure hX hb x).le)
  apply le_antisymm (osem_intersection_le hX hxz haz hbz)
  have hxp : osem X x ≤ osem X p := osem_le_of_forall_interp fun o => by
    simp only [p, intersectionTerm, interp, intersection_apply]
    exact intersection_extensive _ _ _
  have hap : osem X (.app a p) ≤ osem X p := osem_le_of_forall_interp fun o => by
    simp only [p, intersectionTerm, interp, intersection_apply]
    exact intersection_left _ _ _
  have hbp : osem X (.app b p) ≤ osem X p := osem_le_of_forall_interp fun o => by
    simp only [p, intersectionTerm, interp, intersection_apply]
    exact intersection_right _ _ _
  exact (osem_app_le hX le_rfl ((osem_app_le hX le_rfl hxp).trans hbp)).trans hap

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

theorem osem_mu_prefixed (f : OTerm) : osem X (.app f (muTerm f)) ≤ osem X (muTerm f) :=
  osem_le_of_forall_interp fun o => by
    change Behavior.app (interp o f) (Behavior.app (Algebra.denote .closureFixedPoint) (interp o f)) ≤
      Behavior.app (Algebra.denote .closureFixedPoint) (interp o f)
    rw [TypeConstruction.closureFixedPoint_apply]
    exact TypeConstruction.closedFixedPoint_prefixed _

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

theorem osem_aConstructor_comp_test :
    osem X (.app (.const aConstructor) (.const (Algebra.denote .b))) ≤ osem X (.const I) :=
  osem_le_of_forall_interp fun _ => aSpec_aConstructor.1

theorem osem_aConstructor_natural (g f : OTerm) :
    osem X (.app (.const aConstructor) (compTerm (.app (.const (Algebra.denote .b)) g) f)) ≤
      osem X (.app g (.app (.const aConstructor) f)) :=
  osem_le_of_forall_interp fun o => aSpec_aConstructor.2.1 (interp o g) (interp o f)

theorem osem_aConstructor_sup (f g : OTerm) :
    osem X (.app (.const aConstructor) (.app (.app (.const (Algebra.denote .j)) f) g)) =
      osem X (.app (.app (.const (Algebra.denote .j)) (.app (.const aConstructor) f))
        (.app (.const aConstructor) g)) := by
  apply osem_eq_of_forall_interp
  intro o
  simp only [interp, j_apply, aConstructor_app_sup]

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

private theorem embed_rawProod_interp_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (hnat : ∀ g f, osem X (.app a (compTerm (.app (.const (Algebra.denote .b)) g) f)) ≤
      osem X (.app g (.app a f)))
    (i : ι) : Completion.embed (Behavior.app rawProod (interp (X i) a)) ≤ osem X a := by
  intro args ha
  rw [Completion.mem_embed] at ha
  obtain ⟨r, s, hadm, hh⟩ := (aConstructor_head_trace_iff (Algebra.denote .proodTransport)
    [interp (X i) a] args).mp ha
  have hcast : Completion.embed (Behavior.app (proodTransport r s) (interp (X i) a)) ≤
      osem X a := by
    apply (embed_le_osem_iff hX _ _).mpr
    intro c
    rw [proodTransport_apply]
    let f : OTerm := .const (ofCode c)
    have h := embed_le_osem X (.app (.const r)
      (.app a (compTerm (.app (.const (Algebra.denote .b)) (.const s)) f))) i
    refine h.trans ((osem_app_le hX le_rfl (hnat (.const s) f)).trans ?_)
    rw [← osem_comp_apply (.const r) (.const s)]
    apply osem_le_of_forall_interp
    intro o
    change Behavior.app (Algebra.comp r s) (Behavior.app (interp o a) (ofCode c)) ≤
      Behavior.app (interp o a) (ofCode c)
    rw [Behavior.comp_apply]
    exact (Algebra.admissible_iff r s).mp hadm _
  exact hcast ((Completion.mem_embed _ _).mpr hh)

/-- The three admissible-pair specification laws characterize the
completed constructor supremum, even for candidates that call the oracle. -/
theorem osem_eq_A_of_laws [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (hb : osem X (.app a (.const (Algebra.denote .b))) ≤ osem X (.const I))
    (hnat : ∀ g f, osem X (.app a (compTerm (.app (.const (Algebra.denote .b)) g) f)) ≤
      osem X (.app g (.app a f)))
    (hpair : ∀ r s, osem X (compTerm r s) ≤ osem X (.const I) →
      osem X (pairTerm r s) ≤ osem X a) : osem X a = Completion.A := by
  apply le_antisymm
  · rw [← Completion.aConstructor_eq_A]
    refine iSup_le fun i => (Completion.embed_le_iff _ _).mpr ?_
    let f := interp (X i) a
    have hc : osem X (.const (Behavior.app rawProod f)) ≤ osem X a := by
      rw [osem_const]
      exact embed_rawProod_interp_le hX hnat i
    have hcomp := (osem_app_le hX hc (le_refl (osem X (.const (Algebra.denote .b))))).trans hb
    rw [osem_app_const_const, osem_const, Completion.embed_le_iff] at hcomp
    have henv : f ≤ proodEnvelope := by
      by_contra h
      rw [rawProod_raise_of_not_le_envelope h, top_apply] at hcomp
      have hbot := app_mono hcomp (le_refl (⊥ : Behavior))
      rw [top_apply, Behavior.identity_apply] at hbot
      exact (not_le_of_gt bot_lt_top) hbot
    exact (rawProod_extensive f).trans (le_aConstructor_of_comp_natural hcomp (rawProod_natural henv))
  · apply sSup_le
    rintro _ ⟨r, s, hrs, rfl⟩
    have hs : osem X (compTerm (.const r) (.const s)) ≤ osem X (.const I) := by
      simp only [compTerm, osem, interp, iSup_const, Completion.embed_le_iff]
      exact hrs
    have hp := hpair (.const r) (.const s) hs
    simp only [pairTerm, osem, interp, iSup_const] at hp
    exact hp

/-- The specialization of the constructor specification to closed
representatives. -/
theorem osem_eq_A_of_closed_laws [Nonempty ι] (hX : Directed (· ≤ ·) X) {a : OTerm}
    (_hc : ∃ b, osem X a = Completion.embed b)
    (hb : osem X (.app a (.const (Algebra.denote .b))) ≤ osem X (.const I))
    (hnat : ∀ g f, osem X (.app a (compTerm (.app (.const (Algebra.denote .b)) g) f)) ≤
      osem X (.app g (.app a f)))
    (hpair : ∀ r s, osem X (compTerm r s) ≤ osem X (.const I) →
      osem X (pairTerm r s) ≤ osem X a) : osem X a = Completion.A :=
  osem_eq_A_of_laws hX hb hnat hpair

end Hstar.Observation.OTerm
