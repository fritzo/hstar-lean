module

public import Hstar.Oracle.AuditLocal
import Hstar.KappaDomain.Basic
import Hstar.Oracle.AuditPrograms

/-! # Ground computation and absorption do not prove the seed conversion

We separate the ground congruence from the fresh calculus in a graph
model. A constant program stores outputs only at the empty support,
whereas composition stores them also at larger supports. This model
satisfies both absorption laws. No join equations are assumed.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k

/-- Equational reasoning on closed syntax with substitution, constants
and the two absorption laws. There is no probe rule. -/
inductive Ground : Term → Term → Prop where
  | refl (x) : Ground x x
  | symm {x y} : Ground x y → Ground y x
  | trans {x y z} : Ground x y → Ground y z → Ground x z
  | ap {f g x y} : Ground f g → Ground x y → Ground (f ▹ x) (g ▹ y)
  | step {x y} : Step x y → Ground x y
  | top (x) : Ground (Term.top ▹ x) .top
  | bottom (x) : Ground (Term.bottom ▹ x) .bottom

theorem Ground.of_reduces {x y} (h : Reduces x y) : Ground x y := by
  induction h with
  | refl => exact .refl _
  | tail _ d i => exact i.trans (.step d)

theorem Ground.sound {D : Type*} [CombinatoryAlgebra D]
    (bot : ∀ x : D, Algebra.denote .bottom ⬝ x = Algebra.denote .bottom)
    (top : ∀ x : D, Algebra.denote .top ⬝ x = Algebra.denote .top)
    {x y} (h : Ground x y) : (Algebra.denote x : D) = Algebra.denote y := by
  induction h with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j
  | step e => exact Algebra.step_sound e
  | top => exact top _
  | bottom => exact bot _

theorem Ground.closed {x y} (h : Ground x y) : Closed x y :=
  (closed_iff ..).mpr (h.sound open_base.bot open_top)

end Hstar.Observation.Completion.Reflection.Audit
end

namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k

section Graph
open KappaDomain
abbrev M : KappaCard.{0} := KappaCard.aleph0
abbrev D := M.Dom
local notation "v(" t ")" => (Algebra.denote t : D)

/-- A constant graph with only empty input supports. -/
noncomputable def sparse (x : D) : D := {g | (M.code.symm g).1 = M.emptySmall ∧
  (M.code.symm g).2 ∈ x}

theorem sparse_code (x : D) (e : M.Small) (b : M.Base) :
    M.code (e,b) ∈ sparse x ↔ e = M.emptySmall ∧ b ∈ x := by
  simp [sparse]

theorem continuous : M.IsKappaCont sparse := by
  intro x b
  change (_ ∧ (M.code.symm b).2 ∈ x) ↔ ∃ e : M.Small, e.1 ⊆ x ∧
    (_ ∧ (M.code.symm b).2 ∈ e.1)
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨e,he,hb⟩ := (M.isKappaCont_id x _).mp h
    exact ⟨e,he,a,hb⟩
  rintro ⟨e,he,a,hb⟩
  exact ⟨a,he hb⟩

theorem constant (x y : D) : M.app (sparse x) y = x := by
  ext b
  constructor
  · rintro ⟨e,_,h⟩
    exact ((sparse_code ..).mp h).2
  intro h
  exact ⟨M.emptySmall,Set.empty_subset _,(sparse_code ..).mpr ⟨rfl,h⟩⟩

/-- Interpreting the join symbol as the universal graph keeps the two
bounds distinct. Only absorption is required of them. -/
noncomputable local instance : CombinatoryAlgebra D where
  app := M.app
  s := M.combS
  k := M.lam sparse
  j := Set.univ
  app_s := M.app_combS
  app_k x y := by rw [M.app_lam continuous,constant]

theorem substitution (x y : D) :
    v(.s) ⬝ x ⬝ y = M.lam (fun z => M.app (M.app x z) (M.app y z)) := by
  have h : M.app M.combS x = M.lam (fun y => M.lam (fun z =>
      M.app (M.app x z) (M.app y z))) := by
    apply M.app_lam
    refine M.isKappaCont_lam (fun a => M.isKappaCont_lam (fun z => ?_))
    exact M.isKappaCont_app (M.isKappaCont_app_left z) (M.isKappaCont_const _)
  change M.app (M.app M.combS x) y = _
  rw [h]
  apply M.app_lam
  refine M.isKappaCont_lam (fun z => ?_)
  exact M.isKappaCont_app (M.isKappaCont_const _) (M.isKappaCont_app_left z)

theorem bot (x : D) : v(.bottom) ⬝ x = v(.bottom) := by
  have d : v(.diagonal) = M.lam (fun z => M.app z z) := by
    change v(.s) ⬝ v(.identity) ⬝ v(.identity) = _
    rw [substitution]
    congr 1
    funext z
    change M.app (v(.identity) ⬝ z) (v(.identity) ⬝ z) = _
    rw [Algebra.identity_apply]
  have b : v(.bottom) = ∅ := by
    change M.app v(.diagonal) v(.diagonal) = _
    rw [d]
    have p := M.app_combY_combI
    rw [M.app_combY_unfold] at p
    simpa only [M.app_combI] using p
  rw [b]
  exact M.app_bot_left _

theorem top (x : D) : v(.top) ⬝ x = v(.top) := by
  have h : v(.top) = Set.univ := (Algebra.fixedPoint_apply v(.j)).trans (M.app_top_left _)
  rw [h]
  exact M.app_top_left _

theorem composition (f g : Term) :
    v(f ◆ g) = M.lam (fun z => M.app v(f) (M.app v(g) z)) := by
  have e : ∃ u w : D, v(f ◆ g) = v(.s) ⬝ u ⬝ w := by
    change ∃ u w : D, v(.b) ⬝ v(f) ⬝ v(g) = v(.s) ⬝ u ⬝ w
    rw [Term.b,Algebra.denote_close,Algebra.abstract_apply,Algebra.abstract_apply]
    exact ⟨_,_,rfl⟩
  obtain ⟨u,w,h⟩ := e
  rw [h,substitution]
  congr 1
  funext z
  change u ⬝ z ⬝ (w ⬝ z) = _
  rw [← Algebra.s_apply,← h,compose]
  rfl

theorem not_constant (f g : Term) : v(f ◆ g) ≠ v(K ▹ K) := by
  obtain ⟨b,_⟩ := M.exists_strict_upper_bound M.emptySmall
  have k : v(K).Nonempty := by
    have q := Algebra.k_apply (D := D) {b} ∅
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at q
    change M.app (M.app ∅ {b}) ∅ = _ at q
    rw [M.app_bot_left,M.app_bot_left] at q
    exact Set.singleton_ne_empty _ q.symm
  obtain ⟨c,hc⟩ := k
  have p : v(K ▹ K) = sparse v(K) := M.app_lam continuous _
  intro eq
  have atBot : M.app v(f) (M.app v(g) ∅) = v(K) := by
    change v(f) ⬝ (v(g) ⬝ ∅) = _
    rw [← compose,eq,act,Algebra.k_apply]
  let e : M.Small := ⟨{b},M.small_singleton b⟩
  have z : M.code (e,c) ∈ v(f ◆ g) := by
    rw [composition,M.mem_lam_code]
    exact M.app_mono_right _ (M.app_mono_right _ (Set.empty_subset _)) (atBot.symm ▸ hc)
  rw [eq,p,sparse_code] at z
  exact Set.singleton_ne_empty b (congrArg Subtype.val z.1)

/-- No composition equals the indicated constant program in this
ground congruence, even when they agree on all arguments. -/
public theorem no_ground_composition (f g : Term) : ¬ Ground (f ◆ g) (K ▹ K) :=
  fun h => not_constant f g (h.sound bot top)

end Graph

/-- Once the decoder computes at the seed, the two constant functions
agree by ground computation on every closed argument. A fresh probe
proves the equation between functions. Ground computation with just
the two absorption laws cannot prove that equation. -/
public theorem seed_gap {dec z : Term} (h : Ground (dec ▹ z) K) :
    let f := dec ◆ (K ▹ z)
    let g := K ▹ K
    (∀ t, Ground (f ▹ t) (g ▹ t)) ∧ Closed f g ∧ ¬ Ground f g := by
  refine ⟨fun t => ?_,(closed_iff ..).mpr ?_,no_ground_composition _ _⟩
  · exact (Ground.of_reduces (Hstar.comp_apply dec (K ▹ z) t)).trans
      ((Ground.ap (.refl dec) (.step (.k z t))).trans (h.trans (.symm (.step (.k K t)))))
  apply open_base.ext
  intro t
  rw [compose,act,act,Algebra.k_apply,Algebra.k_apply]
  exact (closed_iff ..).mp h.closed

/-- An inherited instance of the right identity scheme also separates
ground reasoning from reasoning with fresh probes. -/
public theorem right_gap :
    let f := K ▹ K
    Closed (f ◆ Term.identity) f ∧ ¬ Ground (f ◆ Term.identity) f :=
  ⟨(closed_iff ..).mpr (base open_base (.right _)),no_ground_composition _ _⟩

end Hstar.Observation.Completion.Reflection.Audit
