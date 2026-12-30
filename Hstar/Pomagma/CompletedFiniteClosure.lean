module

public import Hstar.A.CompletedPairs
public import Hstar.A.Eventual
public import Hstar.Pomagma.Completed
import Hstar.A.Join
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteRange
import Hstar.Pomagma.CompletedCast
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.CompletedTypes
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Pi

/-! # Finite-range closures and A-commutation on completed observations -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Filter
open Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "B" => embed (Algebra.denote Term.b)
local notation "K" => embed (Algebra.denote Term.k)
local notation "D" => embed Behavior.div
local notation "A" => embed Behavior.aConstructor
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "R" => embed (Algebra.denote Term.typeArrow)
local notation "T" => embed Behavior.rawSemi

theorem samplePair_eventually_comparison (f z : Completion) :
    ∀ᶠ b in atTop, app (embed (Behavior.samplePair b)) f ≤ z ↔ app A f ≤ z := by
  by_cases h : app A f ≤ z
  · exact Eventually.of_forall fun b =>
      ⟨fun _ => h, fun _ =>
        (app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b)) le_rfl).trans h⟩
  obtain ⟨args, ha, hz⟩ := Set.not_subset.mp h
  rw [app_right, Completion.mem_iSup] at ha
  obtain ⟨c, hc⟩ := ha
  exact (Behavior.samplePair_eventually_trace c.val args hc).mono fun b hb =>
    ⟨fun e => (hz (e (embed_app_le le_rfl c.property hb))).elim, fun e => (h e).elim⟩

theorem finiteClosure_eventually_sample {c : Completion} (hc : finiteClosure c) (f : Completion) :
    ∀ᶠ b in atTop, app c (app (embed (Behavior.samplePair b)) f) = app c (app A f) := by
  have he : ∀ᶠ b in atTop, ∀ z ∈ hc.2.toFinset,
      app (embed (Behavior.samplePair b)) f ≤ z ↔ app A f ≤ z :=
    (eventually_all_finset hc.2.toFinset).mpr fun z _ => samplePair_eventually_comparison f z
  refine he.mono fun b hb => le_antisymm
    (app_mono le_rfl (app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b)) le_rfl)) ?_
  set z := app c (app (embed (Behavior.samplePair b)) f)
  have hz : z ∈ hc.2.toFinset := hc.2.mem_toFinset.mpr ⟨_, rfl⟩
  have hle : app A f ≤ z := (hb z hz).mp (extensive hc.1 _)
  exact (app_mono le_rfl hle).trans_eq (idempotent hc.1 _)

private theorem embed_pair_apply (r s : Behavior) (f : Completion) :
    app (embed (Algebra.pair r s)) f = inst f (embed r) (embed s) := by
  unfold inst
  approximate_completion
  exact Behavior.pair_apply r s _

theorem aComm_of_additive {t : Completion} (ht : additive t) : aComm t :=
  additive_bind ht

theorem aComm_comp_of_attained (h : Completion) {c : Completion}
    (hit : ∀ f, ∃ b, app c (app (embed (Behavior.samplePair b)) f) = app c (app A f)) :
    aComm (comp h c) := by
  intro f
  change app (comp h c) (app A f) = app A (comp (app B (comp h c)) f)
  have he (r s : Completion) :
      inst (comp (app B (comp h c)) f) r s = app (comp h c) (inst f r s) := by
    rw [inst, Completion.comp_apply, b_eval, inst]
  apply le_antisymm
  · obtain ⟨b, hb⟩ := hit f
    rw [Completion.comp_apply, ← hb, ← Completion.comp_apply]
    rw [Behavior.samplePair, Behavior.widthPair, embed_pair_apply, ← he]
    exact instance_le _ (Behavior.widthPair_admissible _)
  · apply cast_le
    intro r s hrs _
    rw [he]
    exact app_mono le_rfl (instance_le f hrs)

theorem aComm_comp_finiteClosure (h : Completion) {c : Completion} (hc : finiteClosure c) :
    aComm (comp h c) :=
  aComm_comp_of_attained h fun f => (finiteClosure_eventually_sample hc f).exists

theorem aComm_of_finiteClosure {c : Completion} (hc : finiteClosure c) : aComm c := by
  have h := aComm_comp_finiteClosure I hc
  have hi : comp I c = c := by
    apply ext_app
    intro x
    rw [Completion.comp_apply, Completion.identity_apply]
  rwa [hi] at h

theorem aComm_comp {s t : Completion} (hs : aComm s) (ht : aComm t) : aComm (comp s t) := by
  intro f
  change app (comp s t) (app A f) = app A (comp (app B (comp s t)) f)
  have hcomp : comp (app B s) (comp (app B t) f) = comp (app B (comp s t)) f := by
    apply ext_app
    intro r
    apply ext_app
    intro u
    simp only [Completion.comp_apply, b_eval]
  rw [Completion.comp_apply]
  change app s (app t (app A f)) = _
  rw [ht f]
  change app s (app A (comp (app B t) f)) = _
  rw [hs (comp (app B t) f)]
  change app A (comp (app B s) (comp (app B t) f)) = _
  rw [hcomp]

theorem aComm_join {s t : Completion} (hs : aComm s) (ht : aComm t) : aComm (s ⊔ t) := by
  intro f
  change app (s ⊔ t) (app A f) = app A (comp (app B (s ⊔ t)) f)
  have hsup : comp (app B (s ⊔ t)) f = comp (app B s) f ⊔ comp (app B t) f := by
    apply ext_app
    intro r
    apply ext_app
    intro u
    simp only [Completion.comp_apply, b_eval, sup_app]
  have ha (x y : Completion) : app A (x ⊔ y) = app A x ⊔ app A y := by
    apply le_antisymm
    · apply cast_le
      intro r u hru _
      rw [inst, sup_app, sup_app]
      exact sup_le_sup (instance_le x hru) (instance_le y hru)
    · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)
  rw [sup_app, hs f, ht f]
  change app A (comp (app B s) f) ⊔ app A (comp (app B t) f) = _
  rw [hsup, ha]

theorem aComm_bind {t : Completion} (ht : aComm t) (f : Completion) :
    app t (app A f) = app A (comp (app B t) f) := ht f

theorem aComm_pair {t : Completion} (ht : aComm t)
    (hp : comp (app B t) (embed (Algebra.denote .pair)) = embed (Algebra.denote .pair)) :
    app t A = A := by
  have he : app A (embed (Algebra.denote .pair)) = A := by
    rw [app_embed, Behavior.aBind_pair]
  simpa only [hp, he] using aComm_bind ht (embed (Algebra.denote .pair))

theorem finiteClosure_isClosure {c : Completion} (hc : finiteClosure c) : app V c = c := hc.1

theorem finiteClosure_of_pure {c : Behavior} (hc : TypeConstruction.IsClosure c)
    (hf : (Set.range (Behavior.app c)).Finite) : finiteClosure (embed c) := by
  refine ⟨(app_embed _ _).trans (congrArg embed hc), (hf.image embed).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := app_of_finite_range c hf x
  exact ⟨Behavior.app c y.val, ⟨y.val, rfl⟩, hy.symm⟩

theorem finiteClosure_top : finiteClosure TOP := by
  refine ⟨(app_embed _ _).trans (congrArg embed Behavior.closure_top), ?_⟩
  refine (Set.finite_singleton TOP).subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mem_singleton_iff.mpr (top_apply x)

theorem finiteClosure_div : finiteClosure D := by
  refine ⟨(app_embed _ _).trans (congrArg embed Behavior.closure_div), ?_⟩
  refine (show ({BOT, TOP} : Set Completion).Finite by simp).subset ?_
  rintro _ ⟨x, rfl⟩
  rcases div_cases x with rfl | hx
  · exact Or.inl div_bot
  · exact Or.inr hx

theorem finiteClosure_semi : finiteClosure T := by
  refine ⟨semi_closed, ?_⟩
  refine (show ({I, TOP, BOT} : Set Completion).Finite by simp).subset ?_
  rintro _ ⟨x, rfl⟩
  exact semi_values x

private theorem closure_V (x : Completion) : app V (app V x) = app V x := by
  approximate_completion
  exact TypeConstruction.isClosure_closure _

private theorem intersection_isClosure (a x : Completion) :
    app V (app (app P a) x) = app (app P a) x := by
  rw [intersection_apply]
  exact closure_V (a ⊔ x)

theorem finiteClosure_semi_cb : finiteClosure (comp T CB) := by
  have hc : app V (comp T CB) = comp T CB := by
    have he : comp T CB = app (app P T) (app K I) := by
      rw [comp_embed, GenericTypes.comp_semi_cb_eq_unit, ← app_embed, ← app_embed, ← app_embed]
    rw [he]
    exact intersection_isClosure T (app K I)
  refine ⟨hc, ?_⟩
  refine (show ({I, TOP} : Set Completion).Finite by simp).subset ?_
  rintro _ ⟨x, rfl⟩
  exact semi_cb x

theorem finiteClosure_of_le {a b : Completion} (ha : finiteClosure a) (hb : app V b = b)
    (hle : a ≤ b) : finiteClosure b := by
  refine ⟨hb, ha.2.subset ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨app b x, ?_⟩
  rw [← Completion.comp_apply, absorb_right hb ha.1 hle]

theorem finiteClosure_intersection {a : Completion} (ha : finiteClosure a) (x : Completion) :
    finiteClosure (app (app P a) x) :=
  finiteClosure_of_le ha (intersection_isClosure a x)
    (by rw [intersection_apply]; exact le_sup_left.trans (below_V _))

-- These two specializations avoid lifting finite indices to a larger universe.
private theorem finiteMaps (α β : Type) [Finite α] [Finite β] : Finite (α → β) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨_⟩ := nonempty_fintype β
  exact Finite.of_fintype _

private theorem finiteImage {α β : Type} [Finite α] (f : α → β) : (Set.range f).Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_surjective (Set.rangeFactorization f)
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact ⟨x, rfl⟩

theorem finiteClosure_intersection_curried {c : Completion} (hc : finiteClosure c) :
    finiteClosure (app P c) := by
  have hcl : app V (app P c) = app P c := by
    apply closure_of_extensive
    · intro x
      rw [intersection_apply]
      exact le_sup_right.trans (below_V _)
    · intro x
      apply le_of_app_le
      intro z
      rw [intersection_apply, intersection_apply]
      apply closure_le (le_closure _ _)
      rw [sup_app]
      refine sup_le ((app_mono le_sup_left le_rfl).trans (map_closure_le _ _)) ?_
      exact (idempotent (closure_V _) z).le
  refine ⟨hcl, ?_⟩
  have : Finite (Set.range (app c)) := hc.2.to_subtype
  have := finiteMaps (Set.range (app c)) (Set.range (app c))
  let phi : Set.range (app (app P c)) → (Set.range (app c) → Set.range (app c)) :=
    fun b y =>
      ⟨app b.val y.val, app b.val y.val, by
        obtain ⟨x, hx⟩ := b.property
        rw [← hx, ← Completion.comp_apply,
          absorb_right (intersection_isClosure c x) hc.1
            (by rw [intersection_apply]; exact le_sup_left.trans (below_V _))]⟩
  have hinj : Function.Injective phi := by
    intro b1 b2 h
    obtain ⟨x1, hx1⟩ := b1.property
    obtain ⟨x2, hx2⟩ := b2.property
    apply Subtype.ext
    apply ext_app
    intro z
    have hle1 : c ≤ app (app P c) x1 := by
      rw [intersection_apply]; exact le_sup_left.trans (below_V _)
    have hle2 : c ≤ app (app P c) x2 := by
      rw [intersection_apply]; exact le_sup_left.trans (below_V _)
    have hz := congrArg (fun f => (f ⟨app c z, z, rfl⟩).val) h
    dsimp [phi] at hz
    rw [← hx1, ← hx2] at hz ⊢
    rw [← Completion.comp_apply, absorb_left (intersection_isClosure c x1) hc.1 hle1] at hz
    rw [← Completion.comp_apply, absorb_left (intersection_isClosure c x2) hc.1 hle2] at hz
    exact hz
  exact Set.finite_coe_iff.mp (Finite.of_injective phi hinj)

theorem finiteClosure_arrow {a b : Completion} (ha : finiteClosure a) (hb : finiteClosure b) :
    finiteClosure (app (app R a) b) := by
  refine ⟨arrow_closure ha.1 hb.1, ?_⟩
  have : Finite (Set.range (app a)) := ha.2.to_subtype
  have : Finite (Set.range (app b)) := hb.2.to_subtype
  have := finiteMaps (Set.range (app a)) (Set.range (app b))
  let phi : Set.range (app (app (app R a) b)) → (Set.range (app a) → Set.range (app b)) :=
    fun u y =>
      ⟨app u.val y.val, by
        obtain ⟨f, hf⟩ := u.property
        exact ⟨app f (app a y.val), by rw [← hf, arrow_apply]⟩⟩
  have hinj : Function.Injective phi := by
    intro u1 u2 h
    obtain ⟨f1, hf1⟩ := u1.property
    obtain ⟨f2, hf2⟩ := u2.property
    apply Subtype.ext
    apply ext_app
    intro x
    have hx := congrArg (fun g => (g ⟨app a x, x, rfl⟩).val) h
    dsimp [phi] at hx
    rw [← hf1, ← hf2] at hx ⊢
    simpa only [arrow_apply, idempotent ha.1] using hx
  exact Set.finite_coe_iff.mp (Finite.of_injective phi hinj)

theorem nullaryPolynomial_embed (x : Behavior) :
    isNullaryPolynomial (embed x) ↔ GenericTypes.IsNullaryPolyGen x := by
  simp [isNullaryPolynomial, ofPure, embed_eq]

theorem isNullaryPolynomial_zero : isNullaryPolynomial K :=
  (nullaryPolynomial_embed _).mpr GenericTypes.isNullaryPolyGen_zero

theorem isNullaryPolynomial_genStep0 {g : Completion} (hg : isNullaryPolynomial g) :
    isNullaryPolynomial (app (embed GenericTypes.genStep0) g) := by
  obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨_, GenericTypes.isNullaryPolyGen_genStep0 hb, (app_embed _ _).symm⟩

theorem isNullaryPolynomial_isPolynomial {g : Completion} (hg : isNullaryPolynomial g) :
    isPolynomial g := by
  obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨_, GenericTypes.isNullaryPolyGen_isPolyGen hb, rfl⟩

theorem isNullaryPolynomial_finiteClosure {g : Completion} (hg : isNullaryPolynomial g) :
    finiteClosure (app A g) := by
  classical
  obtain ⟨b, ⟨m, rfl⟩, rfl⟩ := hg
  rw [app_embed]
  change finiteClosure (embed (Hstar.Polynomial.raw (fun _ : Fin m => 0)))
  apply finiteClosure_of_pure (Hstar.Polynomial.raw_closure _)
  have hf : (insert (Top.top : Behavior)
      (Set.range (Hstar.Polynomial.nullaryJoin (m := m)))).Finite :=
    (finiteImage _).insert _
  refine hf.subset ?_
  rintro _ ⟨x, rfl⟩
  rcases (Hstar.Polynomial.raw_nullary_fixed_iff _).mp
      (Hstar.Polynomial.raw_idempotent (fun _ : Fin m => 0) x) with h | ⟨tags, h⟩
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨tags, h.symm⟩)

end Hstar.Pomagma.Completed
