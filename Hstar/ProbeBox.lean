module

public import Hstar.ProbeAlgebra
public import Hstar.ProbeGap
import Hstar.Oracle.FixedPointTest
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.CombinatorEquations
public import Hstar.Oracle.Bind
import Hstar.Oracle.Callback

/-! # Internal representation of families by boxed enumerations -/

@[expose] public noncomputable section

namespace Hstar.Observation.Positive

open Completion

local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "BOT" => embed (⊥ : Behavior)

/-- Feed the consumer a whole member before taking the supremum. -/
def boxed (W : Set Behavior) : Completion := enumeration (fun x => x ∈ W)

theorem boxed_probe (W : Set Behavior) (p : Term) :
    app (boxed W) (embed (Algebra.denote p)) ≠ BOT ↔ p ∈ table W := by
  rw [boxed, enumeration_apply]
  constructor
  · intro h
    by_contra hn
    apply h
    refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_) (embed_bot_le _)
    rw [embed_le_iff]
    exact le_of_eq (by_contra fun ha => hn ⟨x, hx, ha⟩)
  · rintro ⟨x, hx, ha⟩ he
    have h : embed (Behavior.app (Algebra.denote p) x) ≤ BOT :=
      he ▸ le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    exact ha (le_bot_iff.mp ((embed_le_iff _ _).mp h))

/-- Arbitrary families are compared exactly by their positive prediction tables. -/
theorem boxed_le_iff (U V : Set Behavior) :
    boxed U ≤ boxed V ↔ table U ⊆ table V := by
  constructor
  · intro h p hp
    rw [← boxed_probe] at hp ⊢
    intro he
    exact hp (le_antisymm ((app_mono h le_rfl).trans_eq he) (embed_bot_le _))
  · intro h
    refine enumeration_le.mpr fun x hx args ha => ?_
    obtain ⟨p, hp⟩ := Behavior.exists_term (Algebra.comp
      (Behavior.stackMap (args.map Behavior.ofCode)) (Algebra.denote .box))
    have ht (z : Behavior) : Behavior.lhsAccepts p z ↔ args ∈ (Behavior.box z).traces := by
      rw [Behavior.lhsAccepts, hp, Behavior.comp_apply, Behavior.stackMap_apply,
        Behavior.trace_iff_applyList_ne_bot]
      rfl
    obtain ⟨y, hy, hb⟩ := h ⟨x, hx, (ht x).mpr ha⟩
    exact (enumeration_le.mp (le_refl (boxed V)) y hy) ((ht y).mp hb)

theorem boxed_closure (W : Set Behavior) : boxed (closure W) = boxed W := by
  refine le_antisymm ((boxed_le_iff _ _).mpr ?_) ((boxed_le_iff _ _).mpr ?_)
  · rintro p ⟨x, hx, hp⟩
    obtain ⟨y, hy, hw⟩ := (mem_closure_iff.mp hx) _ (isOpen_success p) hp
    exact ⟨y, hw, hy⟩
  · rintro p ⟨x, hx, hp⟩
    exact ⟨x, subset_closure hx, hp⟩

def Point.encoding : Point ↪o Completion :=
  OrderEmbedding.ofMapLEIff (fun X : Point => boxed X.val) (by
    intro U V
    rw [boxed_le_iff]
    constructor
    · intro h x hx
      rw [← witnesses_table V.property.1 V.property.2]
      exact fun p hp => h ⟨x, hx, hp⟩
    · rintro h p ⟨x, hx, hp⟩
      exact ⟨x, h hx, hp⟩)

/-- The continuation expression for independent application, using composition twice. -/
def run (u v : Completion) : Completion := comp u (comp (app B v) B)

theorem run_apply (u v k : Completion) :
    app (run u v) k = app u (comp v (app B k)) := by
  rw [run, Completion.comp_apply, Completion.comp_apply]
  rfl

theorem boxed_ap (X Y : Point) :
    boxed (Point.ap X Y).val = run (boxed X.val) (boxed Y.val) := by
  rw [Point.ap_val, boxed_closure]
  apply ext_app
  intro k
  rw [run_apply]
  simp only [boxed, enumeration_callback, Completion.comp_apply]
  have h (x : Behavior) : app (app B k) (embed x) = comp k (embed x) := rfl
  simp only [h, Completion.comp_apply, app_embed]
  apply le_antisymm
  · refine iSup_le fun z => iSup_le ?_
    rintro ⟨x, hx, y, hy, rfl⟩
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  · exact iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      le_iSup_of_le _ (le_iSup_of_le ⟨x, hx, y, hy, rfl⟩ le_rfl)

/-- Supply identity to forget correlations. -/
def forget (W : Set Behavior) : Completion := app (boxed W) I

theorem forget_eq (W : Set Behavior) : forget W = ⨆ x ∈ W, embed x := by
  simp only [forget, boxed, enumeration_callback, Completion.identity_apply]

theorem boxed_le_rebox (W : Set Behavior) : boxed W ≤ app BOX (forget W) := by
  rw [forget_eq]
  refine enumeration_le.mpr fun x hx => ?_
  exact embed_app_le le_rfl (le_iSup_of_le x (le_iSup_of_le hx le_rfl))

theorem Point.rebox_iff (X : Point) :
    boxed X.val = app BOX (forget X.val) ↔ DirectedOn (· ≤ ·) X.val := by
  constructor
  · intro h
    apply (realizable_table_iff X.property.1 X.property.2).mp
    refine ⟨forget X.val, Set.ext fun p => ?_⟩
    rw [mem_answers, ← boxed_probe, h, box_eval]
  · intro hd
    refine le_antisymm (boxed_le_rebox _) ?_
    have : Nonempty X.val := X.property.1.1.to_subtype
    have he : forget X.val = ⨆ x : X.val, embed x.val := by
      rw [forget_eq, iSup_subtype]
    rw [he, app_right]
    refine iSup_le fun b => (embed_app_le_iSup (X := fun x : X.val => x.val)
      ?_ _ b.property).trans ?_
    · intro x y
      obtain ⟨z, hz, hx, hy⟩ := hd _ x.property _ y.property
      exact ⟨⟨z, hz⟩, hx, hy⟩
    · exact iSup_le fun x => enumeration_le.mp (le_refl (boxed X.val)) _ x.property

local notation "C" => embed (Algebra.denote Term.c)

/-- λx. B (B x) d, using composition B and exchange C. -/
def stepTerm (d : Term) : Term :=
  .app (.app .b (.app (.app .c .b) d)) .b

private theorem step_apply (d : Term) (x : Completion) :
    app (embed (Algebra.denote (stepTerm d))) x =
      comp (app B x) (embed (Algebra.denote d)) := by
  change app (embed (Behavior.app (Behavior.app (Algebra.denote .b)
    (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .b))
      (Algebra.denote d))) (Algebra.denote .b))) x = _
  simp only [← app_embed]
  change app (comp (app (app C B) (embed (Algebra.denote d))) B) x = _
  rw [Completion.comp_apply, Completion.tran_apply]
  rfl

/-- A finite implementation of independent application on encodings. -/
def runTerm : Term := stepTerm (stepTerm .b)

theorem runTerm_apply (u v : Completion) :
    app (app (embed (Algebra.denote runTerm)) u) v = run u v := by
  rw [runTerm, step_apply, Completion.comp_apply, step_apply]
  rfl

theorem Point.rebox_iff_subs (X : Point) :
    boxed X.val = app BOX (forget X.val) ↔
      ∀ F G, Point.ap (Point.ap (Point.ap (Point.unit (Algebra.denote .s)) F) G) X =
        Point.ap (Point.ap F X) (Point.ap G X) := by
  rw [X.rebox_iff, ← X.realizable_iff_subs, realizable_table_iff X.property.1 X.property.2]

/-- The actual supremum of admissible pairs is recovered at identity. -/
theorem forget_pairs : forget (pack '' Set.univ) = A := by
  rw [forget_eq]
  refine le_antisymm (iSup_le fun x => iSup_le ?_) ?_
  · rintro ⟨z, _, rfl⟩
    exact embed_pair_le_A z.pair.property
  · intro args ha
    obtain ⟨r, s, h, hs⟩ := (mem_A args).mp ha
    let z : Behavior.ObservedPair := ⟨⟨(r, s), h⟩⟩
    exact (mem_iSup _ _).mpr ⟨pack z, (mem_iSup _ _).mpr
      ⟨⟨z, Set.mem_univ _, rfl⟩, hs⟩⟩

theorem boxed_pairs_strict : boxed (pack '' Set.univ) < app BOX A := by
  refine lt_of_le_of_ne (forget_pairs ▸ boxed_le_rebox (pack '' Set.univ)) ?_
  intro he
  apply explained_not_realizable.2
  refine ⟨A, Set.ext fun p => ?_⟩
  rw [mem_answers, ← boxed_probe, he, box_eval]

/-- A (λr s. box (pair r s)). -/
def boxedPairsTerm : Term :=
  .app .aConstructor (.app (.app .b (.app .b .box)) .pair)

theorem boxedPairsTerm_eq :
    embed (Algebra.denote boxedPairsTerm) = boxed (pack '' Set.univ) := by
  let g : Behavior := Algebra.comp (Behavior.app (Algebra.denote .b)
    (Algebra.denote .box)) (Algebra.denote .pair)
  change embed (Behavior.app (Algebra.denote .aConstructor) g) = _
  rw [← app_embed, aConstructor_eq_A, ← forget_pairs, forget_eq]
  simp only [iSup_app_left, app_embed]
  have he (a : Behavior.ObservedPair) :
      Behavior.app (pack a) g = Behavior.box (pack a) := by
    unfold pack g
    rw [Behavior.pair_apply, Behavior.comp_apply, Behavior.b_eval]
    rfl
  unfold boxed enumeration
  apply le_antisymm
  · refine iSup_le fun x => iSup_le ?_
    rintro ⟨a, ha, rfl⟩
    rw [he]
    exact le_iSup_of_le _ (le_iSup_of_le ⟨a, ha, rfl⟩ le_rfl)
  · refine iSup_le fun x => iSup_le ?_
    rintro ⟨a, ha, rfl⟩
    exact le_iSup_of_le (pack a) (le_iSup_of_le ⟨a, ha, rfl⟩ (congrArg embed (he a)).ge)

/-- The point generated by the admissible Church pairs. -/
def pairs : Point := Point.ofSet (pack '' Set.univ)
  (Behavior.ObservedPair.irreducible.image pack continuous_pack.continuousOn)

theorem pairs_subs_strict :
    Point.ap (Point.ap (Point.ap (Point.unit (Algebra.denote .s))
      (Point.unit (Algebra.denote .j))) (Point.unit (Algebra.denote .identity))) pairs <
    Point.ap (Point.ap (Point.unit (Algebra.denote .j)) pairs)
      (Point.ap (Point.unit (Algebra.denote .identity)) pairs) := by
  refine lt_of_le_of_ne (Point.subs_le _ _ _) fun h => ?_
  have he := pairs.rebox_iff.mpr ((pairs.directed_iff_test).mpr h)
  have hb : boxed pairs.val = boxed (pack '' Set.univ) := boxed_closure _
  unfold forget at he
  rw [hb, ← forget, forget_pairs] at he
  exact boxed_pairs_strict.ne he

end Hstar.Observation.Positive
