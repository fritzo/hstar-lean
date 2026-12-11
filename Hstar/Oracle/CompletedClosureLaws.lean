module

public import Hstar.Oracle.CompletedGenerators
public import Hstar.TestingLogic
import Hstar.CombinatorEquations
import Hstar.Pair.JoinObstruction

/-! # Commutation and closure-preserving maps on completed terms -/

@[expose] public noncomputable section

namespace Hstar.Observation.OTerm

open Behavior

variable {ι : Sort*} {X : ι → Behavior}

local notation "BOT" => (Bot.bot : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

abbrev closureTerm (f : OTerm) : OTerm := .app (.const V) f

theorem osem_le_closure (f x : OTerm) :
    osem X x ≤ osem X (.app (closureTerm f) x) :=
  osem_le_of_forall_interp fun o => le_closure (interp o f) (interp o x)

theorem osem_map_closure_le (f x : OTerm) :
    osem X (.app f (.app (closureTerm f) x)) ≤ osem X (.app (closureTerm f) x) :=
  osem_le_of_forall_interp fun o => map_closure_le (interp o f) (interp o x)

variable [Nonempty ι]

theorem osem_closure_comp_le_comp_closure (hX : Directed (· ≤ ·) X) {a f : OTerm}
    (h : osem X (compTerm f a) ≤ osem X (compTerm a f)) :
    osem X (compTerm (closureTerm f) a) ≤ osem X (compTerm a (closureTerm f)) := by
  apply (osem_le_iff_app hX _ _).mpr
  intro c
  let x := OTerm.const (ofCode c)
  let z := OTerm.app (closureTerm f) x
  let y := OTerm.app a z
  rw [osem_comp_apply, osem_comp_apply]
  have hm : osem X (.app a x) ≤ osem X y := osem_app_le hX le_rfl (osem_le_closure f x)
  have he : osem X (.app f y) ≤ osem X y := by
    have hh := osem_app_le hX h (le_refl (osem X z))
    rw [osem_comp_apply, osem_comp_apply] at hh
    exact hh.trans (osem_app_le hX le_rfl (osem_map_closure_le f x))
  exact (osem_app_le hX le_rfl hm).trans (osem_V_le hX he)

/-- The finite iterations underlying the corrected closure operator. -/
def closureIteration (f x : OTerm) : Nat → OTerm
  | 0 => .const BOT
  | n + 1 => joinTerm x (.app f (closureIteration f x n))

private theorem interp_closureIteration (o : Behavior) (f x : OTerm) (n : Nat) :
    interp o (closureIteration f x n) = unfold (closureBody (interp o f) (interp o x)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closureIteration, interp_joinTerm, interp, ih, unfold, closureBody_apply]

/-- Binary join preservation suffices to commute the outer map with
closure iteration. Each approximation uses the same oracle for the
function, seed, and outer map. -/
theorem osem_comp_closure_le_closure_comp (hX : Directed (· ≤ ·) X) {a f : OTerm}
    (ha : JoinPreserving X a) (h : osem X (compTerm a f) ≤ osem X (compTerm f a)) :
    osem X (compTerm a (closureTerm f)) ≤ osem X (compTerm (closureTerm f) a) := by
  apply (osem_le_iff_app hX _ _).mpr
  intro c
  let x := OTerm.const (ofCode c)
  let z := OTerm.app (closureTerm f) (.app a x)
  rw [osem_comp_apply, osem_comp_apply]
  change osem X (.app a (.app (closureTerm f) x)) ≤ osem X z
  have hz : osem X (.app a x) ≤ osem X z := osem_le_closure f _
  have hi (n : Nat) : osem X (.app a (closureIteration f x n)) ≤ osem X z := by
    induction n with
    | zero =>
      exact (osem_app_le hX le_rfl (osem_le_of_forall_interp fun _ => _root_.bot_le)).trans hz
    | succ n ih =>
      rw [closureIteration, ha, osem_joinTerm]
      apply sup_le hz
      have hh := osem_app_le hX h (le_refl (osem X (closureIteration f x n)))
      rw [osem_comp_apply, osem_comp_apply] at hh
      exact hh.trans ((osem_app_le hX le_rfl ih).trans (osem_map_closure_le f _))
  refine iSup_le fun i => ?_
  let b := closureBody (interp (X i) f) (interp (X i) x)
  change Completion.embed (Behavior.app (interp (X i) a)
    (Behavior.app (closure (interp (X i) f)) (interp (X i) x))) ≤ _
  rw [closure_apply]
  change Completion.embed (Behavior.app (interp (X i) a) (fixed b)) ≤ _
  have hmono : Monotone (unfold b) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact _root_.bot_le
    | succ n ih => exact app_mono le_rfl ih
  have hdir : Directed (· ≤ ·) (unfold b) :=
    fun n m => ⟨max n m, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  have hf : Completion.embed (fixed b) ≤ ⨆ n, Completion.embed (unfold b n) := by
    intro args hh
    rw [Completion.mem_embed, traces_fixed, Set.mem_iUnion] at hh
    exact (Completion.mem_iSup _ _).mpr hh
  apply (Completion.embed_app_le_iSup hdir (interp (X i) a) hf).trans
  refine iSup_le fun n => ?_
  have hn := embed_le_osem X (.app a (closureIteration f x n)) i
  simpa only [interp, interp_closureIteration, b] using hn.trans (hi n)

/-- A term preserving closure types under application. -/
def PreservesClosures (X : ι → Behavior) (f : OTerm) : Prop :=
  ∀ t, IsClosure X t → IsClosure X (.app f t)

theorem IsClosure.of_osem_eq (hX : Directed (· ≤ ·) X) {a b : OTerm}
    (ha : IsClosure X a) (h : osem X a = osem X b) : IsClosure X b :=
  (osem_app_congr hX rfl h.symm).trans (ha.trans h)

theorem PreservesClosures.identity (hX : Directed (· ≤ ·) X) : PreservesClosures X (.const I) :=
  fun t ht => ht.of_osem_eq hX (osem_eq_of_forall_interp fun o => (Behavior.identity_apply (interp o t)).symm)

omit [Nonempty ι] in
theorem PreservesClosures.universe : PreservesClosures X (.const V) :=
  fun t _ => osem_eq_of_forall_interp fun o => closure_closure (interp o t)

omit [Nonempty ι] in
theorem PreservesClosures.intersection (a : OTerm) :
    PreservesClosures X (.app (.const (Algebra.denote .intersection)) a) :=
  fun t _ => osem_intersection_closure a t

theorem PreservesClosures.constant (hX : Directed (· ≤ ·) X) {a : OTerm} (ha : IsClosure X a) :
    PreservesClosures X (.app (.const (Algebra.denote .k)) a) :=
  fun t _ => ha.of_osem_eq hX (osem_eq_of_forall_interp fun o => (k_apply (interp o a) (interp o t)).symm)

theorem PreservesClosures.comp (hX : Directed (· ≤ ·) X) {f g : OTerm}
    (hf : PreservesClosures X f) (hg : PreservesClosures X g) : PreservesClosures X (compTerm f g) :=
  fun t ht => (hf _ (hg _ ht)).of_osem_eq hX (osem_comp_apply f g t).symm

theorem PreservesClosures.arrow (hX : Directed (· ≤ ·) X) {f g h : OTerm}
    (hf : PreservesClosures X f) (hg : PreservesClosures X g)
    (he : ∀ t, osem X (.app h t) = osem X (arrowTerm (.app f t) (.app g t))) :
    PreservesClosures X h :=
  fun t ht => IsClosure.of_osem_eq hX (a := arrowTerm (.app f t) (.app g t))
    (osem_arrow_closure hX (hf t ht) (hg t ht)) (he t).symm

theorem PreservesClosures.arrowDomain (hX : Directed (· ≤ ·) X) {a : OTerm} (ha : IsClosure X a) :
    PreservesClosures X (.app (.const (Algebra.denote .typeArrow)) a) :=
  fun _ => osem_arrow_closure hX ha

theorem PreservesClosures.arrowCodomain (hX : Directed (· ≤ ·) X) {b : OTerm} (hb : IsClosure X b) :
    PreservesClosures X (.app (.app (.const (Algebra.denote .c)) (.const (Algebra.denote .typeArrow))) b) :=
  fun t ht => IsClosure.of_osem_eq hX (a := arrowTerm t b) (osem_arrow_closure hX ht hb)
    (osem_eq_of_forall_interp fun o => (tran_apply (Algebra.denote .typeArrow) (interp o b) (interp o t)).symm)

theorem PreservesClosures.arrowDiagonal (hX : Directed (· ≤ ·) X) :
    PreservesClosures X (.app (.const (Algebra.denote .w)) (.const (Algebra.denote .typeArrow))) :=
  fun t ht => IsClosure.of_osem_eq hX (a := arrowTerm t t) (osem_arrow_closure hX ht ht)
    (osem_eq_of_forall_interp fun o => (copy_apply (Algebra.denote .typeArrow) (interp o t)).symm)

theorem PreservesClosures.arrowSubs (hX : Directed (· ≤ ·) X) {f g : OTerm}
    (hf : PreservesClosures X f) (hg : PreservesClosures X g) : PreservesClosures X
      (.app (.app (.const (Algebra.denote .s)) (compTerm (.const (Algebra.denote .typeArrow)) f)) g) := by
  apply hf.arrow hX hg
  intro t
  apply osem_eq_of_forall_interp
  intro o
  simp only [interp, compTerm, arrowTerm, subs_apply, b_eval]

omit [Nonempty ι] in
theorem PreservesClosures.mu_unfold {f : OTerm} (hf : PreservesClosures X f) :
    osem X (muTerm f) = osem X (.app f (muTerm f)) :=
  osem_mu_unfold_of_preserves f hf

omit [Nonempty ι] in
theorem osem_semi_values (t : OTerm) :
    ∃ v : TestingLogic.Verdict, osem X (.app (.const rawSemi) t) = Completion.embed v.val := by
  let y : OTerm := .app (.const rawSemi) t
  have hs (i : ι) : TestingLogic.IsSemi (interp (X i) y) := TestingLogic.isSemi_rawSemi _
  by_cases ht : ∃ i, interp (X i) y = TOP
  · obtain ⟨i, hi⟩ := ht
    exact ⟨.error, (iSup_le fun _ => (Completion.embed_le_iff _ _).mpr _root_.le_top).antisymm
      (hi ▸ embed_le_osem X y i)⟩
  · by_cases hp : ∃ i, interp (X i) y = I
    · obtain ⟨i, hi⟩ := hp
      refine ⟨.pass, le_antisymm (iSup_le fun j => (Completion.embed_le_iff _ _).mpr ?_) ?_⟩
      · rcases hs j with h | h | h
        · rw [h]; exact _root_.bot_le
        · exact h.le
        · exact (ht ⟨j, h⟩).elim
      · have h := embed_le_osem X y i
        rwa [hi] at h
    · refine ⟨.fail, (iSup_le fun i => (Completion.embed_le_iff _ _).mpr ?_).antisymm
        (Completion.embed_bot_le _)⟩
      rcases hs i with h | h | h
      · exact h.le
      · exact (hp ⟨i, h⟩).elim
      · exact (ht ⟨i, h⟩).elim

/-- Applying the semiboolean cast to a closure gives identity or top. -/
theorem osem_semi_of_isClosure (hX : Directed (· ≤ ·) X) {t : OTerm} (ht : IsClosure X t) :
    osem X (.app (.const rawSemi) t) = osem X (.const I) ∨
      osem X (.app (.const rawSemi) t) = osem X (.const TOP) := by
  obtain ⟨v, hv⟩ := osem_semi_values (X := X) t
  cases v with
  | fail =>
    have h : osem X (.const I) ≤ osem X (.app (.const rawSemi) t) :=
      (osem_eq_of_forall_interp
        (s := .const I) (t := .app (.const rawSemi) (.const I))
        (fun _ => ((TestingLogic.rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))).symm)).le.trans
      (osem_app_le hX le_rfl (osem_identity_le_of_isClosure hX ht))
    rw [hv, osem_const, Completion.embed_le_iff] at h
    exact (identity_ne_bot (le_bot_iff.mp h)).elim
  | pass => exact Or.inl (hv.trans (osem_const _).symm)
  | error => exact Or.inr (hv.trans (osem_const _).symm)

theorem PreservesClosures.semi (hX : Directed (· ≤ ·) X) : PreservesClosures X (.const rawSemi) := by
  intro t ht
  rcases osem_semi_of_isClosure hX ht with h | h
  · exact (isClosure_const closure_identity).of_osem_eq hX h.symm
  · exact (isClosure_const closure_top).of_osem_eq hX h.symm

/-- Apply a semiboolean obtained from one closure to a second closure.
The result is a closure in both possible cases. -/
theorem PreservesClosures.applySemi (hX : Directed (· ≤ ·) X) {f g h : OTerm}
    (hf : PreservesClosures X f) (hg : PreservesClosures X g)
    (he : ∀ t, osem X (.app h t) = osem X (.app (.app (.const rawSemi) (.app f t)) (.app g t))) :
    PreservesClosures X h := by
  intro t ht
  rcases osem_semi_of_isClosure hX (hf t ht) with hi | htop
  · have h := (he t).trans ((osem_app_congr hX hi rfl).trans
      (osem_eq_of_forall_interp fun o => Behavior.identity_apply (interp o (.app g t))))
    exact (hg t ht).of_osem_eq hX h.symm
  · have h := (he t).trans ((osem_app_congr hX htop rfl).trans
      (osem_eq_of_forall_interp (t := .const TOP) fun o => top_apply (interp o (.app g t))))
    exact (isClosure_const closure_top).of_osem_eq hX h.symm

theorem PreservesClosures.semiSubs (hX : Directed (· ≤ ·) X) {f g : OTerm}
    (hf : PreservesClosures X f) (hg : PreservesClosures X g) : PreservesClosures X
      (.app (.app (.const (Algebra.denote .s)) (compTerm (.const rawSemi) f)) g) := by
  apply hf.applySemi hX hg
  intro t
  apply osem_eq_of_forall_interp
  intro o
  simp only [interp, compTerm, subs_apply, b_eval]

theorem PreservesClosures.semiArgument (hX : Directed (· ≤ ·) X) {a : OTerm} (ha : IsClosure X a) :
    PreservesClosures X (.app (.app (.const (Algebra.denote .c)) (.const rawSemi)) a) := by
  apply (PreservesClosures.identity hX).applySemi hX (PreservesClosures.constant hX ha)
  intro t
  apply osem_eq_of_forall_interp
  intro o
  simp only [interp, tran_apply, Behavior.identity_apply, k_apply]

end Hstar.Observation.OTerm
