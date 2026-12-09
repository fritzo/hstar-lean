module

public import Hstar.LeastFixedPoint
import Hstar.CombinatorEquations

/-!
# Operational leastness of Turing's fixed-point combinator

The source term uses the worker `B (S I) (W I)`. Exposing a recursive
call from a bounded successful observation uses up head steps.
-/

@[expose] public section

namespace Hstar.Observation

private def turingWorkerCode : Code := .app (.app .compose (.app .s .ident)) .selfApply

private def turingCall (f : Code) : Code := .app (.app .selfApply turingWorkerCode) f

private theorem turing_contract {n : Nat} {f : Code} {args : List Code}
    (h : Within n (turingCall f) args) :
    ∃ m, m < n ∧ Within m (.app f (turingCall f)) args := by
  cases h with | app h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | w h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | i h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | b h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | s h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | i h =>
  exact ⟨_, by omega, .app h⟩

/-- Adding arbitrary outer wrappers `w` or `u` around subterms. -/
private inductive Wrap (w u : Code) : Code → Code → Prop where
  | refl (t : Code) : Wrap w u t t
  | wrapW {t t' : Code} : Wrap w u t t' → Wrap w u t (.app w t')
  | wrapU {t t' : Code} : Wrap w u t t' → Wrap w u t (.app u t')
  | app {f f' x x' : Code} : Wrap w u f f' → Wrap w u x x' → Wrap w u (.app f x) (.app f' x')

private inductive WrapBase (w u : Code) : Code → Code → Prop where
  | refl (t : Code) : WrapBase w u t t
  | app {f f' x x' : Code} : Wrap w u f f' → Wrap w u x x' → WrapBase w u (.app f x) (.app f' x')

private theorem Wrap.list_refl (w u : Code) : ∀ xs : List Code, List.Forall₂ (Wrap w u) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (Wrap.list_refl w u xs)

private theorem wrap_elim {w u : Code}
    (hw : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
      (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') → Probe (.app w t) rest)
    (hu : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
      (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') → Probe (.app u t) rest)
    {t t' : Code} {args rest : List Code} (ht : Wrap w u t t')
    (hs : List.Forall₂ (Wrap w u) args rest)
    (hbase : ∀ {t'' rest'}, WrapBase w u t t'' → List.Forall₂ (Wrap w u) args rest' →
      Probe t'' rest') :
    Probe t' rest := by
  induction ht generalizing rest with
  | refl => exact hbase (.refl _) hs
  | app hf hx => exact hbase (.app hf hx) hs
  | wrapW _ ih => exact hw _ hs (fun hs' => ih hs' hbase)
  | wrapU _ ih => exact hu _ hs (fun hs' => ih hs' hbase)

private theorem Succeeds.wrap_transfer {w u : Code}
    (hw : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
      (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') → Probe (.app w t) rest)
    (hu : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
      (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') → Probe (.app u t) rest)
    {t : Code} {args : List Code} (h : Succeeds t args) :
    ∀ {t' rest}, Wrap w u t t' → List.Forall₂ (Wrap w u) args rest → Probe t' rest := by
  induction h with
  | top args =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb _ => ?_
    cases hb with | refl => exact ⟨0, .top _⟩
  | app _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl => exact (probe_app _ _ _).mpr (ih (.refl _) (.cons (.refl _) hs))
    | app hf hx => exact (probe_app _ _ _).mpr (ih hf (.cons hx hs))
  | s _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app (.app hf hx) (.app hg hx)) hs
        exact ⟨k, .s hk⟩
  | k _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .k hk⟩
  | i _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .i hk⟩
  | b _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app hf (.app hg hx)) hs
        exact ⟨k, .b hk⟩
  | w _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app (.app hf hx) hx) hs
        exact ⟨k, .w hk⟩
  | j_left _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .j_left hk⟩
  | j_right _ ih =>
    intro u rest ht hs
    refine wrap_elim hw hu ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons _ hs => cases hs with | cons hy hs =>
        obtain ⟨k, hk⟩ := ih hy hs
        exact ⟨k, .j_right hk⟩

namespace Behavior

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "W" => (Algebra.denote Term.w : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "worker" => Algebra.comp (app S I) (app W I)

theorem leastFixedPoint_eq_turing : Y = app worker worker := by
  have hworker (x f : Behavior) : app (app worker x) f = app f (app (app x x) f) := by
    simp only [comp_apply, subs_apply, copy_apply, identity_apply]
  have hcode : ofCode turingWorkerCode = worker := by
    change app (app (ofCode .compose) (app (ofCode .s) (ofCode .ident)))
      (ofCode .selfApply) = _
    rw [primitive_b_eq, primitive_i_eq, selfApply_eq]
    rfl
  apply ext
  intro f
  rw [leastFixedPoint_apply]
  apply le_antisymm
  · exact fixed_le (hworker worker f).ge
  · induction f using Quotient.inductionOn with | h f
    change app (app worker worker) (ofCode f) ≤ fixed (ofCode f)
    rw [fixed_ofCode, ← hcode]
    have hcall : ofCode (turingCall f) = app (app (ofCode turingWorkerCode)
        (ofCode turingWorkerCode)) (ofCode f) := by
      change app (app (ofCode .selfApply) (ofCode turingWorkerCode)) (ofCode f) = _
      rw [selfApply_eq]
      change app (app (app W I) (ofCode turingWorkerCode)) (ofCode f) = _
      rw [copy_apply, identity_apply]
    rw [← hcall]
    exact guarded_le_prefixed turing_contract
      (equiv_of_head (fun args => (fixed_unfold_head f args).symm)).1

/-- Wadsworth's `J = Y (C B)` equals the identity combinator `I` in `H*`. -/
theorem leastFixedPoint_cb : app Y (app C B) = I := by
  rw [leastFixedPoint_apply]
  apply le_antisymm
  · apply fixed_le
    apply le_of_eq
    apply ext
    intro g
    apply ext
    intro x
    rw [cb_app, comp_apply, identity_apply, identity_apply]
  · obtain ⟨w, hw⟩ := ofCode_surjective (fixed (app C B))
    have hstep (x y : Behavior) : app (app (ofCode w) x) y = app x (app (ofCode w) y) := by
      rw [hw]
      conv_lhs => rw [fixed_unfold (app C B)]
      rw [← hw, cb_app, comp_apply]
    have htop : app (ofCode w) Top.top = Top.top := by
      apply ext
      intro y
      rw [hstep, top_apply, top_apply]
    have hw_step (x y : Code) (args : List Code) :
        Probe x (.app w y :: args) → Probe (.app w x) (y :: args) := by
      have heq : ofCode (.app x (.app w y)) = ofCode (.app (.app w x) y) := by
        simp only [← app_ofCode]
        exact (hstep (ofCode x) (ofCode y)).symm
      intro h
      exact (probe_app (.app w x) y args).mp
        ((equiv_of_eq heq).1.probes args ((probe_app x (.app w y) args).mpr h))
    have hw_top (x : Code) (hx : Probe x []) : Probe (.app w x) [] := by
      have h1 : Probe (.app x .top) [] :=
        (probe_nil _).mpr ((converges_app_top x).mpr ((probe_nil x).mp hx))
      have heq : ofCode (.app x .top) = ofCode (.app x (.app w .top)) := by
        change app (ofCode x) Top.top = app (ofCode x) (app (ofCode w) Top.top)
        rw [htop]
      have h2 : Probe x [.app w .top] :=
        (probe_app x (.app w .top) []).mp ((equiv_of_eq heq).1.probes [] h1)
      have h3 : Probe (.app w x) [.top] := hw_step x .top [] h2
      exact (probe_nil _).mpr ((converges_app_top (.app w x)).mp
        ((probe_nil _).mp ((probe_app (.app w x) .top []).mpr h3)))
    have hw_elim : ∀ {args rest} t, List.Forall₂ (Wrap w w) args rest →
        (∀ {rest'}, List.Forall₂ (Wrap w w) args rest' → Probe t rest') →
        Probe (.app w t) rest := by
      intro args rest t hs ih
      cases hs with
      | nil => exact hw_top t (ih .nil)
      | cons hy hys => exact hw_step t _ _ (ih (.cons (.wrapW hy) hys))
    apply le_of_app_le
    intro x
    rw [identity_apply, ← hw]
    obtain ⟨x, rfl⟩ := ofCode_surjective x
    rw [app_ofCode, ofCode_le]
    apply ProbeLess.contextual
    intro args ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hk.wrap_transfer hw_elim hw_elim (.wrapW (.refl x)) (Wrap.list_refl w w _)
    refine ⟨k + m, ?_⟩
    have hrep : List.replicate k Code.top ++ List.replicate m Code.top =
        List.replicate (k + m) Code.top := by
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ, Nat.succ_add]
    simpa only [List.append_assoc, hrep] using hm

/-- Pointwise fixed point of `S f` equals `Y ∘ f`. -/
theorem leastFixedPoint_comp_s :
    Algebra.comp Y S = app B Y := by
  apply ext; intro f
  rw [comp_apply, leastFixedPoint_apply]
  change fixed (app S f) = Algebra.comp Y f
  apply le_antisymm
  · apply fixed_le
    apply le_of_eq; apply ext; intro x
    rw [subs_apply, comp_apply, leastFixedPoint_apply, ← fixed_unfold]
  · apply le_of_app_le; intro x
    rw [comp_apply, leastFixedPoint_apply]
    apply fixed_le
    have h := congrArg (app · x) (fixed_unfold (app S f)).symm
    rw [subs_apply] at h
    exact h.le

/-- `Y (C B ∘ B)` equals the identity combinator `I` in `H*`. -/
theorem leastFixedPoint_comp_cb_b : app Y (Algebra.comp (app C B) B) = I := by
  rw [leastFixedPoint_apply]
  apply le_antisymm
  · apply fixed_le
    apply le_of_eq; apply ext; intro g; apply ext; intro x
    rw [comp_apply, cb_app, comp_apply]
    change app g (Algebra.comp I x) = app (app I g) x
    rw [Algebra.identity_comp, identity_apply]
  · obtain ⟨w, hw⟩ := ofCode_surjective (fixed (Algebra.comp (app C B) B))
    let u : Code := .app .compose w
    have hu_eq : ofCode u = app B (ofCode w) := by
      change app (ofCode .compose) (ofCode w) = _
      rw [primitive_b_eq]
    have hstep_w (x y : Behavior) :
        app (app (ofCode w) x) y = app x (app (ofCode u) y) := by
      rw [hu_eq, hw]
      conv_lhs => rw [fixed_unfold (Algebra.comp (app C B) B)]
      rw [← hw, comp_apply, cb_app, comp_apply]
    have hstep_u (x y : Behavior) :
        app (app (ofCode u) x) y = app (ofCode w) (app x y) := by
      rw [hu_eq, b_eval]
    have htop_w : app (ofCode w) Top.top = Top.top := by
      apply ext; intro y
      rw [hstep_w, top_apply, top_apply]
    have htop_u : app (ofCode u) Top.top = Top.top := by
      apply ext; intro y
      rw [hstep_u, top_apply, htop_w]
    have hw_step (x y : Code) (args : List Code) :
        Probe x (.app u y :: args) → Probe (.app w x) (y :: args) := by
      have heq : ofCode (.app x (.app u y)) = ofCode (.app (.app w x) y) := by
        simp only [← app_ofCode]
        exact (hstep_w (ofCode x) (ofCode y)).symm
      intro h
      exact (probe_app (.app w x) y args).mp
        ((equiv_of_eq heq).1.probes args ((probe_app x (.app u y) args).mpr h))
    have hu_step (x y : Code) (args : List Code) :
        Probe (.app w (.app x y)) args → Probe (.app u x) (y :: args) := by
      have heq : ofCode (.app w (.app x y)) = ofCode (.app (.app u x) y) := by
        simp only [← app_ofCode]
        exact (hstep_u (ofCode x) (ofCode y)).symm
      intro h
      exact (probe_app (.app u x) y args).mp ((equiv_of_eq heq).1.probes args h)
    have hw_top (x : Code) (hx : Probe x []) : Probe (.app w x) [] := by
      have h1 : Probe (.app x .top) [] :=
        (probe_nil _).mpr ((converges_app_top x).mpr ((probe_nil x).mp hx))
      have heq : ofCode (.app x .top) = ofCode (.app x (.app u .top)) := by
        change app (ofCode x) Top.top = app (ofCode x) (app (ofCode u) Top.top)
        rw [htop_u]
      have h2 : Probe x [.app u .top] :=
        (probe_app x (.app u .top) []).mp ((equiv_of_eq heq).1.probes [] h1)
      have h3 : Probe (.app w x) [.top] := hw_step x .top [] h2
      exact (probe_nil _).mpr ((converges_app_top (.app w x)).mp
        ((probe_nil _).mp ((probe_app (.app w x) .top []).mpr h3)))
    have hu_top (x : Code) (hx : Probe x []) : Probe (.app u x) [] := by
      have h1 : Probe (.app x .top) [] :=
        (probe_nil _).mpr ((converges_app_top x).mpr ((probe_nil x).mp hx))
      have h2 : Probe (.app w (.app x .top)) [] := hw_top (.app x .top) h1
      have h3 : Probe (.app u x) [.top] := hu_step x .top [] h2
      exact (probe_nil _).mpr ((converges_app_top (.app u x)).mp
        ((probe_nil _).mp ((probe_app (.app u x) .top []).mpr h3)))
    have hw_elim : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
        (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') →
        Probe (.app w t) rest := by
      intro args rest t hs ih
      cases hs with
      | nil => exact hw_top t (ih .nil)
      | cons hy hys => exact hw_step t _ _ (ih (.cons (.wrapU hy) hys))
    have hu_elim : ∀ {args rest} t, List.Forall₂ (Wrap w u) args rest →
        (∀ {rest'}, List.Forall₂ (Wrap w u) args rest' → Probe t rest') →
        Probe (.app u t) rest := by
      intro args rest t hs ih
      cases hs with
      | nil => exact hu_top t (ih .nil)
      | cons hy hys =>
        cases hys with
        | nil =>
          exact hu_step t _ [] (hw_top (.app t _) ((probe_app t _ []).mpr (ih (.cons hy .nil))))
        | cons hz hzs =>
          exact hu_step t _ (_ :: _) (hw_step (.app t _) _ _
            ((probe_app t _ _).mpr (ih (.cons hy (.cons (.wrapU hz) hzs)))))
    apply le_of_app_le
    intro x
    rw [identity_apply, ← hw]
    obtain ⟨x, rfl⟩ := ofCode_surjective x
    rw [app_ofCode, ofCode_le]
    apply ProbeLess.contextual
    intro args ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hk.wrap_transfer hw_elim hu_elim (.wrapW (.refl x)) (Wrap.list_refl w u _)
    refine ⟨k + m, ?_⟩
    have hrep : List.replicate k Code.top ++ List.replicate m Code.top =
        List.replicate (k + m) Code.top := by
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ, Nat.succ_add]
    simpa only [List.append_assoc, hrep] using hm

end Behavior
end Hstar.Observation
