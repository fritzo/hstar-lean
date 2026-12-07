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

/-- Adding arbitrary outer wrappers `w` around subterms. -/
private inductive Wrap (w : Code) : Code → Code → Prop where
  | refl (t : Code) : Wrap w t t
  | wrap {t u : Code} : Wrap w t u → Wrap w t (.app w u)
  | app {f f' x x' : Code} : Wrap w f f' → Wrap w x x' → Wrap w (.app f x) (.app f' x')

private inductive WrapBase (w : Code) : Code → Code → Prop where
  | refl (t : Code) : WrapBase w t t
  | app {f f' x x' : Code} : Wrap w f f' → Wrap w x x' → WrapBase w (.app f x) (.app f' x')

private theorem Wrap.list_refl (w : Code) : ∀ xs : List Code, List.Forall₂ (Wrap w) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (Wrap.list_refl w xs)

private theorem probe_wrap_step {w : Code}
    (hw_step : ∀ x y args, Probe x (.app w y :: args) → Probe (.app w x) (y :: args))
    (hw_top : ∀ x, Probe x [] → Probe (.app w x) [])
    {args rest : List Code} {u : Code}
    (hs : List.Forall₂ (Wrap w) args rest)
    (ih : ∀ {rest'}, List.Forall₂ (Wrap w) args rest' → Probe u rest') :
    Probe (.app w u) rest := by
  cases hs with
  | nil => exact hw_top u (ih .nil)
  | cons hy hys => exact hw_step u _ _ (ih (.cons (.wrap hy) hys))

private theorem wrap_elim {w : Code}
    (hw_step : ∀ x y args, Probe x (.app w y :: args) → Probe (.app w x) (y :: args))
    (hw_top : ∀ x, Probe x [] → Probe (.app w x) [])
    {t u : Code} {args rest : List Code} (ht : Wrap w t u)
    (hs : List.Forall₂ (Wrap w) args rest)
    (hbase : ∀ {u' rest'}, WrapBase w t u' → List.Forall₂ (Wrap w) args rest' → Probe u' rest') :
    Probe u rest := by
  induction ht generalizing rest with
  | refl => exact hbase (.refl _) hs
  | app hf hx => exact hbase (.app hf hx) hs
  | wrap _ ih => exact probe_wrap_step hw_step hw_top hs (fun hs' => ih hs' hbase)

private theorem Succeeds.wrap_transfer {w : Code}
    (hw_step : ∀ x y args, Probe x (.app w y :: args) → Probe (.app w x) (y :: args))
    (hw_top : ∀ x, Probe x [] → Probe (.app w x) [])
    {t : Code} {args : List Code} (h : Succeeds t args) :
    ∀ {u rest}, Wrap w t u → List.Forall₂ (Wrap w) args rest → Probe u rest := by
  induction h with
  | top args =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb _ => ?_
    cases hb with | refl => exact ⟨0, .top _⟩
  | app _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl => exact (probe_app _ _ _).mpr (ih (.refl _) (.cons (.refl _) hs))
    | app hf hx => exact (probe_app _ _ _).mpr (ih hf (.cons hx hs))
  | s _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app (.app hf hx) (.app hg hx)) hs
        exact ⟨k, .s hk⟩
  | k _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .k hk⟩
  | i _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .i hk⟩
  | b _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app hf (.app hg hx)) hs
        exact ⟨k, .b hk⟩
  | w _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hf hs => cases hs with | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (.app (.app hf hx) hx) hs
        exact ⟨k, .w hk⟩
  | j_left _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
    cases hb with
    | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        obtain ⟨k, hk⟩ := ih hx hs
        exact ⟨k, .j_left hk⟩
  | j_right _ ih =>
    intro u rest ht hs
    refine wrap_elim hw_step hw_top ht hs fun hb hs => ?_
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
    apply le_of_app_le
    intro x
    rw [identity_apply, ← hw]
    obtain ⟨x, rfl⟩ := ofCode_surjective x
    rw [app_ofCode, ofCode_le]
    apply ProbeLess.contextual
    intro args ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hk.wrap_transfer hw_step hw_top (.wrap (.refl x)) (Wrap.list_refl w _)
    refine ⟨k + m, ?_⟩
    have hrep : List.replicate k Code.top ++ List.replicate m Code.top =
        List.replicate (k + m) Code.top := by
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ, Nat.succ_add]
    simpa only [List.append_assoc, hrep] using hm

end Behavior
end Hstar.Observation
