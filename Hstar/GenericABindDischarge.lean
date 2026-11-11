module

public import Hstar.DefinableClosure
import Hstar.ClockedStrictness
import Hstar.GenericABindApproximation
import Hstar.HeadReadback
import Hstar.AdjointPairs
import Mathlib.Data.List.Forall2
public import Hstar.GenericABind
import Hstar.GenericABindPure

/-! Operational discharge for a pure callback and any pure pending
arguments. The retraction-only proof uses strictness at each call. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

private inductive RetractionAtoms (r : Code) : Atom → Code → Prop where
  | rigid (name : Nat) : RetractionAtoms r (.rigid name) .top
  | retract : RetractionAtoms r (.retract 0) r

private inductive SectionAtoms (sec : Code) : Atom → Code → Prop where
  | rigid (name : Nat) : SectionAtoms sec (.rigid name) .top
  | sectionCode : SectionAtoms sec (.sec 0) sec

private theorem no_section {next last : Nat} {x : Expr 0} {args : List (Expr 0)}
    {h : Head} (he : Exposes next x args last h) (r : Code) :
    ∀ {c cs}, FlatCode (RetractionAtoms r) x c →
      List.Forall₂ (FlatCode (RetractionAtoms r)) args cs →
      ∀ a, h.atom ≠ some (.sec a) := by
  refine Exposes.rec (motive_1 := fun _ x args _ h _ => ∀ {c cs}, FlatCode (RetractionAtoms r) x c →
    List.Forall₂ (FlatCode (RetractionAtoms r)) args cs → ∀ a, h.atom ≠ some (.sec a))
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he
  · intros; simp [Head.top]
  · intro _ _ _ _ _ _ hx _
    cases hx with
    | atom ha => cases ha <;> simp
  · intro _ _ _ _ _ _ _ ih _ _ hx hs
    cases hx with
    | app hf hx => exact ih hf (.cons hx hs)
  · intro _ f x _ _ _ _ ih _ _ _ hs
    exact ih (.code f) (.cons (.code x) hs)
  · intro _ _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩
    exact ih (.app (.app hf hx) (.app hg hx)) hs
  · intro _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩
    exact ih hx hs
  · intro _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hx, hs⟩
    exact ih hx hs
  · intro _ _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩
    exact ih (.app hf (.app hg hx)) hs
  · intro _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩
    exact ih (.app (.app hf hx) hx) hs
  · intro _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩
    exact ih hx hs
  · intro _ _ _ _ _ _ _ ih _ _ _ hs
    rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩
    exact ih hy hs
  · intros; cases ‹FlatCode _ _ _›
  · intros; cases ‹FlatCode _ _ _›
  · intro next c _ _ _ _ _ ih _ _ _ hs
    exact ih (.code c) (List.rel_append hs (.cons (.atom (.rigid next)) .nil))
  · intros; cases ‹FlatCode _ _ _›
  · intros; cases ‹FlatCode _ _ _›
  · intros; cases ‹FlatCode _ _ _›
  · intros; simp [Head.top]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ iht _ _ _ _ hs
    cases hs with
    | cons hx _ => exact (iht hx .nil _ rfl).elim
  · intros; simp [Head.top]
  all_goals intros; exact True.intro

private theorem retraction_lift (r : Code) (strict : app (ofCode r) ⊥ = ⊥) :
    ∀ fuel, FlatCode.LiftAt (RetractionAtoms r) fuel := by
  apply FlatCode.lift RetractionAtoms.rigid
  intro fuel ih next a c args cs pad ha hs hw
  cases ha with
  | rigid name => exact ⟨next, _, .atom (by intro i he; cases he)⟩
  | retract =>
    cases hs with
    | nil => exact ⟨next, _, .atom (by intros; rfl)⟩
    | @cons x c xs cs hx _ =>
      obtain ⟨arity, cost, hcost, hrun⟩ := strict_head_argument_cost r strict hw
      obtain ⟨mid, h, he⟩ := ih cost hcost next x c [] [] arity hx .nil hrun
      exact ⟨mid, .top, .mismatch he (fun hm => no_section he r hx .nil _ hm.1)⟩

private theorem section_lift (sec : Code) : ∀ fuel, FlatCode.LiftAt (SectionAtoms sec) fuel := by
  apply FlatCode.lift SectionAtoms.rigid
  intro _ _ next a c args _ _ ha _ _
  cases ha with
  | rigid => exact ⟨next, _, .atom (by intro i he; cases he)⟩
  | sectionCode => exact ⟨next, _, .atom (by intro i he; cases he)⟩

private def oneField (i : Fin 2) (f : Code) : Expr 0 :=
  .bind (.app (.code f) (.var i))

private def oneFieldCode (i : Fin 2) : Code :=
  Fin.cases .top (fun _ => .ofTerm .div) i

private theorem code_args {atoms : Atom → Code → Prop} (xs : List Code) :
    List.Forall₂ (FlatCode atoms) (xs.map Expr.code) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.code x) ih

private theorem one_field_iff (i : Fin 2) (f : Code) (xs : List Code) :
    (∃ last h, Exposes 0 (oneField i f) (xs.map Expr.code) last h) ↔
      Probe (.app f (oneFieldCode i)) xs := by
  constructor
  · rintro ⟨last, h, he⟩
    unfold oneField at he
    cases he with
    | bind he =>
      have ha : LiveStack 1 (xs.map Expr.code) := by
        intro x hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact .code _
      have ht : LiveAt 0 (n := 2) (.app (.code f) (.var i)) := .app (.code _) (.var _)
      obtain ⟨budget, tests, safe, hpos⟩ := he.realized ht.openPair ha
      let atoms := atomValue budget (tests.realize budget) (fun _ => false)
      have hle : atoms (Fin.cases (.sec 0) (fun _ => .retract 0) i) ≤ ofCode (oneFieldCode i) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact _root_.le_top
        · change tests.realize budget 0 ≤ ofCode (.ofTerm .div)
          rw [← Behavior.denote_eq]
          apply (le_div_iff_strict _).mpr
          exact admissible_strict (tests.realize_exact safe 0).le
      have hdenote : (xs.map Expr.code).map (exprValue budget (tests.realize budget) (fun _ => false)) =
          xs.map ofCode := by
        simp only [List.map_map, Function.comp_def, exprValue, Expr.evalClosed, Expr.denote_code]
      rw [hdenote] at hpos
      have hx : ((Expr.var i : Expr 2).openPair 0).evalClosed atoms =
          atoms (Fin.cases (.sec 0) (fun _ => .retract 0) i) := by
        refine Fin.cases rfl (fun j => ?_) i
        exact Fin.cases rfl (fun k => Fin.elim0 k) j
      change applyList (((Expr.app (.code f) (.var i)).openPair 0).evalClosed atoms) _ ≠ ⊥ at hpos
      rw [show (Expr.app (.code f) (.var i)).openPair 0 =
        .app (.code f) ((Expr.var i).openPair 0) from rfl, Expr.evalClosed,
        Expr.denote_app, Expr.denote_code] at hpos
      change applyList (app (ofCode f) (((Expr.var i : Expr 2).openPair 0).evalClosed atoms)) _ ≠ ⊥ at hpos
      rw [hx] at hpos
      apply (converges_applyArgs _ _).mp
      apply (converges_iff_ne_bot _).mpr
      rw [ofCode_applyArgs]
      intro hzero
      change applyList (app (ofCode f) (ofCode (oneFieldCode i))) (xs.map ofCode) = ⊥ at hzero
      apply hpos
      exact (applyList_mono (app_mono le_rfl hle) _).trans_eq hzero |>.antisymm _root_.bot_le
  · rintro ⟨pad, hpad⟩
    obtain ⟨fuel, hw⟩ := hpad.bounded
    revert hw
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hw
      have hcode : FlatCode (SectionAtoms .top) (.app (.code f) (.atom (.sec 0)))
          (.app f .top) := .app (.code _) (.atom .sectionCode)
      obtain ⟨last, h, he⟩ := section_lift .top fuel 1 _ _ _ xs pad hcode (code_args xs) hw
      exact ⟨last, h, .bind he⟩
    · intro hw
      have hcode : FlatCode (RetractionAtoms (.ofTerm .div)) (.app (.code f) (.atom (.retract 0)))
          (.app f (.ofTerm .div)) := .app (.code _) (.atom .retract)
      have hstrict : app (ofCode (.ofTerm .div)) ⊥ = ⊥ := by
        rw [← Behavior.denote_eq]
        exact div_bot
      obtain ⟨last, h, he⟩ := retraction_lift _ hstrict fuel 1 _ _ _ xs pad hcode (code_args xs) hw
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨last, h, .bind he⟩

theorem discharge_unused_retraction_head (f : Code) (xs : List Code) :
    (∃ last h, Exposes 0 (.bind (.app (.code f) (.var 0))) (xs.map Expr.code) last h) ↔
      Probe (.app f .top) xs :=
  one_field_iff 0 f xs

theorem discharge_unused_section_head (f : Code) (xs : List Code) :
    (∃ last h, Exposes 0 (.bind (.app (.code f) (.var 1))) (xs.map Expr.code) last h) ↔
      Probe (.app f (.ofTerm .div)) xs :=
  one_field_iff 1 f xs

theorem discharge_unused_both_head (c : Code) (xs : List Code) :
    (∃ last h, Exposes 0 (.bind (.code c)) (xs.map Expr.code) last h) ↔ Probe c xs := by
  rw [← code_head_probe_iff c xs 1]
  constructor
  · rintro ⟨last, h, he⟩
    cases he with
    | bind he => exact ⟨last, h, he⟩
  · rintro ⟨last, h, he⟩
    exact ⟨last, h, .bind he⟩

end Hstar.GenericABind
