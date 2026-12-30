module

public import Hstar.Oracle.DiagonalSelectors
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.MaskStream

/-! # Individual finite selectors and finite tables

A nonzero lower approximation to a selector can be normalized on its
chosen point. The point itself need not have a finite name.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- The witness is finite and can depend on the point. -/
def FiniteSelectors (D : Completion → Prop) :=
  ∀ x, D x → ∃ p, app (value p) x = I ∧ ∀ y, D y → y ≠ x → app (value p) y = BOT

variable {D : Completion → Prop}

theorem FiniteSelectors.selectable (h : FiniteSelectors D) : Selectable D := by
  intro x hx
  obtain ⟨p,e⟩ := h x hx
  exact ⟨value p,e⟩

theorem finite_selectors (h : Selectable D) : FiniteSelectors D := by
  intro x hx
  obtain ⟨p,e,z⟩ := h x hx
  obtain ⟨b,u⟩ := live_below (show app p x ≠ BOT from
    fun d => Plotkin.idB_ne_bot (embedding.injective (e.symm.trans d)))
  have eq : value (ClosedLambda.termOf b.val) = embed b.val := by
    rw [value,ClosedLambda.denote_termOf]
  refine ⟨MaskStream.check ◆ ClosedLambda.termOf b.val,?_,?_⟩
  · rw [value_comp,comp_apply,eq]
    exact MaskStream.check_pos ((app_mono b.property le_rfl).trans_eq e) u
  intro y hy ne
  have d := le_antisymm ((app_mono b.property le_rfl).trans_eq (z y hy ne)) (embed_bot_le _)
  rw [value_comp,comp_apply,eq,d,MaskStream.check_neg]

theorem exists_iff_finite_selectors : (∃ s, Certified D s) ↔ FiniteSelectors D :=
  exists_iff.trans ⟨finite_selectors,FiniteSelectors.selectable⟩

/-- Compile a finite table from a list of indices, selectors and entries. -/
def tabulate {α : Type} (p f : α → Term) : List α → Term
  | [] => Term.bottom
  | a :: l => Term.j ▹ ((Term.box ▹ f a) ◆ p a) ▹ tabulate p f l

theorem tabulate_at (p f : {x // D x} → Term)
    (on : ∀ a, app (value (p a)) a.val = I)
    (off : ∀ a y, D y → y ≠ a.val → app (value (p a)) y = BOT)
    (x : {x // D x}) (l : List {x // D x}) [DecidableEq {x // D x}] :
    app (value (tabulate p f l)) x.val = if x ∈ l then value (f x) else BOT := by
  induction l with
  | nil => simp [tabulate,value_bot,bot_apply]
  | cons a l ih =>
    rw [tabulate,value_app,value_app,show value .j = embed (Algebra.denote Term.j) from rfl,
      j_apply,sup_app,value_comp,comp_apply,value_app,
      show value .box = box by rw [Term.box,value_app]; rfl,
      box_at,ih]
    simp only [List.mem_cons]
    by_cases e : x = a
    · subst a
      rw [on,identity_apply,ite_eq_left (Or.inl rfl)]
      split
      · exact sup_idem _
      exact sup_eq_left.mpr (embed_bot_le _)
    rw [off _ _ x.property (fun d => e (Subtype.ext d)),bot_apply,
      sup_eq_right.mpr (embed_bot_le _)]
    simp only [or_iff_right e]

theorem finite_uniform [Finite {x // D x}] :
    (∃ s, Certified D s) ↔ ∃ t, Certified D (value t) := by
  classical
  refine ⟨fun h => ?_,fun ⟨t,e⟩ => ⟨_,e⟩⟩
  let _ := Fintype.ofFinite {x // D x}
  choose p on off using fun x : {x // D x} => exists_iff_finite_selectors.mp h x.val x.property
  refine ⟨tabulate p p Finset.univ.toList,certified_iff.mpr fun x hx => ?_⟩
  have u := tabulate_at p p on off ⟨x,hx⟩ Finset.univ.toList
  rw [ite_eq_left (by simp)] at u
  rw [show app _ x = _ from u]
  exact ⟨on _,off ⟨x,hx⟩⟩

/-- Apply the existing check for a nonzero map below identity after
both arguments have arrived. -/
def normalize (t : Term) := (Term.b ▹ MaskStream.check) ◆ t

private theorem normalize_at (t : Term) (x y : Completion) :
    app (app (value (normalize t)) x) y =
      app (value MaskStream.check) (app (app (value t) x) y) := by
  rw [normalize,value_comp,value_app,comp_apply]
  exact comp_apply ..

theorem normalize_certified {t : Term} (h : Detects D (value t))
    (b : ∀ x, D x → app (app (value t) x) x ≤ I) :
    Certified D (value (normalize t)) := by
  refine certified_iff.mpr fun x i => ⟨?_,fun y j n => ?_⟩
  · rw [normalize_at,MaskStream.check_pos (b x i) (fun e => (h _ _ i i).mp e rfl)]
  rw [normalize_at,(h _ _ i j).mpr n.symm,MaskStream.check_neg]

end Hstar.Observation.Completion.Diagonal
