module

public import Hstar.Oracle.LayerInduction
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder

/-! # Constructor induction as one guarded comparison
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "L" => embed (Algebra.denote Term.inl)

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "DIV" => embed Behavior.div

namespace Shape

/-- Join the values in recursive fields and ignore all labels. -/
def gather : Shape → Term
  | .atom _ => .bottom
  | .slot => .identity
  | .either a b => DataTerms.cases a.gather b.gather
  | .both a b => Term.j ▹ (a.gather ◆ Reflection.Formal.first) ▹
      (b.gather ◆ Reflection.Formal.second)

theorem gather_pair (a b : Shape) (x y : Completion) :
    app (value (both a b).gather) (pair x y) = app (value a.gather) x ⊔ app (value b.gather) y := by
  simp only [gather,value_app,value_comp,Reflection.Merge.value_first,Reflection.Merge.value_second,
    show value .j = embed (Algebra.denote Term.j) from rfl,j_apply,sup_app,comp_apply,hd_pair,tl_pair]

variable {a : Shape} {D : Set Completion} {x p : Completion}

theorem gather_zero (h : ∀ y ∈ D, app p y = BOT) (hx : x ∈ a.layer D) :
    app (value a.gather) (app (a.map p) x) = BOT := by
  induction a generalizing x with
  | atom => rw [gather,value_bot,bot_apply]
  | slot => rw [gather,show value .identity = I from rfl,map_slot,identity_apply]; exact h _ hx
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app _ (app L u)) = _
      rw [map_left,gather,cases_value,show L = Trees.leaf from rfl,Trees.cases_leaf]
      exact l m
    rw [map_right,gather,cases_value,DataPrograms.cases_right]
    exact r n
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both,gather_pair,l m,r n,sup_idem]

theorem gather_iff (hx : x ∈ a.layer D) :
    app (value a.gather) (app (a.map p) x) = BOT ↔ x ∈ a.layer {y ∈ D | app p y = BOT} := by
  refine ⟨?_,gather_zero (fun _ m => m.2)⟩
  intro z
  induction a generalizing x with
  | atom => exact hx
  | slot =>
    rw [gather,show value .identity = I from rfl,map_slot,identity_apply] at z
    exact ⟨hx,z⟩
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app _ (app L u)) = _ at z
      rw [map_left,gather,cases_value,show L = Trees.leaf from rfl,Trees.cases_leaf] at z
      exact Or.inl ⟨_,l m z,rfl⟩
    rw [map_right,gather,cases_value,DataPrograms.cases_right] at z
    exact Or.inr ⟨_,r n z,rfl⟩
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both,gather_pair] at z
    exact ⟨_,l m (le_antisymm (le_sup_left.trans z.le) (embed_bot_le _)),
      _,r n (le_antisymm (le_sup_right.trans z.le) (embed_bot_le _)),rfl⟩

def children (a : Shape) (dec : Term) := a.body dec (value a.gather)

namespace Checks
variable {f dec : Term} (h : a.Checks f dec)
include h

theorem children_strict : app (a.scan f) (app (a.children dec) BOT) = BOT := by
  rw [scan_iff]
  intro x hx
  have g := generated a.regular.mono (value f)
  obtain ⟨y,n,rfl⟩ := (g.unfold a.regular).ge hx
  rw [children,body_at,(check_iff ..).mp h _ n]
  exact gather_zero (fun _ _ => bot_apply _) n

theorem induction :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) (comp DIV (app (a.children dec) p)) ↔
      app (a.scan f) p = BOT := h.hereditary h.children_strict

/-- The comparison says exactly that the zero set on data is closed
under all constructors, including the nullary ones. -/
theorem closed :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) (comp DIV (app (a.children dec) p)) ↔
      let X := {y ∈ a.data f | app p y = BOT}
      app (value f) '' a.layer X ⊆ X := by
  rw [h.comparison]
  let X := {y ∈ a.data f | app p y = BOT}
  have g := generated a.regular.mono (value f)
  have law (x : Completion) (m : x ∈ a.layer (a.data f)) :
      app p (app (value f) x) ≤ app (comp DIV (app (a.children dec) p)) (app (value f) x) ↔
        (x ∈ a.layer X → app p (app (value f) x) = BOT) := by
    rw [comp_apply,Kernel.implies,children,body_at,(check_iff ..).mp h _ m,gather_iff m]
  dsimp only
  constructor
  · rintro t _ ⟨x,m,rfl⟩
    have v := a.regular.mono (show X ⊆ a.data f from fun _ u => u.1) m
    have u := g.closed ⟨_,v,rfl⟩
    exact ⟨u,(law x v).mp (t _ u) m⟩
  intro t y n
  obtain ⟨x,m,rfl⟩ := (g.unfold a.regular).ge n
  exact (law _ m).mpr fun u => (t ⟨_,u,rfl⟩).2

end Checks
end Shape

end Hstar.Observation.Completion.Generation.Layer
