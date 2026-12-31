module

public import Hstar.Oracle.VariableInterpretation

/-! # Formation is invariant under the choice of interpretations for codes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Catalog
variable {q : Catalog o} (m : Actions o)

theorem Forms.extend (k : q.Forms g a) : Partial (q.relates (a :: g)) := by
  constructor
  · intro x y i
    rw [relates] at i ⊢
    exact ⟨k.ctx.symm i.1,k.move i.1 ((k.fiber (k.ctx.left i.1)).symm i.2)⟩
  intro x y z i j
  rw [relates] at i j ⊢
  exact ⟨k.ctx.trans i.1 j.1,(k.fiber (k.ctx.left i.1)).trans i.2 (k.move (k.ctx.symm i.1) j.2)⟩

theorem unit (i : Partial (q.relates g)) : q.Forms g .unit := by
  refine ⟨i,?_,fun _ p => p⟩
  intro e _
  constructor
  · intro x y p; rw [atType] at p ⊢; exact ⟨p.2 ▸ p.1,p.2.symm⟩
  intro x y z p k; rw [atType] at p k ⊢; exact ⟨p.1,p.2.trans k.2⟩

theorem el (i : Partial (q.relates g))
    (k : ∀ e f, q.relates g e f → o.post (term v) e = o.post (term v) f) : q.Forms g (.el v) := by
  refine ⟨i,fun _ => q.partialEq _,?_⟩
  intro e f x y p z; rw [atType,← k e f p]; exact z

theorem reindex (i : q.Forms h a) (j : Partial (q.relates g)) (k : q.Maps g h v) :
    q.Forms g (a.sub v) := ⟨j,fun r => i.fiber (k _ _ r),fun r => i.move (k _ _ r)⟩

theorem proof (i : Partial (q.relates g)) (k : q.Respects g p) : q.Forms g (.prf p) := by
  refine ⟨i,fun _ => ⟨fun h => h,fun h _ => h⟩,fun r => k r⟩

theorem proposition (i : q.Forms g a) (k : q.Equal g a v v) (l : q.Equal g a w w) :
    q.Respects g (.equal a v w) := by
  intro e f r p
  have j := i.fiber (i.ctx.left r)
  exact i.move r (j.trans (j.symm (k _ _ r)) (j.trans p (l _ _ r)))

theorem symm (i : q.Forms g a) (k : q.Equal g a v w) : q.Equal g a w v :=
  fun e f r => i.move (i.ctx.symm r) ((i.fiber (i.ctx.right r)).symm (k f e (i.ctx.symm r)))

theorem trans (i : q.Forms g a) (k : q.Equal g a v w) (l : q.Equal g a w z) :
    q.Equal g a v z :=
  fun e f r => (i.fiber (i.ctx.left r)).trans (k e e (i.ctx.left r)) (l e f r)

include m

theorem pi (i : q.Forms g a) (k : q.Forms (a :: g) c) : q.Forms g (.pi a c) := by
  refine ⟨i.ctx,?_,?_⟩
  · intro e r
    constructor
    · intro f h p
      rw [atType] at p ⊢
      intro x y j
      have l := (i.fiber r).symm j
      have z := (q.pair_at m g a ..).mpr ⟨r,l⟩
      exact k.move z ((k.fiber (k.ctx.left z)).symm (p y x l))
    intro f h b p t
    rw [atType] at p t ⊢
    intro x y j
    have l := (i.fiber r).left j
    exact (k.fiber ((q.pair_at m ..).mpr ⟨r,l⟩)).trans (p x x l) (t x y j)
  intro e f x y r p
  rw [atType] at p ⊢
  intro l n j
  have t := i.move (i.ctx.symm r) j
  exact k.move ((q.pair_at m ..).mpr ⟨r,(i.fiber (i.ctx.left r)).left t⟩) (p l n t)

theorem sigma (i : q.Forms g a) (k : q.Forms (a :: g) c) : q.Forms g (.sigma a c) := by
  refine ⟨i.ctx,?_,?_⟩
  · intro e r
    constructor
    · intro x y p
      rw [atType] at p ⊢
      have z := (q.pair_at m g a ..).mpr ⟨r,p.1⟩
      exact ⟨(i.fiber r).symm p.1,k.move z ((k.fiber (k.ctx.left z)).symm p.2)⟩
    intro x y z p t
    rw [atType] at p t ⊢
    have l := (q.pair_at m g a ..).mpr ⟨r,p.1⟩
    exact ⟨(i.fiber r).trans p.1 t.1,(k.fiber (k.ctx.left l)).trans p.2 (k.move (k.ctx.symm l) t.2)⟩
  intro e f x y r p
  rw [atType] at p ⊢
  exact ⟨i.move r p.1,k.move ((q.pair_at m ..).mpr ⟨r,(i.fiber (i.ctx.left r)).left p.1⟩) p.2⟩

theorem forallProp (i : q.Forms g a) (k : q.Respects (a :: g) p) :
    q.Respects g (.all a p) := by
  intro e f r z
  rw [holds] at z ⊢
  intro x l
  have v := i.move (i.ctx.symm r) l
  exact k ((q.pair_at m ..).mpr ⟨r,v⟩) (z _ v)

end Catalog
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
