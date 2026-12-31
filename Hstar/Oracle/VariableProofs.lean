module

public import Hstar.Oracle.VariableInterpretation

/-! # Proof erasure, equality reflection and conversion for variable interpretations -/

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

theorem reflect (i : q.Forms g a) (k : q.Equal g a w w)
    (l : q.Valid g (.equal a v w)) : q.Equal g a v w := by
  intro e f h
  have r := i.ctx.left h
  exact (i.fiber r).trans (l e r) (k e f h)

theorem witness (i : Partial (q.relates g)) (k : q.Valid g p) :
    q.Equal g (.prf p) .star .star := fun e _ r => k e (i.left r)

theorem forget (i : q.Equal g (.prf p) v v) : q.Valid g p := fun e r => i e e r

theorem erase (i : q.Equal g (.prf p) v v) (w : X) :
    q.Equal g (.prf p) v w := fun e f r => i e f r

theorem cast (i : Partial (q.relates g)) (k : q.Equal g a v w) (l : q.Conv g a c) :
    q.Equal g c v w := fun e f h => (l e (i.left h) ..).mp (k e f h)

include m

theorem decode (i : q.Equal g codes v w) : q.Conv g (.el v) (.el w) := by
  intro e r x y
  rw [atType,atType,(q.codes_at m ..).mp (i e e r)]

theorem code_pull (g : Telescope) (t : X) : q.Conv g (codes.sub t) codes := by
  intro e _ x y
  rw [atType,q.codes_at m,q.codes_at m]

theorem el_pull (g : Telescope) (t v : X) :
    q.Conv g ((SortExpr.el v).sub t) (.el (v.sub t)) := by
  intro e _ x y
  rw [atType,atType,atType,term,m.dot]

theorem specialize (i : q.Valid g (.all a p)) (k : q.Equal g a v v) :
    q.Valid g (.sub p v.graph) := by
  intro e h
  have z := i e h
  rw [holds] at z
  rw [holds,DependentSyntax.Expr.graph,term,m.push_at,term,m.identity]
  exact z _ (k e e h)

theorem pi_pull (g : Telescope) (a c : SortExpr) (t : X) :
    q.Conv g ((SortExpr.pi a c).sub t) (.pi (a.sub t) (c.sub t.lift)) := by
  intro e _ x y
  simp only [atType,DependentSyntax.Expr.lift,term,m.push_at,m.dot,m.couple_first,m.couple_second]

theorem sigma_pull (g : Telescope) (a c : SortExpr) (t : X) :
    q.Conv g ((SortExpr.sigma a c).sub t) (.sigma (a.sub t) (c.sub t.lift)) := by
  intro e _ x y
  simp only [atType,DependentSyntax.Expr.lift,term,m.push_at,m.dot,m.couple_first,m.couple_second]

theorem generalize (i : q.Valid (a :: g) p) : q.Valid g (.all a p) := by
  intro e r
  rw [holds]
  exact fun _ k => i _ ((q.pair_at m ..).mpr ⟨r,k⟩)

theorem arr_pull (g : Telescope) (a c : SortExpr) (t : X) :
    q.Conv g ((a.arr c).sub t) ((a.sub t).arr (c.sub t)) := by
  intro e _ x y
  simp only [SortExpr.arr,atType,term,m.couple_second]

theorem arr_conv {l : SortExpr} (a : SortExpr) (i : q.Conv g c l) :
    q.Conv g (a.arr c) (a.arr l) := by
  intro e r x y
  simp only [SortExpr.arr,atType,term,m.couple_second,i e r]

theorem cancel (g : Telescope) (c : SortExpr) (v : X) :
    q.Conv g ((c.sub .drop).inst v) c := by
  intro e _ x y
  rw [q.inst_at m,atType,term,m.couple_second]

end Catalog
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
