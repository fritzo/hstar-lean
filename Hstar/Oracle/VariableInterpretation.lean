module

public import Hstar.Oracle.DependentProgram
public import Hstar.Oracle.ParametricAlgebra

/-! # A second semantics in which arbitrary relations can stand for type codes

Programs and the denotation of the self code are fixed. Other indices may
carry any partial equivalence, independently of observer definability.
-/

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

structure Catalog (o : Ops A) where
  fiber : A → A → A → Prop
  partialEq : ∀ r, Partial (fiber r)
  self : ∀ x y, fiber (o.const Observer.universeKey) x y ↔ x = y

namespace Catalog
variable (q : Catalog o)

mutual
def atType (q : Catalog o) : SortExpr → A → A → A → Prop
  | .unit, _, x, y => x = o.const I ∧ x = y
  | .el v, e, x, y => q.fiber (o.post (term v) e) x y
  | .pi a c, e, x, y =>
    ∀ i j, q.atType a e i j → q.atType c (couple o i e) (o.ap x i) (o.ap y j)
  | .sigma a c, e, x, y =>
    q.atType a e (o.post first x) (o.post first y) ∧
    q.atType c (couple o (o.post first x) e) (o.post second x) (o.post second y)
  | .sub a v, e, x, y => q.atType a (o.post (term v) e) x y
  | .prf p, e, _, _ => q.holds p e
def holds (q : Catalog o) : Proposition → A → Prop
  | .equal a v w, e => q.atType a e (o.post (term v) e) (o.post (term w) e)
  | .all a p, e => ∀ x, q.atType a e x x → q.holds p (couple o x e)
  | .sub p v, e => q.holds p (o.post (term v) e)
end

def relates (q : Catalog o) : Telescope → A → A → Prop
  | [], _, _ => True
  | a :: g, e, f =>
    q.relates g (o.post second e) (o.post second f) ∧
    q.atType a (o.post second e) (o.post first e) (o.post first f)

structure Forms (g : Telescope) (a : SortExpr) : Prop where
  ctx : Partial (q.relates g)
  fiber : ∀ {e}, q.relates g e e → Partial (q.atType a e)
  move : ∀ {e f x y}, q.relates g e f → q.atType a e x y → q.atType a f x y

def Respects (g : Telescope) (p : Proposition) :=
  ∀ {e f}, q.relates g e f → q.holds p e → q.holds p f

def Valid (g : Telescope) (p : Proposition) := ∀ e, q.relates g e e → q.holds p e

def Maps (g h : Telescope) (v : X) :=
  ∀ e f, q.relates g e f → q.relates h (o.post (term v) e) (o.post (term v) f)

def Equal (g : Telescope) (a : SortExpr) (v w : X) :=
  ∀ e f, q.relates g e f → q.atType a e (o.post (term v) e) (o.post (term w) f)

def Conv (g : Telescope) (a c : SortExpr) :=
  ∀ e, q.relates g e e → ∀ x y, q.atType a e x y ↔ q.atType c e x y

def Satisfies : Judgment → Prop
  | .context g => Partial (q.relates g)
  | .forms g a => q.Forms g a
  | .states g p => q.Respects g p
  | .maps g h t => q.Maps g h t
  | .conv g a c => q.Conv g a c
  | .eq g a t v => q.Equal g a t v
  | .proves g p => q.Valid g p

variable (m : Actions o)

include m in
theorem codes_at (e x y : A) : q.atType codes e x y ↔ x = y := by
  rw [codes,atType,term,m.const,q.self]

include m in
theorem pair_at (g : Telescope) (a : SortExpr) (x y e f : A) :
    q.relates (a :: g) (couple o x e) (couple o y f) ↔
      q.relates g e f ∧ q.atType a e x y := by
  rw [relates,m.couple_first,m.couple_first,m.couple_second,m.couple_second]

include m in
theorem inst_at (a : SortExpr) (v : X) (e x y : A) :
    q.atType (a.inst v) e x y ↔ q.atType a (couple o (o.post (term v) e) e) x y := by
  rw [SortExpr.inst,atType,DependentSyntax.Expr.graph,term,m.push_at,term,m.identity]

end Catalog
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
