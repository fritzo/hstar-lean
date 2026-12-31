module

public import Hstar.Oracle.VariableInterpretation

/-! # Extensional term equality with arbitrary interpretations for codes -/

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
variable {t : X}

include m

theorem mapsSub (i : q.Maps g h v) (k : q.Maps h l w) : q.Maps g l (w.sub v) := by
  intro e f r
  rw [term,m.dot,m.dot]
  exact k _ _ (i e f r)

theorem substitute (i : q.Equal h a v w) (k : q.Maps g h z) :
    q.Equal g (a.sub z) (v.sub z) (w.sub z) := by
  intro e f r
  rw [atType,term,term,m.dot,m.dot]
  exact i _ _ (k _ _ r)

theorem apply (i : q.Equal g (.pi a c) t v) (k : q.Equal g a w z) :
    q.Equal g (c.inst w) (.app t w) (.app v z) := by
  intro e f r
  rw [q.inst_at m,term,term,m.sub,m.sub]
  have p := i e f r
  rw [atType] at p
  exact p _ _ (k e f r)

theorem pair (i : q.Equal g a t v) (k : q.Equal g (c.inst t) w z) :
    q.Equal g (.sigma a c) (.pair t w) (.pair v z) := by
  intro e f r
  have p := k _ _ r
  rw [q.inst_at m] at p
  rw [atType,term,term,m.push_at,m.push_at,m.couple_first,m.couple_first,
    m.couple_second,m.couple_second]
  exact ⟨i e f r,p⟩

theorem fst (i : q.Equal g (.sigma a c) t v) : q.Equal g a t.fst v.fst := by
  intro e f r
  rw [term,term,m.dot,m.dot]
  have p := i e f r
  rw [atType] at p
  exact p.1

theorem snd (i : q.Equal g (.sigma a c) t v) : q.Equal g (c.inst t.fst) t.snd v.snd := by
  intro e f r
  rw [q.inst_at m,term,term,term,m.dot,m.dot,m.dot]
  have p := i e f r
  rw [atType] at p
  exact p.2

theorem mapsLift (i : q.Maps g h v) (a : SortExpr) : q.Maps (a.sub v :: g) (a :: h) v.lift := by
  intro e f r
  rw [relates] at r
  simp only [DependentSyntax.Expr.lift,term,m.dot,m.push_at,q.pair_at m]
  exact ⟨i _ _ r.1,r.2⟩

theorem graph (k : q.Equal g a v v) : q.Maps g (a :: g) v.graph := by
  intro e f r
  simp only [DependentSyntax.Expr.graph,term,m.push_at,m.identity,q.pair_at m]
  exact ⟨r,k _ _ r⟩

theorem lambda (i : q.Equal (a :: g) c v w) : q.Equal g (.pi a c) (.lam v) (.lam w) := by
  intro e f r
  rw [atType]
  intro x y h
  rw [term,term,m.beta,m.beta ]
  exact i _ _ ((q.pair_at m ..).mpr ⟨r,h⟩)

theorem beta (i : q.Equal (a :: g) c v v) (k : q.Equal g a w w) :
    q.Equal g (c.inst w) (.app (.lam v) w) (v.sub w.graph) := by
  intro e f r
  rw [q.inst_at m]
  simp only [term,m.sub,m.beta,DependentSyntax.Expr.graph,m.dot,m.push_at,m.identity]
  exact i _ _ ((q.pair_at m ..).mpr ⟨r,k e f r⟩)

theorem eta (i : q.Equal g (.pi a c) v v) : q.Equal g (.pi a c) v (.lam v.call) := by
  intro e f r
  have k := i e f r
  rw [atType] at k ⊢
  intro x y l
  simp only [DependentSyntax.Expr.call,term,m.beta,m.sub,m.dot,m.couple_first,m.couple_second]
  exact k x y l

theorem funext (i : q.Equal (a :: g) c v.call w.call) : q.Equal g (.pi a c) v w := by
  intro e f r
  rw [atType]
  intro x y h
  have k := i _ _ ((q.pair_at m ..).mpr ⟨r,h⟩)
  simp only [DependentSyntax.Expr.call,term,m.sub,m.dot,m.couple_first,m.couple_second] at k
  exact k

theorem pairEta (i : q.Equal g (.sigma a c) v v) :
    q.Equal g (.sigma a c) v (.pair v.fst v.snd) := by
  intro e f r
  have k := i e f r
  simp only [atType,term,m.push_at,m.dot,m.couple_first,m.couple_second] at k ⊢
  exact k

theorem transport (i : q.Forms (a :: g) c) (k : q.Equal g a v w)
    (j : q.Equal g (c.inst v) t z) : q.Equal g (c.inst w) t z := by
  intro e f r
  have p := i.ctx.left ((q.pair_at m ..).mpr ⟨r,k e f r⟩)
  have u := ((q.pair_at m ..).mp p).1
  exact (q.inst_at m ..).mpr (i.move ((q.pair_at m ..).mpr ⟨u,k _ _ u⟩)
    ((q.inst_at m ..).mp (j _ _ r)))

end Catalog
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
