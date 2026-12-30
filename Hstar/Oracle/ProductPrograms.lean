module

public import Hstar.Oracle.EnumeratedProjection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Data presentations for a point and a product

The two calls of the enumerators keep the arguments independent. The
equality test on pairs uses each of the two component tests once.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
open Generation Reflection ClosedLambda
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)

variable {α β : Type} {M : Completion → Prop}

structure Inside (A : DataPrograms α) (M : Completion → Prop) : Prop where
  enum : M A.enum
  test : M A.test

variable {A : DataPrograms α} {D : DataPrograms β}

theorem Inside.project (h : A.Inside M) (m : ClosedPrograms M) : M A.project :=
  A.project_mem m h.enum h.test

def one (x : Completion) : DataPrograms Unit where
  point _ := x
  enum := app box x
  test := app K (app K I)
  enumerate p := by
    rw [box_at]
    exact le_antisymm (le_iSup_of_le () le_rfl) (iSup_le fun _ => le_rfl)
  same _ := by rw [k_apply,k_apply]
  diff i j ne := (ne (Subsingleton.elim i j)).elim

theorem one_mem (m : ClosedPrograms M) {x : Completion} (mx : M x) : (one x).Inside M :=
  ⟨m.ap m.boxed mx, m.ap (m.finite _) (m.ap (m.finite _) (m.finite _))⟩

def pairEnum (e d : Completion) := comp e (comp (app B d) Horn.curryConsumer)

theorem pairEnum_at (e d p : Completion) :
    app (pairEnum e d) p = app e (comp d (app Horn.curryConsumer p)) := by
  rw [pairEnum,comp_apply,comp_apply]
  rfl

theorem curry_mem (m : ClosedPrograms M) : M Horn.curryConsumer :=
  m.ap (m.ap (m.finite _) (m.compose (m.finite _) (m.finite _))) (m.finite _)

theorem pairEnum_mem (m : ClosedPrograms M) {e d : Completion} (he : M e) (hd : M d) :
    M (pairEnum e d) := m.compose he (m.compose (m.ap (m.finite _) hd) (curry_mem m))

def pairTestBody : Expr (Fin 4) :=
  let l := Expr.const (α := Fin 4) Term.k
  let r := Expr.const (α := Fin 4) (.app .k .identity)
  v3 ⋆ (v1 ⋆ l) ⋆ (v0 ⋆ l) ⋆ (v2 ⋆ (v1 ⋆ r) ⋆ (v0 ⋆ r))

def pairTest := embed (lam4 pairTestBody)

theorem pairTest_at (a b x y u v : Completion) :
    app (app (app (app pairTest a) b) (pair x y)) (pair u v) =
      app (app (app a x) u) (app (app b y) v) := by
  unfold pairTest pair
  approximate_completion
  rw [lam4_apply]
  unfold pairTestBody
  simp only [Algebra.eval]
  change Behavior.app
    (Behavior.app (Behavior.app _ (Behavior.app (Algebra.pair _ _) _))
      (Behavior.app (Algebra.pair _ _) _))
    (Behavior.app (Behavior.app _ (Behavior.app (Algebra.pair _ _) Behavior.falseSelector))
      (Behavior.app (Algebra.pair _ _) Behavior.falseSelector)) = _
  rw [Behavior.pair_k_apply, Behavior.pair_k_apply, Behavior.pair_false_apply,
    Behavior.pair_false_apply]
  rfl

def prod (A : DataPrograms α) (D : DataPrograms β) : DataPrograms (α × β) where
  point i := pair (A.point i.1) (D.point i.2)
  enum := pairEnum A.enum D.enum
  test := app (app pairTest A.test) D.test
  enumerate p := by
    rw [pairEnum_at,A.enumerate]
    simp only [comp_apply,D.enumerate,Horn.curry_at]
    apply le_antisymm
    · exact iSup_le fun i => iSup_le fun j => le_iSup_of_le (i,j) le_rfl
    exact iSup_le fun i => le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)
  same i := by rw [pairTest_at,A.same,D.same,identity_apply]
  diff i j h := by
    rw [pairTest_at]
    by_cases e : i.1 = j.1
    · rw [e,A.same,D.diff _ _ (fun k => h (Prod.ext e k)),identity_apply]
    rw [A.diff _ _ e,bot_apply]

theorem Inside.prod (ha : A.Inside M) (hb : D.Inside M) (m : ClosedPrograms M) :
    (A.prod D).Inside M :=
  ⟨pairEnum_mem m ha.enum hb.enum,m.ap (m.ap (m.finite _) ha.test) hb.test⟩

end Hstar.Observation.Completion.DataPrograms
