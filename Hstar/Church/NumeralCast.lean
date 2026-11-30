module

public import Hstar.Hereditary.Coverage
import Hstar.StrictPairCompleteness

/-!
# The raw Church numeral A cast

The requested code is (a → a') → a' → a, with r ∘ s ≤ I and
u → v = λf x. v (f (u x)). No outer V is inserted. The exact transport
equation and fixed-point soundness for every finite Church tree are proved.
Raw closure for arbitrary inputs is not assumed by these statements.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.ChurchNumeral

open Observation (Behavior)
open Observation.Behavior

def atom : Hereditary.TypeCode := .atom ()
def endo : Hereditary.TypeCode := .arrow atom atom
def typeCode : Hereditary.TypeCode := .arrow endo endo

def generator : Term := Hereditary.generator typeCode
def raw : Behavior := Hereditary.raw typeCode

theorem transport_apply (r s f h x : Behavior) :
    app (app (app (Hereditary.action typeCode r s).1 f) h) x =
      app r (app (app f (Algebra.comp s (Algebra.comp h r))) (app s x)) := by
  have hs : app (Hereditary.action endo r s).2 h = Algebra.comp s (Algebra.comp h r) := by
    apply ext
    intro z
    change app (app (Hereditary.action (.arrow atom atom) r s).2 h) z = _
    rw [Hereditary.action_section_apply]
    change app s (app h (app r z)) = app (Algebra.comp s (Algebra.comp h r)) z
    rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
  change app (app (app (Hereditary.action (.arrow endo endo) r s).1 f) h) x = _
  rw [Hereditary.action_retract_apply]
  change app (app (Hereditary.action (.arrow atom atom) r s).1
    (app f (app (Hereditary.action endo r s).2 h))) x = _
  rw [Hereditary.action_retract_apply]
  change app r (app (app f (app (Hereditary.action endo r s).2 h)) (app s x)) = _
  rw [hs]

theorem raw_head_le_iff (f z : Behavior) (xs : List Behavior) :
    applyList (app raw f) xs ≤ z ↔ ∀ r s, Algebra.Admissible r s →
      applyList (app (Hereditary.action typeCode r s).1 f) xs ≤ z :=
  Hereditary.raw_head_le_iff typeCode f z xs

/-- Finite Church bodies, with joins permitted below successor nodes. -/
inductive Tree where
  | zero
  | succ : Tree → Tree
  | join : Tree → Tree → Tree
  | bot
  | top
  deriving Repr, DecidableEq

namespace Tree

def body : Tree → LambdaKappa 2
  | .zero => .var 0
  | .succ t => .app (.var 1) t.body
  | .join a b => .join a.body b.body
  | .bot => .bot
  | .top => .top

def term (t : Tree) : LambdaKappa 0 := .lam (.lam t.body)
def compile (t : Tree) : Term := t.term.compile

def envTypes : Fin 2 → Hereditary.TypeCode := Fin.cases atom (Fin.cases endo Fin.elim0)

theorem body_typed (t : Tree) : t.body.HasType envTypes atom := by
  induction t with
  | zero => exact .var envTypes 0
  | succ t ih => exact .app (.var envTypes 1) ih
  | join a b ha hb => exact .join ha hb
  | bot => exact .bot envTypes atom
  | top => exact .top envTypes atom

theorem term_typed (t : Tree) : t.term.HasType Fin.elim0 typeCode :=
  .lam (.lam t.body_typed)

theorem term_apply (t : Tree) (h x : Behavior) :
    app (app (t.term.denote Fin.elim0) h) x =
      t.body.denote (Fin.cases x (Fin.cases h Fin.elim0)) := by
  rw [term, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]

theorem raw_fixes (t : Tree) : app raw (t.term.denote Fin.elim0) = t.term.denote Fin.elim0 :=
  Hereditary.raw_fixes_typed t.term_typed

theorem raw_fixes_compiled (t : Tree) :
    app raw (Algebra.denote t.compile) = Algebra.denote t.compile := by
  rw [compile, LambdaKappa.denote_compile]
  exact t.raw_fixes

end Tree

def numeral : Nat → Tree
  | 0 => .zero
  | n + 1 => .succ (numeral n)

theorem raw_fixes_numeral (n : Nat) :
    app raw (Algebra.denote (numeral n).compile) = Algebra.denote (numeral n).compile :=
  (numeral n).raw_fixes_compiled

/-- The usual Church successor, as a finite closed combinatory term. -/
def successor : Term := Expr.closeFin
  ((.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

theorem successor_apply (n h x : Behavior) :
    app (app (app (Algebra.denote successor) n) h) x = app h (app (app n h) x) := by
  simp only [successor, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

def approximantTree : Nat → Tree
  | 0 => .bot
  | n + 1 => .succ (approximantTree n)

theorem partial_unfold (n : Nat) :
    unfold (Algebra.denote successor) n = (approximantTree n).term.denote Fin.elim0 := by
  induction n with
  | zero =>
    apply ext
    intro h
    apply ext
    intro x
    rw [Tree.term_apply]
    change app (app (⊥ : Behavior) h) x = Algebra.denote .bottom
    rw [bot_apply, bot_apply, denote_bottom]
  | succ n ih =>
    change app (Algebra.denote successor) (unfold (Algebra.denote successor) n) = _
    rw [ih]
    apply ext
    intro h
    apply ext
    intro x
    rw [successor_apply, Tree.term_apply, Tree.term_apply]
    rfl

def omega : Behavior := fixed (Algebra.denote successor)
def omegaTerm : Term := .app .leastFixedPoint successor

theorem omega_denote : (Algebra.denote omegaTerm : Behavior) = omega := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote successor) = fixed _
  exact leastFixedPoint_apply _

theorem omega_typedCover : Hereditary.TypedCover typeCode omega := by
  apply Hereditary.typedCover_fixed
  intro n
  rw [partial_unfold]
  exact Hereditary.typedCover_typed (approximantTree n).term_typed

theorem raw_fixes_omega : app raw omega = omega := Hereditary.raw_fixes_of_typedCover omega_typedCover

theorem omega_unfold_apply (h x : Behavior) : app (app omega h) x = app h (app (app omega h) x) := by
  have he := congrArg (fun v => app (app v h) x) (fixed_unfold (Algebra.denote successor))
  simpa only [omega, successor_apply] using he

theorem omega_ne_bot : omega ≠ ⊥ := by
  intro hb
  have h := unfold_le_fixed (Algebra.denote successor) 1
  have hp := app_mono (app_mono h (le_refl (⊤ : Behavior))) (le_refl (⊥ : Behavior))
  change app (app (app (Algebra.denote successor) ⊥) ⊤) ⊥ ≤ app (app omega ⊤) ⊥ at hp
  rw [successor_apply, top_apply, hb, bot_apply, bot_apply] at hp
  exact Observation.Behavior.bot_ne_top (_root_.bot_le.antisymm hp)

/-- An ill-typed value application is rejected by an explicit pair witness. -/
def diagonal : LambdaKappa 0 := .lam (.lam (.app (.var 0) (.var 0)))

theorem diagonal_apply (h x : Behavior) :
    app (app (diagonal.denote Fin.elim0) h) x = app x x := by
  simp only [diagonal, LambdaKappa.denote_lam_apply]
  rfl

theorem diagonal_transport_top :
    app (Hereditary.action typeCode push pull).1 (diagonal.denote Fin.elim0) = ⊤ := by
  apply ext
  intro h
  apply ext
  intro x
  rw [transport_apply, diagonal_apply, top_apply, top_apply]
  have hn : app pull x ≠ ⊥ := by
    intro hz
    have ht := pull_top x
    rw [hz, bot_apply] at ht
    exact Observation.Behavior.bot_ne_top ht
  have hd := div_eq_top_of_ne_bot hn
  have hp (y : Behavior) : app (app pull x) y = x ⊔ app div y := by
    rw [pull_apply, sup_app, k_apply]
  rw [hp, hd, sup_top_eq, push_apply, top_apply]

theorem raw_diagonal_top : app raw (diagonal.denote Fin.elim0) = ⊤ := by
  apply _root_.le_top.antisymm
  have h := Hereditary.transport_le_raw typeCode push_pull_generated.admissible
    (diagonal.denote Fin.elim0)
  rwa [diagonal_transport_top] at h

end Hstar.ChurchNumeral
