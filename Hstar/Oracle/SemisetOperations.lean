module

public import Hstar.Oracle.SemisetClosure

/-! # Application, evaluation and comparison of saturated syntax semisets -/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat Quoting ClosedLambda
open Completion (embed)
open OTerm (compTerm)

/-- Run a binary consumer on one spelling from each input. -/
def binary (op x y : OTerm) : OTerm :=
  .app x (compTerm y op)

private theorem comp_apply (f g x : OTerm) :
    sem (.app (compTerm f g) x) = sem (.app f (.app g x)) :=
  OTerm.osem_comp_apply _ _ _

theorem binary_spec {x y : OTerm} {a b : Behavior} (hx : sem x = name a) (hy : sem y = name b)
    {op : OTerm} {z : Completion}
    (h : ∀ t u, Algebra.denote t = a → Algebra.denote u = b →
      sem (.app (.app op (.const (quote t))) (.const (quote u))) = z) :
    sem (binary op x y) = z := by
  refine consume_name hx fun t ht => ?_
  rw [comp_apply]
  exact consume_name hy fun u hu => h t u ht hu

/-- After constructing one application tree, include every equivalent spelling. -/
def applyRow : OTerm :=
  compTerm (.app (.const (Algebra.denote .b)) expand) (.const QAPP)

def qapp (f x : OTerm) : OTerm := binary applyRow f x

theorem applyRow_spec (t u : Term) :
    sem (.app (.app applyRow (.const (quote t))) (.const (quote u))) =
      name (app (Algebra.denote t) (Algebra.denote u)) := by
  have he : sem (.app (.app applyRow (.const (quote t))) (.const (quote u))) =
      sem (.app expand (.const (quote (.app t u)))) := by
    apply OTerm.osem_eq_of_forall_interp
    intro o
    change app (app (Algebra.comp (app (Algebra.denote .b) (OTerm.interp o expand)) QAPP)
      (quote t)) (quote u) = _
    rw [Behavior.comp_apply]
    change app (Algebra.comp (OTerm.interp o expand) (app QAPP (quote t))) (quote u) = _
    rw [Behavior.comp_apply, QAPP_quote]
    rfl
  exact he.trans (expand_name _)

theorem qapp_spec {f x : OTerm} {a b : Behavior} (hf : sem f = name a) (hx : sem x = name b) :
    sem (qapp f x) = name (app a b) := by
  refine binary_spec hf hx fun t u ht hu => ?_
  subst a b
  exact applyRow_spec t u

def eval (x : OTerm) : OTerm := .app x (.const EVAL)

theorem eval_spec {x : OTerm} {a : Behavior} (hx : sem x = name a) : sem (eval x) = embed a := by
  rw [eval, sem_app, hx, show sem (.const EVAL) = _ from OTerm.osem_const EVAL, eval_name]

/-- The right spelling denotes a program expecting the oracle. -/
def compareCode (x y : OTerm) : OTerm := binary .oracle x y

theorem compareCode_spec {x y : OTerm} {a b : Behavior} (hx : sem x = name a) (hy : sem y = name b) :
    sem (compareCode x y) = QLess.verdict (embed a ≤ sem (QLess.prog b)) := by
  refine binary_spec hx hy fun t u ht hu => ?_
  subst a b
  exact QLess.QLESS_eq t u

/-- A free spelling always suffices to obtain the extensional name. -/
def seed (t : Term) : OTerm := .app expand (.const (quote t))

theorem seed_spec (t : Term) : sem (seed t) = name (Algebra.denote t) := expand_name t

theorem qapp_seed (t u : Term) : sem (qapp (seed t) (seed u)) = sem (seed (.app t u)) :=
  (qapp_spec (seed_spec t) (seed_spec u)).trans (seed_spec (.app t u)).symm

theorem qapp_identity {x : OTerm} {a : Behavior} (hx : sem x = name a) :
    sem (qapp (seed .identity) x) = sem x := by
  rw [qapp_spec (seed_spec _) hx, Plotkin.id_app, hx]

theorem qapp_comp {f g x : OTerm} {a b c : Behavior}
    (hf : sem f = name a) (hg : sem g = name b) (hx : sem x = name c) :
    sem (qapp (qapp (qapp (seed .b) f) g) x) = sem (qapp f (qapp g x)) := by
  rw [qapp_spec (qapp_spec (qapp_spec (seed_spec _) hf) hg) hx, qapp_spec hf (qapp_spec hg hx)]
  exact congrArg name (Behavior.comp_apply a b c)

end Hstar.Semiset
