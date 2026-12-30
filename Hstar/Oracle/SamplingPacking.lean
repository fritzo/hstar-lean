module

public import Hstar.Oracle.SamplingSubstitution
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Pointwise substitution is equivalent to postcomposition and join
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

/-- Two separate compatibility laws for the same projection. -/
def Post (r : Completion) :=
  ∀ h f, app r (comp h (app r f)) = app r (comp h f)

def Union (r : Completion) :=
  ∀ f g, app r (f ⊔ app r g) = app r (f ⊔ g)

namespace Packing
local notation "pairOp" => embed (Algebra.denote Term.pair)

def first := app (app C pairOp) BOT
def second := app pairOp BOT
def use := app (app S (app box K)) (app box (app K I))

theorem unpack (x y : Completion) :
    app use (app first x ⊔ app second y) = app x y := by
  have hd (a b : Completion) : app (pair a b) K = a :=
    (box_at K _).symm.trans (Shallow.Basis.hd_pair a b)
  have tl (a b : Completion) : app (pair a b) (app K I) = b :=
    (box_at _ _).symm.trans (Shallow.Basis.tl_pair a b)
  rw [use,subs_apply,box_at,box_at,first,tran_apply]
  change app (app (pair x BOT ⊔ pair BOT y) K) (app (pair x BOT ⊔ pair BOT y) (app K I)) = _
  rw [sup_app,hd,hd,sup_eq_left.mpr (embed_bot_le _),sup_app,tl,tl,
    sup_eq_right.mpr (embed_bot_le _)]

theorem point (p q : Completion) :
    app (app S p) q = comp use (comp first p ⊔ comp second q) := by
  apply ext_app
  intro x
  rw [subs_apply,comp_apply,sup_app,comp_apply,comp_apply,unpack]

end Packing

variable {r f g : Completion}

theorem Post.respects (p : Post r) (e : app r f = app r g) (u : Completion) :
    app r (comp u f) = app r (comp u g) := by rw [← p u f,e,p]

theorem Union.respects (j : Union r) (e : app r f = app r g) (u : Completion) :
    app r (u ⊔ f) = app r (u ⊔ g) := by rw [← j u f,e,j]

theorem substitution_of (p : Post r) (j : Union r) : Substitution r := by
  intro t x
  rw [Packing.point,Packing.point]
  exact p.respects (j.respects (p Packing.second x) _) _

theorem post_join (r : Completion) : Substitution r ↔ Post r ∧ Union r :=
  ⟨fun h => ⟨h.post,h.join⟩,fun h => substitution_of h.1 h.2⟩

end Samples

end Hstar.Observation.Completion
