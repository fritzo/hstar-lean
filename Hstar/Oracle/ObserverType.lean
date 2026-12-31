module

public import Hstar.A.CompletedPairs
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Types as Scott closures on observers

The closure of a program gives its greatest extension off the domain.
Two evaluations at bottom and identity suffice to read the type back.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)

def restrict (c p : Completion) := J ⋅ p ◆ C ⋅ B ⋅ c

theorem at_arg (c p f : Completion) : restrict c p ⋅ f = p ⊔ f ◆ c := by
  rw [restrict,comp_apply,j_apply,tran_apply]
  rfl

theorem at_point (c p f x : Completion) :
    restrict c p ⋅ f ⋅ x = p ⋅ x ⊔ f ⋅ (c ⋅ x) := by
  rw [at_arg,sup_app,comp_apply]

structure Code (r : Completion) : Prop where
  closed : V ⋅ r = r
  binary : D ◆ r ⋅ BOT = r ⋅ BOT
  shape : restrict (r ⋅ I) (r ⋅ BOT) = r

def Has (r x : Completion) := r ⋅ BOT ⋅ x = BOT ∧ r ⋅ I ⋅ x = x

theorem Code.eval (a : Code r) (f x : Completion) :
    r ⋅ f ⋅ x = r ⋅ BOT ⋅ x ⊔ f ⋅ (r ⋅ I ⋅ x) := by
  nth_rw 1 [← a.shape]
  exact at_point ..

theorem Has.eval (a : Code r) (k : Has r x) (f : Completion) : r ⋅ f ⋅ x = f ⋅ x := by
  rw [a.eval,k.1,k.2,sup_eq_right.mpr (embed_bot_le _)]

theorem Code.project (a : Code r) (h : r ⋅ BOT ⋅ x = BOT) : Has r (r ⋅ I ⋅ x) := by
  have e (f : Completion) : r ⋅ f ⋅ (r ⋅ I ⋅ x) = r ⋅ f ⋅ x := by
    have v := a.eval (r ⋅ f) x
    rw [idempotent a.closed,h,sup_eq_right.mpr (embed_bot_le _)] at v
    exact v.symm
  exact ⟨(e BOT).trans h,e I⟩

theorem Code.upper (a : Code r) (f g : Completion) :
    f ≤ r ⋅ g ↔ ∀ x, Has r x → f ⋅ x ≤ g ⋅ x := by
  refine ⟨fun h x k => (app_mono h le_rfl).trans_eq (k.eval a g),?_⟩
  intro h
  apply le_of_app_le
  intro x
  rw [a.eval]
  by_cases z : r ⋅ BOT ⋅ x = BOT
  · have i := app_mono (extensive a.closed I) (le_refl x)
    rw [identity_apply] at i
    exact ((app_mono le_rfl i).trans (h _ (a.project z))).trans le_sup_right
  have k := congrArg (fun p => p ⋅ x) a.binary
  rw [comp_apply,(Reflection.Complement.div_top _).mpr z] at k
  exact ((le_embed_top _).trans_eq k).trans le_sup_left

theorem Code.order (a : Code r) (f g : Completion) :
    r ⋅ f ≤ r ⋅ g ↔ ∀ x, Has r x → f ⋅ x ≤ g ⋅ x := by
  rw [a.upper]
  exact ⟨fun h x k => (k.eval a f).ge.trans (h x k),
    fun h x k => (k.eval a f).le.trans (h x k)⟩

theorem Code.eq (a : Code r) (f g : Completion) :
    r ⋅ f = r ⋅ g ↔ ∀ x, Has r x → f ⋅ x = g ⋅ x := by
  simp only [le_antisymm_iff,a.order]
  exact ⟨fun h x k => ⟨h.1 x k,h.2 x k⟩,fun h =>
    ⟨fun x k => (h x k).1,fun x k => (h x k).2⟩⟩

theorem Code.subtype (a : Code r) (b : Code t) : r ≤ t ↔ ∀ x, Has t x → Has r x := by
  constructor
  · intro h x k
    have e (f : Completion) : r ⋅ f ⋅ x = f ⋅ x :=
      le_antisymm ((app_mono (app_mono h le_rfl) le_rfl).trans_eq (k.eval b _))
        (app_mono (extensive a.closed _) le_rfl)
    exact ⟨(e _).trans (bot_apply _),(e _).trans (identity_apply _)⟩
  intro h
  apply le_of_app_le
  exact fun f => (b.upper ..).mpr (fun x k => ((h x k).eval a f).le)

end Domain
end Dependent
end Hstar.Observation.Completion
