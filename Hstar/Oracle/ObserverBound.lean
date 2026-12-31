module

public import Hstar.Oracle.ObserverType
public import Hstar.Oracle.SparseBound
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.TestBand

/-! # Recovering the largest member from a single negative name -/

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
open Sparse

theorem Code.greatest (a : Code r) :
    IsGreatest {x | Has r x} u ↔ Names u (r ⋅ BOT) := by
  constructor
  · rintro ⟨m,k⟩
    change Has r u at m
    apply ext_app
    intro x
    by_cases e : x ≤ u
    · rw [annihilator_apply_of_le e]
      exact le_antisymm ((app_mono le_rfl e).trans_eq m.1) (embed_bot_le _)
    rw [annihilator_apply_of_not_le e]
    rcases dichotomy a.binary x with z|z
    · have h := (identity_apply _).ge.trans (app_mono (extensive a.closed I) (le_refl x))
      exact (e (h.trans (k (a.project z)))).elim
    exact z
  intro h
  have i : r ⋅ BOT ⋅ u = BOT := h.zero.mpr le_rfl
  have j := h.zero.mp (a.project i).1
  have l := (identity_apply _).ge.trans (app_mono (extensive a.closed I) (le_refl u))
  exact ⟨show Has r u from ⟨i,le_antisymm j l⟩,fun x k => h.zero.mp (show Has r x from k).1⟩

theorem Code.has_of_name (a : Code r) (h : Names u (r ⋅ BOT)) : Has r u :=
  (a.greatest.mpr h).1

theorem Code.antitone (a : Code r) (b : Code t) (e : r ≤ t)
    (m : Names u (r ⋅ BOT)) (n : Names v (t ⋅ BOT)) : v ≤ u :=
  (a.greatest.mpr m).2 ((a.subtype b).mp e _ (b.has_of_name n))

theorem Code.const_bound (a : Code r) (h : Names u (r ⋅ BOT)) (f : Completion) :
    f ⋅ u ≤ v ↔ f ≤ r ⋅ (K ⋅ v) := by
  rw [a.upper]
  simp only [k_apply]
  exact ⟨fun k x i => (app_mono le_rfl ((a.greatest.mpr h).2 i)).trans k,
    fun k => k _ (a.has_of_name h)⟩

theorem whole : Code I := by
  refine ⟨?_,?_,?_⟩
  · apply closure_of_extensive
    · intro x; rw [identity_apply]
    intro x; simp only [identity_apply,le_refl]
  · rw [identity_apply]
    apply binary_of
    intro x
    exact .inl (bot_apply _)
  apply ext_app
  intro f
  apply ext_app
  intro x
  simp only [at_point,identity_apply,bot_apply,sup_eq_right.mpr (embed_bot_le _)]

theorem has_whole (x : Completion) : Has I x := by
  simp only [Has,identity_apply,bot_apply,and_self]

theorem no_function : ¬ ∃ f, ∀ r u, Code r → Names u (r ⋅ BOT) → f ⋅ r = u := by
  rintro ⟨f,k⟩
  have top : Names TOP (I ⋅ BOT) := by rw [identity_apply]; exact name_top
  have c : V ⋅ I = I := whole.closed
  have i : I ⋅ BOT = BOT := identity_apply _
  have b := capped c name_bot i
  have h : Names BOT (restrict I D ⋅ BOT) := by
    have n : restrict I D ⋅ BOT = D := by
      apply ext_app; intro x; rw [at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]
    rw [n]
    exact name_bot
  have e := app_mono (le_refl f) ((whole.subtype b).mpr (fun x _ => has_whole x))
  rw [k _ _ whole top,k _ _ b h] at e
  exact bot_ne_top (le_antisymm (embed_bot_le _) e)

end Domain
end Dependent
end Hstar.Observation.Completion
