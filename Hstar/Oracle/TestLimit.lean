module

public import Hstar.Oracle.EnumeratedProjection
public import Hstar.Oracle.TestBand
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RelationLimits

/-! # Two obstructions to classifying types by exact success

Acceptance is order convex. On a directed join, successful testing
requires success somewhere. The latter rules out even a nondependent
function type with a fixed infinite base.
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
local notation "C" => embed (Algebra.denote Term.c)
local notation "V" => embed (Algebra.denote Term.closure)
variable {x y z p : Completion}

theorem semi_closed : V ⋅ SEMI = SEMI := by
  rw [app_embed,Behavior.rawSemi_eq_semiCandidate]
  exact congrArg embed Behavior.closure_semiCandidate

theorem semi_test : Test SEMI := by
  apply ext_app
  intro x
  rw [comp_apply]
  exact idempotent semi_closed x

theorem semi_bottom : SEMI ⋅ BOT = BOT := completed_semi_fixed_iff.mpr (.inl rfl)
theorem semi_identity : SEMI ⋅ I = I := completed_semi_fixed_iff.mpr (.inr (.inl rfl))

theorem convex (p : Completion) (i : x ≤ y) (j : y ≤ z)
    (a : Pass p x) (b : Pass p z) : Pass p y :=
  le_antisymm ((app_mono le_rfl j).trans_eq b) (le_trans (Eq.ge a) (app_mono le_rfl i))

/-- Even a program with unrestricted range cannot test for the two extremes. -/
theorem no_extremes (p : Completion) : ¬∀ x, Pass p x ↔ x = BOT ∨ x = TOP := by
  intro h
  have j := convex p (embed_bot_le I) (le_embed_top I) ((h _).mpr (.inl rfl)) ((h _).mpr (.inr rfl))
  exact ((h _).mp j).elim bot_ne_id.symm top_ne_id.symm

theorem compact_success {ι : Type} [Nonempty ι] (a : Test p)
    {f : ι → Completion} (d : Directed (· ≤ ·) f) (i : Pass p (⨆ j, f j)) :
    ∃ j, Pass p (f j) := by
  by_contra! k
  apply bot_ne_id
  apply le_antisymm (embed_bot_le I)
  have m : p ⋅ (⨆ j, f j) = I := i
  rw [← m,app_directed p d]
  apply iSup_le
  intro j
  rcases test_iff.mp a (f j) with l|l|l
  · exact l.le
  · exact (k j l).elim
  exact (top_ne_id (le_antisymm ((l.ge.trans (app_mono le_rfl (le_iSup f j))).trans_eq m)
    (le_embed_top I))).elim

namespace Infinite
variable (A : DataPrograms ℕ)

/-- Read the disjunction of all equality probes, then normalize. -/
def domain := SEMI ◆ (A.enum ◆ (C ⋅ A.test))

def initial (n : ℕ) := SEMI ◆ (⨆ j : Fin n, A.test ⋅ A.point j.val)

theorem accepts (i : ℕ) : Pass (domain A) (A.point i) := by
  have k : (A.enum ◆ (C ⋅ A.test)) ⋅ A.point i = I := by
    rw [comp_apply,A.enumerate]
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
    · rw [tran_apply]
      by_cases l : j = i
      · rw [l,A.same]
      rw [A.diff _ _ l]
      exact embed_bot_le _
    rw [tran_apply,A.same]
  rw [Pass,domain,comp_apply,k,semi_identity]

theorem misses (n : ℕ) : initial A n ⋅ A.point n = BOT := by
  rw [initial,comp_apply,iSup_app_left]
  have j : (⨆ i : Fin n, A.test ⋅ A.point i.val ⋅ A.point n) = BOT := by
    refine le_antisymm (iSup_le fun i => ?_) (embed_bot_le _)
    rw [A.diff _ _ i.isLt.ne]
  rw [j,semi_bottom]

theorem increasing : Monotone (initial A) := by
  intro n m k
  apply comp_mono le_rfl
  exact iSup_le fun i => le_iSup_of_le (Fin.castLE k i) le_rfl

theorem limit : (⨆ n, initial A n) = domain A := by
  apply ext_app
  intro x
  simp only [iSup_app_left,initial,domain,comp_apply,A.enumerate,tran_apply]
  let f (n : ℕ) := ⨆ i : Fin n, A.test ⋅ A.point i.val ⋅ x
  have m : Monotone f := fun _ _ k => iSup_le fun i => le_iSup_of_le (Fin.castLE k i) le_rfl
  have g : (⨆ n, f n) = ⨆ i, A.test ⋅ A.point i ⋅ x :=
    le_antisymm (iSup_le fun _ => iSup_le fun j => le_iSup_of_le j.val le_rfl)
      (iSup_le fun i => le_iSup_of_le (i + 1) (le_iSup_of_le ⟨i,by omega⟩ le_rfl))
  rw [← g,app_directed _ m.directed_le]

/-- No completed three-valued test recognizes this one arrow type.
Its membership is nevertheless a single equation by `maps_iff`. -/
theorem no_test (p : Completion) (a : Test p) :
    ¬∀ f, Pass p f ↔ keep (domain A) (SEMI ◆ f) = domain A := by
  intro h
  have d : Test (domain A) := semi_test.pull _
  have ok : Pass p (⨆ n, initial A n) := by
    rw [limit,h,maps_iff d]
    intro x i
    rw [Pass,show domain A ⋅ x = I from i,semi_identity]
  obtain ⟨n,k⟩ := compact_success a (increasing A).directed_le ok
  have j := (maps_iff d).mp ((h _).mp k) _ (accepts A n)
  rw [Pass,misses,semi_bottom] at j
  exact bot_ne_id j

end Infinite
end Dependent
end Hstar.Observation.Completion
