module

public import Hstar.Oracle.FiberAction
public import Hstar.Oracle.TestLimit
public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RelationLimits
import Hstar.Oracle.UniversalRecursion

/-! # Uniqueness can be tested on a dense set of indices -/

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
namespace Source
variable (D : Source) {f g b c x : Completion}

def Dense (P : Completion → Prop) :=
  ∀ u v, (∀ x, D.Has x → P x → app u x ≤ app v x) → ∀ x, D.Has x → app u x ≤ app v x

theorem Split.dense_unique {D : Source} (s : D.Split) {P : Completion → Prop}
    (d : D.Dense P) (a : ∀ x, D.Has x → P x → UniqueFix (b ⋅ x)) :
    UniqueFix (D.act b) := by
  intro u v j k
  apply j.trans
  apply le_trans _ k
  rw [act_at,act_at,D.le_iff]
  apply d
  intro x i e
  have m := app_mono j (le_refl x)
  have n := app_mono k (le_refl x)
  rw [s.eval i] at m n
  rw [keep_apply,keep_apply]
  exact app_mono le_rfl (a _ i e m n)

end Source
namespace Infinite
variable (A : DataPrograms ℕ)

def space := Source.image A.restrict

theorem split : (space A).Split :=
  Source.image_split ⟨A.restrict,A.restrict_idem⟩

def Bounded (p : Completion) := ∃ n, ∀ i, n ≤ i → p ⋅ A.point i = BOT

def cut (p : Completion) (n : ℕ) := A.restrict ⋅ keep (initial A n) p

theorem bounded (p : Completion) (n : ℕ) : Bounded A (cut A p n) := by
  refine ⟨n,fun i hi => ?_⟩
  rw [cut,A.restrict_at,keep_apply,initial,comp_apply,iSup_app_left]
  have j : (⨆ k : Fin n, A.test ⋅ A.point k.val ⋅ A.point i) = BOT := by
    refine le_antisymm (iSup_le fun k => ?_) (embed_bot_le _)
    rw [A.diff _ _ (k.isLt.trans_le hi).ne]
  rw [j,semi_bottom,bot_apply]

theorem cut_mono (p : Completion) : Monotone (cut A p) :=
  fun _ _ h => app_mono le_rfl (app_mono (app_mono le_rfl (increasing A h)) le_rfl)

theorem cut_limit (p : Completion) : (⨆ n, cut A p n) = A.restrict ⋅ p := by
  have t : Monotone (fun n => keep (initial A n) p) :=
    fun _ _ h => app_mono (app_mono le_rfl (increasing A h)) le_rfl
  unfold cut
  rw [← app_directed _ t.directed_le]
  simp only [keep,← iSup_app_left,← app_directed _ (increasing A).directed_le,limit]
  have l (i : ℕ) : S ⋅ domain A ⋅ p ⋅ A.point i = p ⋅ A.point i := (accepts A i).read _
  exact le_antisymm ((A.restrict_order _ _).mpr fun i => (l i).le)
    ((A.restrict_order _ _).mpr fun i => (l i).ge)

theorem dense : (space A).Dense (Bounded A) := by
  intro u v k x i
  obtain ⟨p,rfl⟩ := Source.image_iff.mp i
  rw [← cut_limit,app_directed _ (cut_mono A p).directed_le,
    app_directed _ (cut_mono A p).directed_le]
  exact iSup_mono fun n =>
    k _ (Source.image_iff.mpr ⟨_,rfl⟩) (bounded A p n)

end Infinite
end Dependent
end Hstar.Observation.Completion
