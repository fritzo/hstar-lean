module

public import Hstar.A.CompletedPairs
public import Hstar.BasicTypes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RestrictedDomain

/-! # Exact success as an algebra of restrictions

A test returns bottom, identity or top. It admits an argument precisely
at identity. Substitution S is then left-biased conjunction. Its action
on arbitrary programs erases all information outside the accepted inputs.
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

def Test (p : Completion) := SEMI ◆ p = p
def Pass (p x : Completion) := p ⋅ x = I
def keep (p f : Completion) := S ⋅ p ⋅ f

variable {p q r f g x : Completion}

theorem keep_apply (p f x : Completion) : keep p f ⋅ x = p ⋅ x ⋅ (f ⋅ x) := subs_apply ..

theorem test_iff : Test p ↔ ∀ x, p ⋅ x = BOT ∨ p ⋅ x = I ∨ p ⋅ x = TOP := by
  constructor
  · intro k x
    apply completed_semi_fixed_iff.mp
    rw [← comp_apply,show SEMI ◆ p = p from k]
  intro k
  apply ext_app
  intro x
  rw [comp_apply]
  exact completed_semi_fixed_iff.mpr (k x)

theorem bot_ne_top : BOT ≠ TOP := by
  intro h
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le
    ((embed_le_iff ..).mp h.ge))

theorem bot_ne_id : BOT ≠ I := by
  intro h
  have k := identity_apply TOP
  rw [← h,bot_apply] at k
  exact bot_ne_top k

theorem top_ne_id : TOP ≠ I := by
  intro h
  have k := identity_apply BOT
  rw [← h,top_apply] at k
  exact bot_ne_top k.symm

theorem Pass.read (a : Pass p x) (f : Completion) : keep p f ⋅ x = f ⋅ x := by
  rw [keep_apply,show p ⋅ x = I from a,identity_apply]

theorem pass_keep (a : Test p) : Pass (keep p f) x ↔ Pass p x ∧ Pass f x := by
  unfold Pass
  rw [keep_apply]
  rcases test_iff.mp a x with h|h|h
  · simp [h,bot_apply,bot_ne_id]
  · simp [h,identity_apply]
  simp [h,top_apply,top_ne_id]

theorem Test.pull (a : Test p) (f : Completion) : Test (p ◆ f) := by
  apply test_iff.mpr
  intro x
  rw [comp_apply]
  exact test_iff.mp a _

theorem Test.localize (a : Test p) (b : ∀ x, Pass p x → f ⋅ x = BOT ∨ f ⋅ x = I ∨ f ⋅ x = TOP) :
    Test (keep p f) := by
  apply test_iff.mpr
  intro x
  rw [keep_apply]
  rcases test_iff.mp a x with h|h|h
  · exact .inl (by rw [h,bot_apply])
  · rw [h,identity_apply]
    exact b x h
  exact .inr (.inr (by rw [h,top_apply]))

theorem Test.meet (a : Test p) (b : Test q) : Test (keep p q) :=
  a.localize fun x _ => test_iff.mp b x

theorem keep_le_iff (a : Test p) : keep p f ≤ keep p g ↔ ∀ x, Pass p x → f ⋅ x ≤ g ⋅ x := by
  constructor
  · intro h x i
    rw [← i.read f,← i.read g]
    exact app_mono h le_rfl
  intro h
  apply le_of_app_le
  intro x
  rw [keep_apply,keep_apply]
  rcases test_iff.mp a x with k|k|k
  · simp only [k,bot_apply,le_refl]
  · rw [k,identity_apply,identity_apply]
    exact h x k
  simp only [k,top_apply,le_refl]

theorem keep_eq_iff (a : Test p) : keep p f = keep p g ↔ ∀ x, Pass p x → f ⋅ x = g ⋅ x :=
  ⟨fun h x i => by rw [← i.read f,h,i.read],
    fun h => le_antisymm ((keep_le_iff a).mpr fun x i => (h x i).le)
      ((keep_le_iff a).mpr fun x i => (h x i).ge)⟩

theorem keep_self (a : Test p) : keep p p = p := by
  apply ext_app
  intro x
  rw [keep_apply]
  rcases test_iff.mp a x with k|k|k <;> simp [k,bot_apply,identity_apply,top_apply]

theorem implies_iff (a : Test p) : keep p q = p ↔ ∀ x, Pass p x → Pass q x := by
  rw [← show keep p q = keep p p ↔ keep p q = p by rw [keep_self a],keep_eq_iff a]
  exact forall_congr' fun x => forall_congr' fun i => by rw [show p ⋅ x = I from i]; rfl

theorem keep_assoc (a : Test p) : keep (keep p q) f = keep p (keep q f) := by
  apply ext_app
  intro x
  simp only [keep_apply]
  rcases test_iff.mp a x with k|k|k <;> simp [k,bot_apply,identity_apply,top_apply]

theorem keep_repeat (a : Test p) (b : Test q) : keep (keep p q) p = keep p q :=
  (implies_iff (a.meet b)).mpr fun _ i => ((pass_keep a).mp i).1

theorem maps_iff (a : Test p) : keep p (q ◆ f) = p ↔ ∀ x, Pass p x → Pass q (f ⋅ x) := by
  simp only [implies_iff a,Pass,comp_apply]

theorem section_iff (a : Test p) : keep p (keep q f) = p ↔ ∀ x, Pass p x → Pass (q ⋅ x) (f ⋅ x) := by
  simp only [implies_iff a,Pass,keep_apply]

end Dependent
end Hstar.Observation.Completion
