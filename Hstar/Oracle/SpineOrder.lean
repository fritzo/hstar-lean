module

public import Hstar.Oracle.SpineSK
public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Four background rules suffice for negative order by application -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Spine
open Development DataTerms
local infixl:70 " ▹ " => Term.app
local notation "L" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "S" => Term.s
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
variable {x y z : Term} {s : Bundle}

def subst : Family := fun f =>
  ⟨[],.eq (S ▹ f 0 ▹ f 1 ▹ f 2) (f 0 ▹ f 2 ▹ (f 1 ▹ f 2))⟩

def konst : Family := two fun x y => ⟨[],.eq (L ▹ x ▹ y) x⟩

def mono : Family := fun f => ⟨[.le (f 0) (f 1)],.le (f 0 ▹ f 2) (f 1 ▹ f 2)⟩

def separate := ground ⟨[],.nle TOP BOT⟩

def rules : Bundle := [subst,konst,mono,separate]

theorem certified : Certified rules := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_ Work.nil)))
  · intro σ _
    simp only [subst,Claim.True,value_app]
    exact subs_apply ..
  · intro σ _
    simp only [konst,two,Claim.True,value_app]
    exact k_apply ..
  · intro σ h
    simp only [mono,Claim.True,value_app]
    have l : value (σ 0) ≤ value (σ 1) := List.forall_iff_forall_mem.mp h _ (.head _)
    exact app_mono l le_rfl
  intro σ _
  change ¬ value TOP ≤ value BOT
  rw [Merge.value_top,value_bot]
  exact fun h => Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) h))

def args (x y z : Term) (i : Nat) := if i = 0 then x else if i = 1 then y else z

variable (h : rules ⊆ s)
include h

theorem step (i : Step x y) : Proves s (.eq x y) := by
  induction i with
  | s f g t => exact .fire (h (.head _)) (args f g t) (fun _ i => nomatch i)
  | k f t => exact .fire (h (.tail _ (.head _))) (args f t t) (fun _ i => nomatch i)
  | app_left _ _ ih => exact .ap ih (.refl _)
  | app_right _ _ ih => exact .ap (.refl _) ih

theorem reduce (i : Reduces x y) : Proves s (.eq x y) := by
  induction i with
  | refl => exact .refl _
  | tail _ j ih => exact .trans ih (step h j)

theorem lift (i : Proves s (.nle (x ▹ z) (y ▹ z))) : Proves s (.nle x y) :=
  .contra (h (.tail _ (.tail _ (.head _)))) (args x y z) .le .le (.head _) i
    (fun _ j k => (k (List.mem_singleton.mp j)).elim)

theorem strip (p : List Term) (i : Proves s (.nle (spine x p) (spine y p))) :
    Proves s (.nle x y) := by
  induction p generalizing x y with
  | nil => exact i
  | cons z p ih => exact lift h (z := z) (ih i)

theorem apart (p : List Term) (i : Reduces (spine x p) TOP) (j : Reduces (spine y p) BOT) :
    Proves s (.nle x y) := by
  have k : Proves s (.nle TOP BOT) :=
    .fire (h (.tail _ (.tail _ (.tail _ (.head _))))) (fun _ => L) (fun _ r => nomatch r)
  exact strip h p (.nle k (.symm (reduce h i)) (.symm (reduce h j)))

end Spine
end Hstar.Observation.Completion.Reflection.Work
