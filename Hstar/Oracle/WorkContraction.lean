module

public import Hstar.Oracle.WorkConservation
import Hstar.Oracle.WorkBridge
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.WorkFusionKeys
import Hstar.Oracle.WorkMaskRules

/-! # A forward shortcut can strengthen the signed arithmetic calculus
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Contraction
open Fusion (mask mask_unique)
local infixl:70 " ▹ " => Term.app

/-- Two presentations of the same test of strictness. -/
def valid (x : Term) := truth (zero (x ▹ .bottom))
def failed (x : Term) := Claim.no .unique (mask x)
def witness := Claim.yes .unique (mask .top)

def steps : Bundle :=
  [one fun x => ⟨[strict x],valid x⟩,one fun x => ⟨[strict x,valid x],failed x⟩]
def shortcut : Bundle := [one fun x => ⟨[strict x],failed x⟩]
def base (b : Bool) := core b ++ steps

theorem forward {s : Bundle} (h : steps ⊆ s) (x : Term) :
    Fires s ⟨[strict x],failed x⟩ := by
  intro hp
  have a : Proves s (strict x) := hp
  have c : Proves s (valid x) :=
    .fire (h (.head _)) (fun _ => x) (fun y i => (List.mem_singleton.mp i).symm ▸ a)
  apply Proves.fire (h (.tail _ (.head _))) (fun _ => x)
  intro y i
  rcases List.mem_cons.mp i with rfl|i
  · exact a
  obtain rfl := List.mem_singleton.mp i
  exact c

theorem sound (b : Bool) : Certified ((base b ++ [assume witness]) ++ shortcut) := by
  have t (x : Term) (h : (strict x).True) : (failed x).True :=
    fun j => (mask_unique x).mp j h
  have k : Certified steps := by
    intro c i σ h
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl
    · apply (valid_zero _).mpr
      rw [DataTerms.value_app]
      exact h
    exact t _ h.1
  refine ((core_certified b |>.append k).append ?_).append ?_
  · intro c i σ _
    obtain rfl := List.mem_singleton.mp i
    apply (mask_unique _).mpr
    change ¬ app (DataTerms.value .top) (DataTerms.value .bottom) = DataTerms.value .bottom
    rw [Merge.value_top,top_apply,DataTerms.value_bot]
    exact fun e => Complement.apart e.symm
  intro c i σ h
  obtain rfl := List.mem_singleton.mp i
  exact t _ h

/-- Neither sign of strictness or validity has a first deduction. -/
private def seen : Claim → Prop
  | .yes t _ | .no t _ => t = .unique ∨ t = .proof
  | _ => True

private theorem invariant (b : Bool) :
    Handles seen (base b ++ [assume witness]) := by
  refine Handles.append (Handles.append ?_ ?_) ?_
  · intro c i σ l a d _
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp i
    cases d with
    | forward =>
      change seen (inject _)
      cases Mixed.instanceAt σ c.output <;> simp [inject,seen]
    | @reverse x _ _ j _ k =>
      obtain ⟨t,_,e⟩ := List.mem_map.mp k
      subst x
      generalize Mixed.instanceAt σ t = z at j
      cases z <;> cases j
      exact Or.inr rfl
  · intro c i σ l a d h
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl
    · cases d with
      | forward =>
        have e := h _ (.head _)
        simp [seen,strict] at e
      | reverse _ k _ =>
        cases k
        have v := h _ (.head _)
        simp [seen] at v
    cases d with
    | forward =>
      have e := h _ (.head _)
      simp [seen,strict] at e
    | @reverse x _ _ _ _ k =>
      change x ∈ [strict (σ 0),valid (σ 0)] at k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl
      · have z := h (valid (σ 0)) (by simp [one,valid,truth,strict])
        simp [seen,valid,truth] at z
      have z := h (strict (σ 0)) (by simp [one,valid,truth,strict])
      simp [seen,strict] at z
  intro c i σ l a d _
  obtain rfl := List.mem_singleton.mp i
  cases d with
  | forward => exact Or.inl rfl
  | reverse _ _ m => cases m

theorem blocked (b : Bool) : ¬ Proves (base b ++ [assume witness]) (.no .strict .top) := by
  have closed {a} (d : Proves (base b ++ [assume witness]) a) : seen a := by
    induction d with
    | refl | symm | trans | ap | le | nle => trivial
    | yes _ _ i _ | no _ _ i _ => exact i
    | fire m σ _ h => exact invariant b _ m σ .forward h
    | contra m σ j k u _ _ n h =>
      apply invariant b _ m σ (.reverse j k u)
      intro x e
      rcases List.mem_cons.mp e with rfl|e
      · exact n
      obtain ⟨v,a⟩ := List.mem_filter.mp e
      exact h _ v (bne_iff_ne.mp a)
  intro h
  have e := closed h
  simp [seen] at e

theorem failure (b : Bool) : ¬ Conservative (base b) shortcut := by
  intro i
  apply blocked b
  apply (i _ (fun _ k => List.mem_append_left _ k) _).mp
  have j : (one fun x => ⟨[strict x],failed x⟩) ∈ (base b ++ [assume witness]) ++ shortcut :=
    List.mem_append_right _ (.head _)
  refine Proves.contra j (fun _ => .top) (p := strict .top) (u := witness) .yes .no (.head _) ?_ ?_
  · exact .fire (c := assume witness) (List.mem_append_left _
      (List.mem_append_right _ (.head _))) (fun _ => .k) (by intro _ e; cases e)
  exact fun x m e => (e (List.mem_singleton.mp m)).elim

end Signed.Contraction

end Hstar.Observation.Completion.Reflection.Work
