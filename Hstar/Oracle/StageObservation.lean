module

public import Hstar.Oracle.MembershipDepth
public import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.RelationLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback

/-! # One chain of program approximants for every observer

Each vertex runs a recursion as far as its finite membership paths
allow. Failure of any upper bound occurs at a finite depth. This
makes the set of failing vertices small even for external parameters.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Stages
open Hstar.Membership.Relations
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
variable {α : Type} {e : Rel α} {ok : Rel α → Prop} {a x : α}

def approximation : ℕ → Completion
  | 0 => app K BOT
  | n + 1 => app (app S I) (approximation n)

theorem at_iter (f : Completion) (n : ℕ) : app (approximation n) f = iter f n := by
  induction n with
  | zero => exact k_apply ..
  | succ _ ih => rw [approximation,subs_apply,identity_apply,ih,iter]

theorem increasing (f : Completion) : Monotone (iter f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact embed_bot_le _
  | succ _ ih => exact app_mono le_rfl ih

def stage (e : Rel α) (a x : α) :=
  ⨆ i : {n // Depth e a n x}, approximation i.val

theorem at_stage (f r : Completion) :
    app r (app (stage e a x) f) =
      ⨆ i : {n // Depth e a n x}, app r (iter f i.val) := by
  have : Nonempty {n // Depth e a n x} := ⟨⟨0,trivial⟩⟩
  have h : Directed (· ≤ ·) (fun i : {n // Depth e a n x} => iter f i.val) := by
    intro i j
    rcases le_total i.val j.val with l | l
    · exact ⟨j,increasing f l,le_rfl⟩
    exact ⟨i,le_rfl,increasing f l⟩
  simp only [stage,iSup_app_left,at_iter,app_directed r h]

theorem fail_iff (f r h : Completion) :
    ¬ app r (app (stage e a x) f) ≤ h ↔
      ∃ n, Depth e a n x ∧ ¬ app r (iter f n) ≤ h := by
  rw [at_stage,iSup_le_iff,not_forall]
  exact ⟨fun ⟨i,j⟩ => ⟨_,i.property,j⟩,fun ⟨n,i,j⟩ => ⟨⟨n,i⟩,j⟩⟩

theorem small_failure (u : Universe e ok) (a : α) (f r h : Completion) :
    Small e (fun x => e x a ∧ ¬ app r (app (stage e a x) f) ≤ h) := by
  classical
  by_cases k : ∃ n, ¬app r (iter f n) ≤ h
  · obtain ⟨b,i⟩ := u.depth a (Nat.find k)
    refine ⟨b,fun x => (i x).trans (and_congr_right fun _ => ?_)⟩
    rw [fail_iff]
    exact ⟨fun j => ⟨_,j,Nat.find_spec k⟩,fun ⟨_,j,l⟩ => j.down (Nat.find_min' k l)⟩
  obtain ⟨b,i⟩ := u.zfc.empty
  refine ⟨b,fun x => ⟨fun j => (i x j).elim,fun j => ?_⟩⟩
  obtain ⟨n,_,m⟩ := (fail_iff ..).mp j.2
  exact (k ⟨n,m⟩).elim

theorem limit (d : Unbounded e a) (f r h : Completion) :
    ¬ app r (app Y f) ≤ h ↔ ∃ x, e x a ∧ ¬ app r (app (stage e a x) f) ≤ h := by
  constructor
  · intro k
    by_contra i
    apply k
    apply app_Y_le
    intro n
    obtain ⟨x,j,l⟩ := d n
    exact Classical.byContradiction fun m =>
      i ⟨x,j,(fail_iff ..).mpr ⟨n,l,m⟩⟩
  rintro ⟨x,_,k⟩ i
  obtain ⟨n,_,m⟩ := (fail_iff ..).mp k
  exact m ((app_mono le_rfl (iter_le f n)).trans i)

theorem unfold (f r h : Completion) :
    ¬app r (app (stage e a x) f) ≤ h ↔
      ¬app r BOT ≤ h ∨ ∃ y, e y a ∧ e y x ∧
        ¬app r (app f (app (stage e a y) f)) ≤ h := by
  rw [fail_iff]
  constructor
  · rintro ⟨(_|n),i,k⟩
    · exact .inl k
    obtain ⟨y,l,m,j⟩ := i
    refine .inr ⟨y,l,m,?_⟩
    rw [← comp_apply]
    exact (fail_iff ..).mpr ⟨n,j,by rw [comp_apply]; exact k⟩
  rintro (i|⟨y,l,m,j⟩)
  · exact ⟨0,trivial,i⟩
  rw [← comp_apply] at j
  obtain ⟨n,k,w⟩ := (fail_iff ..).mp j
  rw [comp_apply] at w
  exact ⟨n + 1,⟨y,l,m,k⟩,w⟩

end Hstar.Observation.Completion.Stages
