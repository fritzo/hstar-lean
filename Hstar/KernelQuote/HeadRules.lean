module

public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.CompletedOrder

/-! # A signed Horn basis for successful computations -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top

namespace Head

def topRule := one fun x => ⟨[],.eq (TOP ▹ x) TOP⟩
def botRule := one fun x => ⟨[],.eq (BOT ▹ x) BOT⟩
def joinL := two fun x y => ⟨[],.le x (x.join y)⟩
def joinR := two fun x y => ⟨[],.le y (x.join y)⟩
def weaken := two fun x y => ⟨[.le x y,.nle x BOT],.nle y BOT⟩

def extra : Bundle := [topRule,botRule,joinL,joinR,weaken]
def rules := Spine.rules ++ extra

theorem sound : Certified extra := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_
    (certified_cons ?_ Reflection.Work.nil))))
  · intro σ _
    simp only [topRule,one,Claim.True,value_app,Reflection.Merge.value_top,top_apply]
  · intro σ _
    simp only [botRule,one,Claim.True,value_app,DataTerms.value_bot,bot_apply]
  · intro σ _
    simp only [joinL,two,Claim.True,join_value]
    exact le_sup_left
  · intro σ _
    simp only [joinR,two,Claim.True,join_value]
    exact le_sup_right
  intro σ h
  have j := List.forall_iff_forall_mem.mp h
  exact fun k => j _ (.tail _ (.head _)) (le_trans (j _ (.head _)) k)

theorem certified : Certified rules := Spine.certified.append sound

variable {s : Bundle} (i : rules ⊆ s)
include i

theorem basic : Spine.rules ⊆ s := fun _ h => i (List.mem_append_left _ h)
theorem ext : extra ⊆ s := fun _ h => i (List.mem_append_right _ h)

theorem top (x : Term) : Proves s (.eq (TOP ▹ x) TOP) :=
  .fire (ext i (.head _)) (fun _ => x) (fun _ h => nomatch h)

theorem bot (x : Term) : Proves s (.eq (BOT ▹ x) BOT) :=
  .fire (ext i (.tail _ (.head _))) (fun _ => x) (fun _ h => nomatch h)

theorem join_left (x y : Term) : Proves s (.le x (x.join y)) :=
  .fire (ext i (.tail _ (.tail _ (.head _)))) (Spine.args x y y) (fun _ h => nomatch h)

theorem join_right (x y : Term) : Proves s (.le y (x.join y)) :=
  .fire (ext i (.tail _ (.tail _ (.tail _ (.head _))))) (Spine.args x y y) (fun _ h => nomatch h)

theorem up {x y : Term} (e : Proves s (.le x y)) (k : Proves s (.nle x BOT)) :
    Proves s (.nle y BOT) := by
  apply Proves.fire (ext i (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (Spine.args x y y)
  intro p h
  change p ∈ [Claim.le x y,.nle x BOT] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact e
  rw [List.mem_singleton.mp h]
  exact k

end Head

end Hstar.KernelQuote
