module

public import Hstar.Oracle.ObservedOrbit
public import Hstar.Oracle.ScottListDomain
import Hstar.Oracle.CompletedOrder

/-! # Observation passes to finite lists and is recovered on single elements -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)

open TraceTest (Observes)
open ScottData.Restricted (Reach)

variable {X : Set Completion} {r : Completion}

theorem reachable (X : Set Completion) :
    lists X = {x | Reach X (value cons) (value K) x} := by
  ext t
  constructor
  · rintro ⟨xs,h,rfl⟩
    change Reach _ _ _ (encode xs)
    induction xs with
    | nil => exact .start
    | cons a xs ih =>
      rw [List.forall_mem_cons] at h
      exact .more h.1 (ih h.2)
  intro v
  change Reach _ _ _ t at v
  induction v with
  | start => exact ⟨[],by simp,rfl⟩
  | @more a z i _ ih =>
    obtain ⟨xs,j,rfl⟩ := ih
    exact ⟨a :: xs,List.forall_mem_cons.mpr ⟨i,j⟩,rfl⟩

def all (r : Term) := Restricted.key r cons K

theorem observes_lists {a : Term} (h : Observes X (value a)) :
    Observes (lists X) (value (all a)) := by
  rw [reachable]
  exact Restricted.observer h cons K

/-- Return a constant on empty lists and apply the supplied program
to the head on a nonempty list. -/
def byHead := (L ▹ (eval K)) ◆ (C ▹ I) ◆ (B ▹ K)

theorem byHead_at (f t : Completion) :
    value byHead •ₐ f •ₐ t = t •ₐ value K •ₐ (value B •ₐ value K •ₐ f) := by
  simp only [byHead,eval,value_comp,value_app,comp_apply,vc,vi,vb]

theorem reflect (h : Observes (lists X) r) : Observes X (r ○ value byHead) := by
  intro f g
  rw [comp_apply,comp_apply,h _ _]
  constructor
  · intro i a j
    have k := i _ ⟨[a],by simpa using j,rfl⟩
    rwa [byHead_at,byHead_at,encode,put_at,put_at,vb,vb,vk,vk] at k
  rintro k _ ⟨xs,j,rfl⟩
  rw [byHead_at,byHead_at]
  cases xs with
  | nil => rw [encode,vk,vk]
  | cons a xs =>
    rw [encode,put_at,put_at,vb,vb,vk,vk]
    exact k a ((List.forall_mem_cons.mp j).1)

end Hstar.Observation.Completion.ScottData
