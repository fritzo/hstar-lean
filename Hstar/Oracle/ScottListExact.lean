module

public import Hstar.Oracle.CheckedListFold
public import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedOrder

/-! # Recognizing exactly the finite Scott lists by two fold equations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "R" => (Term.k ▹ Term.identity)
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => embed (⊥ : Behavior)

def done := fold I R
def rebuild := fold K cons

theorem good (xs : List Completion) :
    value done •ₐ encode xs = value I ∧ value rebuild •ₐ encode xs = encode xs := by
  induction xs with
  | nil => rw [encode,done,rebuild,empty,empty]; exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [encode,done,rebuild,full,full,vr]
    exact ⟨ih.1,congrArg (put a) ih.2⟩

def stage (n : ℕ) (t : Completion) := iter (value (layer I R)) n •ₐ t

theorem live {t : Completion} (h : value done •ₐ t = value I) :
    ∃ n, stage n t ≠ BOT := by
  by_contra! k
  have bound : value (C ▹ I) •ₐ t •ₐ (value Y •ₐ value (layer I R)) ≤ BOT := by
    apply app_Y_le
    intro n
    rw [value_app,vc,vi]
    exact (k n).le
  rw [value_app,vc,vi,← value_app,← fold,← done,h] at bound
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm bound (embed_bot_le _)))

theorem recover {t : Completion} (d : value done •ₐ t = value I)
    (b : value rebuild •ₐ t = t) (n : ℕ) (a : stage n t ≠ BOT) :
    ∃ xs, t = encode xs := by
  induction n generalizing t with
  | zero => exact (a (bot_apply _)).elim
  | succ n ih =>
    rw [stage,iter,layer_at,vr] at a
    rw [done,fold_at,vr] at d
    rw [rebuild,fold_at] at b
    rcases range t with k|k|k|k
    · rw [k,bot_apply,bot_apply] at a
      exact (a rfl).elim
    · rw [k,vk] at b
      exact ⟨[],b.symm⟩
    · rw [k,vr] at a d b
      have h := congrArg (app (value rest)) b
      change value rest •ₐ put _ _ = _ at h
      rw [rest_at] at h
      obtain ⟨xs,p⟩ := ih d h a
      exact ⟨value head •ₐ t :: xs,b.symm.trans
        (congrArg (put (value head •ₐ t)) (h.trans p))⟩
    rw [k,top_apply,top_apply] at d
    exact (TestingLogic.Verdict.identity_ne_top (embedding.injective d.symm)).elim

theorem exact (t : Completion) :
    (value done •ₐ t = value I ∧ value rebuild •ₐ t = t) ↔ ∃ xs, t = encode xs := by
  constructor
  · rintro ⟨d,b⟩
    obtain ⟨n,v⟩ := live d
    exact recover d b n v
  rintro ⟨xs,rfl⟩
  exact good xs

end Hstar.Observation.Completion.ScottData
