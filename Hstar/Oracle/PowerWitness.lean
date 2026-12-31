module

public import Hstar.Oracle.UniformPower
import Hstar.Oracle.CompletedOrder

/-! # A successful traversal supplies a depth independently of its payloads -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local notation "I" => Term.identity
local notation "BOT" => embed (⊥ : Behavior)

theorem recover_depth (r d e : Term) {x : Completion} (h : value done •ₐ x = value I)
    (m : ℕ) (k : stage m x ≠ BOT) :
    ∃ n, value (power r d e) •ₐ x = value (power r d e) •ₐ size n := by
  induction m generalizing x with
  | zero => exact (k (bot_apply _)).elim
  | succ m ih =>
    rw [stage,iter,layer_at,vr] at k
    rw [done,fold_at,vr] at h
    rw [power,fold_at]
    rcases range x with v|v|v|v
    · rw [v,bot_apply,bot_apply] at k
      exact (k rfl).elim
    · refine ⟨0,?_⟩
      rw [v,vk,size_zero,empty]
    · rw [v,vr] at h k
      obtain ⟨n,t⟩ := ih h k
      refine ⟨n+1,?_⟩
      rw [v,vr,size_succ,full,value_app,vk,vk]
      exact congrArg (app (value (raise r d))) t
    rw [v,top_apply,top_apply] at h
    exact (TestingLogic.Verdict.identity_ne_top (embedding.injective h.symm)).elim

theorem with_depth (r d e : Term) (u : Completion → Prop) :
    (∃ x, value done •ₐ x = value I ∧ u (value (power r d e) •ₐ x)) ↔
      ∃ n, u (value (power r d e) •ₐ size n) := by
  constructor
  · rintro ⟨x,h,m⟩
    obtain ⟨i,k⟩ := live h
    obtain ⟨n,t⟩ := recover_depth r d e h i k
    exact ⟨n,t ▸ m⟩
  rintro ⟨n,h⟩
  exact ⟨size n,(good _).1,h⟩

end Hstar.Observation.Completion.ScottData
