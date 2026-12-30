module

public import Hstar.Oracle.WorkRootTest
import Hstar.Oracle.CompletedOrder

/-! # Counterexamples to signed rules as single roots in every closed collection
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Shallow.Basis (concrete hd_pair tl_pair)
open Formal (first second pointwise push)
open DataTerms (value value_app value_comp value_bot)
open Merge (value_first value_second value_top pair_at point_at)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Completion.embed (⊥ : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop}

def Solution (M : Completion → Prop) (t : Term) :=
  ∃ x, M x ∧ Holds 0 (app (value t) x)

def Law.validOn (c : Law) (M : Completion → Prop) := ∀ σ : ℕ → Completion,
    (∀ i, M (σ i)) → c.inputs.Forall (Atom.meaning σ) → c.output.meaning σ

def Law.challenge (c : Law) := chain c.inputs (c.output.test true) ◆ push first second

theorem env_mem (m : ClosedPrograms M) (σ : ℕ → Completion) (h : ∀ i, M (σ i)) (n : ℕ) :
    M (env n σ) := by
  induction n generalizing σ with
  | zero => exact m.finite _
  | succ n ih => exact m.pairing (h _) (ih (fun i => σ (i+1)) (fun _ => h _))

theorem witness (c : Law) (m : ClosedPrograms M) :
    Solution M c.challenge ↔ ¬ c.validOn M := by
  simp only [Solution,Law.challenge,value_comp,comp_apply,pair_at,value_first,value_second]
  constructor
  · rintro ⟨w,mw,h⟩ v
    have e := (chain_at m _ c.inputs (c.output.test true)).mp ⟨_,m.ap m.tl mw,h⟩
    have k : ¬ c.output.meaning (valuation (app hd w)) :=
      (Atom.test_at m _ _ true).mp e.2
    exact k (v _ (fun i => m.ap (m.finite _) (m.ap m.hd mw)) e.1)
  intro h
  unfold Law.validOn at h
  push Not at h
  obtain ⟨σ,b,l,r⟩ := h
  let n := max (Law.size c.inputs) c.output.width
  have i := (Law.recover c.inputs σ (n := n) (le_max_left ..)).mpr l
  have j : ¬ c.output.meaning (valuation (env n σ)) := by
    rwa [c.output.bounded σ (le_max_right ..)]
  obtain ⟨v,mv,hv⟩ := (chain_at m _ c.inputs (c.output.test true)).mpr
    ⟨i,(Atom.test_at m _ _ true).mpr j⟩
  exact ⟨pair (env n σ) v,m.pairing (env_mem m σ b n) mv,by rwa [hd_pair,tl_pair]⟩

theorem everywhere : ClosedPrograms (fun _ => True) := ⟨fun _ => trivial,fun _ _ => trivial⟩

theorem Law.all_iff (c : Law) : c.validOn (fun _ => True) ↔ c.valid :=
  ⟨fun h σ => h σ (fun _ => trivial),fun h σ _ => h σ⟩

theorem Law.noRoot (c : Law) : NoRoot (value c.challenge) ↔ c.valid := by
  rw [← c.all_iff,← not_iff_not,(witness c everywhere).symm]
  simp only [NoRoot,Solution,Holds,true_and,not_forall,ne_eq,not_not]

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
