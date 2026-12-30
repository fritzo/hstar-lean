module

public import Hstar.Oracle.ReflectedInduction
import Hstar.Oracle.QueryPrograms
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.EnumeratedProjection
public import Hstar.Oracle.TypedRules

/-! # One point at rank zero and the entire invariant at rank one

A single inequality defines a family of supports. Retaining witnesses
for solvable equations preserves their union pointwise. If this union
belongs to the family, retaining rank-one witnesses gives one name for
the entire union. Existence in the completion is a separate premise.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Generation
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "B" => embed (Algebra.denote Term.b)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

variable {M : Completion → Prop} {a b x f g : Completion} {α : Type}

theorem ClosedPrograms.probe_mem (m : ClosedPrograms M) (mf : M f) (mg : M g) :
    M (probe f g) :=
  m.push (m.ap (m.ap (m.finite _) m.tl) (m.compose mf m.hd))
    (m.ap (m.ap (m.finite _) m.tl) (m.compose mg m.hd))

theorem ClosedPrograms.counter_mem (m : ClosedPrograms M)
    (ma : M a) (mb : M b) (mf : M f) (mg : M g) : M (counterexample a b f g) :=
  m.push (m.push (m.compose (m.join ma mb) m.hd) (m.probe_mem mf mg))
    (m.push (m.compose mb m.hd) (m.ap (m.finite _) (m.pairing (m.finite _) (m.finite _))))

theorem reflected_point (m : ClosedPrograms M) (r : ReflectsAt M 0)
    (ma : M a) (mb : M b) (mx : M x)
    (h : ∃ p, app a p ≤ app b p ∧ app p x ≠ BOT) :
    ∃ p, M p ∧ app a p ≤ app b p ∧ app p x ≠ BOT := by
  let e := counterexample a b (app box x) BOT
  have yes : ∃ w, Holds 0 (app e w) := by
    obtain ⟨p,hp,hx⟩ := h
    obtain ⟨q,ht,hb⟩ := (separated_iff (app p x) BOT).mpr
      (fun le => hx (le_antisymm le (embed_bot_le _)))
    refine ⟨pair p q,(counterexample_at _ _ _ _ _).mpr ?_⟩
    rw [hd_pair,tl_pair,box_at,bot_apply]
    exact ⟨hp,ht,hb⟩
  obtain ⟨w,mw,hw⟩ := r e (m.counter_mem ma mb (m.ap m.boxed mx) (m.finite _)) yes
  obtain ⟨hp,ht,hb⟩ := (counterexample_at _ _ _ _ _).mp hw
  rw [box_at] at ht
  rw [bot_apply] at hb
  refine ⟨app hd w,m.ap m.hd mw,hp,fun bad => ?_⟩
  rw [bad,hb] at ht
  exact Behavior.bot_ne_top (embedding.injective ht)

def MaxSupport (X : DataPrograms α) (a b p : Completion) :=
  app a p ≤ app b p ∧ ∀ q, app a q ≤ app b q → X.space.support q ⊆ X.space.support p

def dominance (e : Completion) :=
  Kernel.inclusion (comp (guard e) hd) (comp (guard e) (comp (app B DIV) tl))

theorem dominance_at (X : DataPrograms α) (q p : Completion) :
    (dominance X.enum).Accepts (pair q p) ↔ X.space.support q ⊆ X.space.support p := by
  rw [dominance,Kernel.inclusion_at,comp_apply,comp_apply,comp_apply,hd_pair,tl_pair]
  change app (guard X.enum) q ≤ app (guard X.enum) (comp DIV p) ↔ _
  rw [guard_exact X.enumerates X.selectable]
  simp only [comp_apply,Kernel.implies]
  constructor
  · intro h i hi hp
    exact hi (h _ ⟨i,rfl⟩ hp)
  rintro h _ ⟨i,rfl⟩ hp
  by_contra bad
  exact h (show i ∈ X.space.support q from bad) hp

def maximumCheck (e a b : Completion) :=
  let test := Kernel.inclusion a b
  test.meet ((test.pull hd).imp (dominance e)).fused

theorem maximumCheck_rank (e a b : Completion) : (maximumCheck e a b).rank = 1 := rfl

theorem maximumCheck_at (X : DataPrograms α) (a b p : Completion) :
    (maximumCheck X.enum a b).Accepts p ↔ MaxSupport X a b p := by
  simp only [maximumCheck,Query.meet_at,Query.fused_at,Query.imp_at,Query.pull_at,
    hd_pair,Kernel.inclusion_at,dominance_at,MaxSupport]

theorem maximumCheck_mem {e : Completion} (m : ClosedPrograms M) (me : M e)
    (ma : M a) (mb : M b) : M (maximumCheck e a b).body := by
  have g : M (guard e) := m.ap (m.finite _) me
  have d : M (dominance e).body := Kernel.inclusion_mem m (m.compose g m.hd)
    (m.compose g (m.compose (m.ap (m.finite _) (m.finite _)) m.tl))
  have h := Kernel.inclusion_mem m ma mb
  exact m.meet_mem h (Query.fused_mem m (m.imp_mem (m.pull_mem h m.hd) d))

theorem reflected_maximum {X : DataPrograms α} (m : ClosedPrograms M) (r : ReflectsAt M 1)
    (me : M X.enum) (ma : M a) (mb : M b) (h : ∃ p, MaxSupport X a b p) :
    ∃ p, M p ∧ MaxSupport X a b p := by
  obtain ⟨q,hq⟩ := h
  have ok := (maximumCheck_at X a b q).mpr hq
  obtain ⟨p,mp,hp⟩ := r _ (maximumCheck_mem m me ma mb) ⟨q,ok⟩
  exact ⟨p,mp,(maximumCheck_at X a b p).mp hp⟩

end Hstar.Observation.Completion.Reflection
