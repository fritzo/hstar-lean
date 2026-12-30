module

public import Hstar.Oracle.FiniteMeaning
import Hstar.Oracle.CompletedOrder

/-! # Soundness of the sixteen clauses on finite programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
local notation "S" => embed (Algebra.denote Term.s)

open Sequent
variable {a : Alphabet} (h : a.Valid)
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

def Implies (p q : Q) := ∀ e, Sat h p e → Sat h q e

theorem unit_at (e : Completion) : Sat h (trivialQ (Program a)) e := (eq_at _ _ _ _).mpr rfl

theorem fail_at (e : Completion) : ¬ Sat h (absurdQ (Program a)) e := by
  rw [absurdQ,eq_at,run_ap,run_ap,run_k,k_apply,k_apply]
  change ¬ value .bottom = value .top
  rw [value_bot,Merge.value_top]
  exact fun b => Behavior.bot_ne_top (embedding.injective b)

theorem challenge_at (n : ℕ) (f : Program a) (w : Completion) :
    Sat h (challenge n f) w ↔ Holds n (app (app (run h f) (app tl w)) (app hd w)) := by
  rw [challenge,Sat,run_sub,run_dot,run_hd,run_tl]
  change Holds n (app (app (app S _) _) _) ↔ _
  rw [subs_apply,comp_apply]

theorem fresh (p : Q) (n : ℕ) (f : Program a) :
    Implies h p ⟨n+1,f⟩ ↔ Implies h ((p.pull (B).tl).meet (challenge n f))
      (absurdQ (Program a)) := by
  constructor
  · intro b w hw
    rw [meet_at,pull_at,run_tl,challenge_at] at hw
    exact (b _ hw.1 (app hd w) hw.2).elim
  intro b x hx y hy
  apply fail_at h (pair y x)
  apply b
  rw [meet_at,pull_at,run_tl,challenge_at,hd_pair,tl_pair]
  exact ⟨hx,hy⟩

theorem model : Logic (Implies h) where
  refl _ _ b := b
  trans b c x m := c x (b x m)
  pull b _ _ m := (pull_at _ _ _ _).mpr (b _ ((pull_at _ _ _ _).mp m))
  left _ _ _ m := ((meet_at _ _ _ _).mp m).1
  right _ _ _ m := ((meet_at _ _ _ _).mp m).2
  pair b c x m := (meet_at _ _ _ _).mpr ⟨b x m,c x m⟩
  fresh := fresh h
  equation _ _ m := by rwa [neg_at,neg_at,not_not] at m
  identity _ _ _ _ := (eq_at _ _ _ _).mpr rfl
  replace p e m := by
    rw [meet_at,eq_at,pull_at,keep,run_push,push_at] at m
    rw [pull_at,keep,run_push,push_at,m.1]
    exact m.2

local notation "D" => guardCell a

theorem constructors : Constructors (Implies h) D where
  seed x _ := by
    rw [pull_at,guard_at,Basis.zeroT,run_ap,run_k,k_apply]
    exact ⟨0,rfl⟩
  next x hx := by
    rw [pull_at,guard_at]
    exact ((guard_at h _).mp hx).next
  cases p q firstCase more e he := by
    rw [bound_at]
    intro x hx
    obtain ⟨n,rfl⟩ := (guard_at h x).mp hx
    cases n with
    | zero =>
      have m := firstCase e he
      rw [pull_at,start,Basis.plug,run_push,Basis.zeroT,run_ap,run_k,push_at,k_apply,
        run_i,identity_apply] at m
      exact m
    | succ n =>
      have m := more (pair (Generation.run (value a.z) (value a.s) n) e) (by
        rw [extend,meet_at,pull_at,pull_at,run_hd,run_tl,hd_pair,tl_pair,guard_at]
        exact ⟨⟨n,rfl⟩,he⟩)
      rw [pull_at,advance,run_push,run_dot,run_hd,run_tl,push_at,comp_apply,hd_pair,tl_pair] at m
      exact m

theorem zeros_at (x p : Program a) (e : Completion) :
    Sat h (zeros x p) e ↔ app (app (run h p) e) (app (run h x) e) = BOT := by
  rw [zeros,eq_at,run_sub,run_ap,run_k,k_apply]
  change app (app (app S _) _) _ = value .bottom ↔ _
  rw [subs_apply,value_bot]

theorem test_at (p : Program a) (x e : Completion) :
    Sat h (test p) (pair x e) ↔ app (app (run h p) e) x = BOT := by
  rw [Sequent.test,zeros_at,run_dot,run_hd,run_tl,comp_apply,hd_pair,tl_pair]

theorem total : Total (Implies h) D (code a a.prev) := by
  have t := (Small.total_at _ _).mp (Small.previous_total h.toSplits)
  simp only [Small.orbit_domain h.toSplits] at t
  simp only [Total,Implies,Sequent.step,bound_at,arrow_at,test_at,guard_at,
    run_i,identity_apply,run_code,value_prev]
  exact t

theorem collection : Collection (Implies h) D := by
  intro q p b e _
  obtain ⟨y,hy⟩ := hasKernels_iff.mpr (Splits.selectable h.toSplits).isolated
    (fun x => Sat h q (pair x e))
  have m := b (pair y e)
  rw [pull_at h p,run_tl,tl_pair] at m
  apply m
  rw [pull_at,repack,run_push,run_hd,run_tl,push_at,hd_pair,tl_pair,agreement,bound_at]
  intro x hx
  simp only [iffQuery,meet_at,arrow_at,zeros_at,run_hd,run_tl,run_dot,comp_apply,tl_pair,
    hd_pair,pull_at,Basis.lift,run_push,push_at,← iff_iff_implies_and_implies]
  exact hy x ((guard_at h x).mp hx)

theorem rules : Rules (Implies h) (code a a.prev) D where
  toLogic := model h
  toConstructors := constructors h
  total := total h
  collect := collection h

theorem sound {p q : Q} (d : Proves a p q) : Implies h p q :=
  d.least (rules h)

include h in
theorem consistent : ¬ Proves a (trivialQ (Program a)) (absurdQ (Program a)) :=
  fun d => fail_at h BOT (sound h d BOT (unit_at h _))

end Hstar.Observation.Completion.Reflection.Finite
