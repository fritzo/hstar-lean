module

import Hstar.PolynomialData
import Hstar.PolynomialErasure
import Hstar.AApplications
import Hstar.CastComposition
import Hstar.Div
public import Hstar.PolynomialTypes
public import Hstar.TypeClosure
import Hstar.PolynomialComposition

/-!
# Finite partial polynomial signatures

A partial signature assigns either a payload arity or no constructor to
each handler slot. Two total completions, assigning absent slots arities
zero and one respectively, define its finite cast by composition.
The incompatible completions reject every absent constructor.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

theorem IsClosure.comp_self {a : Behavior} (ha : IsClosure a) : Algebra.comp a a = a := by
  apply ext
  intro x
  rw [Observation.Behavior.comp_apply, ha.idempotent]

theorem IsClosure.comp_of_commute {a b : Behavior} (ha : IsClosure a) (hb : IsClosure b)
    (hcomm : Algebra.comp a b = Algebra.comp b a) : IsClosure (Algebra.comp a b) := by
  apply isClosure_of_extensive_idempotent
  · intro x
    rw [Observation.Behavior.comp_apply]
    exact (hb.extensive x).trans (ha.extensive _)
  · intro x
    have he := congrArg (fun f => app f (app b x)) hcomm
    simp only [Observation.Behavior.comp_apply] at he ⊢
    rw [← he, ha.idempotent, hb.idempotent]

theorem IsClosure.comp_fixed_iff {a b : Behavior} (ha : IsClosure a) (hb : IsClosure b)
    (x : Behavior) : app (Algebra.comp a b) x = x ↔ app a x = x ∧ app b x = x := by
  rw [Observation.Behavior.comp_apply]
  constructor
  · intro hx
    have hb' : app b x = x := ((ha.extensive _).trans_eq hx).antisymm (hb.extensive x)
    exact ⟨by rwa [hb'] at hx, hb'⟩
  · rintro ⟨ha', hb'⟩
    rw [hb', ha']

theorem IsClosure.eq_of_fixed_iff {a b : Behavior} (ha : IsClosure a) (hb : IsClosure b)
    (h : ∀ x, app a x = x ↔ app b x = x) : a = b := by
  apply ext
  intro x
  apply le_antisymm
  · exact (app_mono le_rfl (hb.extensive x)).trans_eq ((h _).mpr (hb.idempotent x))
  · exact (app_mono le_rfl (ha.extensive x)).trans_eq ((h _).mp (ha.idempotent x))

end Hstar.TypeConstruction

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

/-- A finite collection of polynomial fixed-point constraints implies
any slotwise consequence of their constructor compatibility. -/
theorem raw_fixed_of_compatible_constraints {m : Nat} (base target : Fin m → Nat)
    (constraints : List (Fin m → Nat)) (f : Behavior)
    (hbase : app (raw base) f = f)
    (hconstraints : ∀ a ∈ constraints, app (raw a) f = f)
    (hcompat : ∀ i, (∀ a ∈ constraints, a i = base i) → target i = base i) :
    app (raw target) f = f := by
  by_cases ht : f = ⊤
  · subst f
    exact (cast target).top
  have hf : Valid base f := by
    by_contra hn
    exact ht (hbase.symm.trans ((cast base).rejects_invalid f hn))
  apply le_antisymm ?_ (raw_extensive target f)
  have hbound : app (raw target) (app (raw base) f) ≤ f := by
    have hg : ∀ v, ConstructorJoin base v → v ≤ f → app (raw target) v ≤ f := by
      intro v hv
      induction hv with
      | bot =>
        intro _
        change app (cast target).raw ⊥ ≤ f
        rw [(cast target).bot]
        exact _root_.bot_le
      | @head v i xs hlen heval =>
        intro hl
        have hall (a : Fin m → Nat) (ha : a ∈ constraints) : a i = base i := by
          by_contra hn
          have hm : xs.length ≠ a i := by omega
          have he : app (raw a) v = ⊤ := by
            have he := (cast a).constructor_dichotomy v i xs heval
            change app (raw a) v = (if xs.length = a i then v else ⊤) at he
            simpa only [ite_eq_right hm] using he
          have hh := app_mono (le_refl (raw a)) hl
          rw [he, hconstraints a ha] at hh
          exact ht (_root_.le_top.antisymm hh)
        have he : app (raw target) v = v :=
          (cast target).fixed_constructor v i xs (hlen.trans (hcompat i hall).symm) heval
        exact he.le.trans hl
      | @sup v w hv hw ihv ihw =>
        intro hl
        rw [raw_preservesJoin]
        exact sup_le (ihv (le_sup_left.trans hl)) (ihw (le_sup_right.trans hl))
    induction hraw : raw target using Quotient.inductionOn with | h g
    have h : app (ofCode g) (app (raw base) f) ≤ f := by
      apply context_le_of_constructor_joins (cast base)
        (fun args => aConstructor_head_trace_iff (Algebra.denote (generator base)) [f] args)
        hf (.appRight g .hole)
      intro v hv hl
      have hl : v ≤ f := hl.trans_eq hbase
      change app (ofCode g) v ≤ f
      have hh := hg v hv hl
      rw [hraw] at hh
      exact hh
    exact h
  simpa only [hbase] using hbound

end Hstar.Polynomial

namespace Hstar.Polynomial.Partial

open Observation (Behavior)
open Observation.Behavior

abbrev Signature (m : Nat) := Fin m → Option Nat

def complete {m : Nat} (s : Signature m) (fallback : Nat) : Fin m → Nat :=
  fun i => (s i).getD fallback

def term {m : Nat} (s : Signature m) : Term :=
  .comp (rawTerm (complete s 0)) (rawTerm (complete s 1))

def raw {m : Nat} (s : Signature m) : Behavior := Algebra.denote (term s)

theorem raw_def {m : Nat} (s : Signature m) :
    raw s = Algebra.comp (Polynomial.raw (complete s 0)) (Polynomial.raw (complete s 1)) := rfl

theorem raw_isClosure {m : Nat} (s : Signature m) : TypeConstruction.IsClosure (raw s) :=
  raw_comp_isClosure (complete s 0) (complete s 1)

theorem raw_fixed_iff {m : Nat} (s : Signature m) (f : Behavior) :
    app (raw s) f = f ↔ app (Polynomial.raw (complete s 0)) f = f ∧
      app (Polynomial.raw (complete s 1)) f = f := by
  rw [raw_def]
  exact (show TypeConstruction.IsClosure (Polynomial.raw (complete s 0)) from
    raw_closure _).comp_fixed_iff (raw_closure _) f

def meet {m : Nat} (s t : Signature m) : Signature m := fun i =>
  match s i, t i with
  | some a, some b => if a = b then some a else none
  | _, _ => none

private theorem raw_swap {m : Nat} (a b : Fin m → Nat) (x : Behavior) :
    app (Polynomial.raw a) (app (Polynomial.raw b) x) =
      app (Polynomial.raw b) (app (Polynomial.raw a) x) := by
  have h := congrArg (fun f => app f x) (raw_comp_comm a b)
  simpa only [Observation.Behavior.comp_apply] using h

theorem raw_comp_comm {m : Nat} (s t : Signature m) :
    Algebra.comp (raw s) (raw t) = Algebra.comp (raw t) (raw s) := by
  apply ext
  intro x
  simp only [raw_def, Observation.Behavior.comp_apply]
  rw [raw_swap (complete s 1) (complete t 0), raw_swap (complete s 0) (complete t 0),
    raw_swap (complete s 1) (complete t 1), raw_swap (complete s 0) (complete t 1)]

theorem raw_comp_isClosure {m : Nat} (s t : Signature m) :
    TypeConstruction.IsClosure (Algebra.comp (raw s) (raw t)) :=
  (raw_isClosure s).comp_of_commute (raw_isClosure t) (raw_comp_comm s t)

private theorem meet_complete_eq {m : Nat} (s t : Signature m) (i : Fin m) (n k : Nat)
    (hs₀ : complete s 0 i = n) (hs₁ : complete s 1 i = n)
    (ht₀ : complete t 0 i = n) (ht₁ : complete t 1 i = n) :
    complete (meet s t) k i = n := by
  cases hs : s i <;> cases ht : t i <;>
    simp_all [complete, meet] <;> omega

private theorem component_complete_eq {m : Nat} (s t : Signature m) (i : Fin m) (n k : Nat)
    (h₀ : complete (meet s t) 0 i = n) (h₁ : complete (meet s t) 1 i = n) :
    complete s k i = n ∧ complete t k i = n := by
  cases hs : s i with
  | none => simp [complete, meet, hs] at h₀ h₁; omega
  | some a =>
    cases ht : t i with
    | none => simp [complete, meet, ht] at h₀ h₁; omega
    | some b =>
      by_cases hab : a = b
      · subst b
        simp_all [complete, meet]
      · simp [complete, meet, hs, ht, hab] at h₀ h₁
        omega

theorem raw_meet_fixed_iff {m : Nat} (s t : Signature m) (f : Behavior) :
    app (raw (meet s t)) f = f ↔ app (raw s) f = f ∧ app (raw t) f = f := by
  constructor
  · intro hf
    obtain ⟨h₀, h₁⟩ := (raw_fixed_iff (meet s t) f).mp hf
    have htarget (a : Fin m → Nat)
        (h : ∀ i n, complete (meet s t) 0 i = n → complete (meet s t) 1 i = n → a i = n) :
        app (Polynomial.raw a) f = f := by
      apply raw_fixed_of_compatible_constraints (complete (meet s t) 0) a
        [complete (meet s t) 0, complete (meet s t) 1] f h₀
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact h₀
        · exact h₁
      · intro i hi
        exact h i _ rfl (hi _ (by simp))
    constructor
    · apply (raw_fixed_iff s f).mpr
      exact ⟨htarget _ (fun i n h₀ h₁ => (component_complete_eq s t i n 0 h₀ h₁).1),
        htarget _ (fun i n h₀ h₁ => (component_complete_eq s t i n 1 h₀ h₁).1)⟩
    · apply (raw_fixed_iff t f).mpr
      exact ⟨htarget _ (fun i n h₀ h₁ => (component_complete_eq s t i n 0 h₀ h₁).2),
        htarget _ (fun i n h₀ h₁ => (component_complete_eq s t i n 1 h₀ h₁).2)⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨hs₀, hs₁⟩ := (raw_fixed_iff s f).mp hs
    obtain ⟨ht₀, ht₁⟩ := (raw_fixed_iff t f).mp ht
    have htarget (k : Nat) : app (Polynomial.raw (complete (meet s t) k)) f = f := by
      apply raw_fixed_of_compatible_constraints (complete s 0) (complete (meet s t) k)
        [complete s 0, complete s 1, complete t 0, complete t 1] f hs₀
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact hs₀
        · exact hs₁
        · exact ht₀
        · exact ht₁
      · intro i hi
        exact meet_complete_eq s t i _ k rfl (hi _ (by simp))
          (hi _ (by simp)) (hi _ (by simp))
    exact (raw_fixed_iff (meet s t) f).mpr ⟨htarget 0, htarget 1⟩

/-- The exact meet rule for arbitrary finite partial signatures with the
same number of handler slots. -/
theorem raw_comp_eq_meet {m : Nat} (s t : Signature m) :
    Algebra.comp (raw s) (raw t) = raw (meet s t) := by
  apply (raw_comp_isClosure s t).eq_of_fixed_iff (raw_isClosure (meet s t))
  intro f
  rw [(raw_isClosure s).comp_fixed_iff (raw_isClosure t), raw_meet_fixed_iff]

/-- Total signatures are recovered exactly, with no wrapper or changed cast. -/
theorem raw_total {m : Nat} (a : Fin m → Nat) :
    raw (fun i => some (a i)) = Polynomial.raw a := by
  rw [raw_def]
  change Algebra.comp (Polynomial.raw a) (Polynomial.raw a) = _
  exact (show TypeConstruction.IsClosure (Polynomial.raw a) from raw_closure a).comp_self

def absent (m : Nat) : Signature m := fun _ => none

theorem raw_absent_fixed_iff (m : Nat) (f : Behavior) :
    app (raw (absent m)) f = f ↔ f = ⊥ ∨ f = ⊤ := by
  constructor
  · intro hf
    by_cases ht : f = ⊤
    · exact Or.inr ht
    apply Or.inl
    obtain ⟨h₀, h₁⟩ := (raw_fixed_iff (absent m) f).mp hf
    have hvalid : Valid (complete (absent m) 0) f := by
      by_contra hn
      exact ht (h₀.symm.trans ((cast _).rejects_invalid f hn))
    have hfinite : ∀ v, ConstructorJoin (complete (absent m) 0) v → v ≤ f → v ≤ ⊥ := by
      intro v hv
      induction hv with
      | bot => intro _; exact le_rfl
      | @head v i xs hlen heval =>
        intro hl
        have hm : xs.length ≠ complete (absent m) 1 i := by
          simp only [complete, absent, Option.getD_none] at hlen ⊢
          omega
        have he : app (Polynomial.raw (complete (absent m) 1)) v = ⊤ := by
          have he := (cast (complete (absent m) 1)).constructor_dichotomy v i xs heval
          change app (Polynomial.raw (complete (absent m) 1)) v = _ at he
          simpa only [ite_eq_right hm] using he
        have hh := app_mono (le_refl (Polynomial.raw (complete (absent m) 1))) hl
        rw [he, h₁] at hh
        exact False.elim (ht (_root_.le_top.antisymm hh))
      | @sup v w hv hw ihv ihw =>
        intro hl
        exact sup_le (ihv (le_sup_left.trans hl)) (ihw (le_sup_right.trans hl))
    have hbound := (cast (complete (absent m) 0)).le_of_constructor_joins hvalid
      (fun v hv hl => hfinite v hv (hl.trans_eq h₀))
    exact (h₀ ▸ hbound).antisymm _root_.bot_le
  · rintro (rfl | rfl)
    · rw [raw_def, Observation.Behavior.comp_apply]
      change app (cast (complete (absent m) 0)).raw
        (app (cast (complete (absent m) 1)).raw ⊥) = ⊥
      rw [(cast _).bot, (cast _).bot]
    · exact (raw_isClosure _).top_fixed

theorem raw_absent_eq_div (m : Nat) : raw (absent m) = div := by
  have hd : TypeConstruction.IsClosure div :=
    TypeConstruction.isClosure_of_extensive_idempotent le_div div_idempotent
  apply (raw_isClosure (absent m)).eq_of_fixed_iff hd
  intro f
  rw [raw_absent_fixed_iff, div_fixed_iff]

end Hstar.Polynomial.Partial
