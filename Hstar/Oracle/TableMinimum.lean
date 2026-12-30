module

import Mathlib.Data.Fintype.Card
public import Hstar.Oracle.TableLaws

/-! # A lower bound for every single-conclusion basis over the nine laws
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
open Law

namespace LowerBound

def bitNumber : Law → ℕ
  | extensive => 0
  | reductive => 1
  | idem => 2
  | joinCompatible => 3
  | meetCompatible => 4
  | preservesJoin => 5
  | preservesMeet => 6
  | strict => 7
  | total => 8

def has (x : ℕ) (l : Law) := x.testBit (bitNumber l) = true

private def good (n : ℕ) : Prop :=
  (has n extensive → has n total) ∧
  (has n reductive → has n strict) ∧
  (has n extensive → has n reductive → has n idem) ∧
  (has n joinCompatible → has n idem) ∧
  (has n meetCompatible → has n idem) ∧
  (has n idem → has n preservesJoin → has n joinCompatible) ∧
  (has n idem → has n preservesMeet → has n meetCompatible) ∧
  (has n extensive → has n idem → has n joinCompatible) ∧
  (has n reductive → has n idem → has n meetCompatible) ∧
  (has n reductive → has n joinCompatible → has n preservesJoin) ∧
  (has n reductive → has n joinCompatible → has n preservesMeet) ∧
  (has n reductive → has n preservesJoin → has n idem) ∧
  (has n reductive → has n joinCompatible → has n total → has n extensive) ∧
  (has n extensive → has n meetCompatible → has n preservesMeet) ∧
  (has n extensive → has n meetCompatible → has n preservesJoin) ∧
  (has n extensive → has n preservesMeet → has n idem) ∧
  (has n extensive → has n meetCompatible → has n strict → has n reductive)

set_option synthInstance.maxSize 512 in
private instance (n : ℕ) : Decidable (good n) := by unfold good has; infer_instance

private theorem correct {n : ℕ} : good n ↔ Closed (has n) := by
  constructor
  · rintro ⟨et',dz',edi',ui',mi',iju',iam',eiu',dim',duj',dua',dji',dute',ema',emj',eai',emzd'⟩
    exact ⟨et',dz',edi',ui',mi',iju',iam',eiu',dim',duj',dua',dji',dute',ema',emj',eai',emzd'⟩
  exact fun h => ⟨h.et,h.dz,h.edi,h.ui,h.mi,h.iju,h.iam,h.eiu,h.dim,h.duj,h.dua,h.dji,h.dute,h.ema,h.emj,h.eai,h.emzd⟩

def mark (i : Fin 17) : ℕ := match i.val with
  | 0 => 387
  | 1 => 222
  | 2 => 190
  | 3 => 510
  | 4 => 317
  | 5 => 349
  | 6 => 509
  | 7 => 226
  | 8 => 353
  | 9 => 261
  | 10 => 134
  | 11 => 1
  | 12 => 2
  | 13 => 36
  | 14 => 68
  | 15 => 8
  | _ => 16

private def patch : ℕ → ℕ
  | 1 => 257
  | 2 => 130
  | 8 => 12
  | 16 => 20
  | 36 => 44
  | 68 => 84
  | 134 => 150
  | 158 => 254
  | 162 => 254
  | 190 => 254
  | 222 => 254
  | 226 => 254
  | 261 => 269
  | 285 => 381
  | 317 => 381
  | 321 => 381
  | 349 => 381
  | 353 => 381
  | n => n

theorem fails (i : Fin 17) : ¬ Closed (has (mark i)) := by
  have e : ∀ j, ¬ good (mark j) := by decide +kernel
  exact fun h => e i (correct.mpr h)

private def passes (x y : ℕ) :=
  let z := patch (x &&& y)
  good z ∧ (x &&& y) &&& z = x &&& y ∧ z &&& (x ||| y) = z

private instance (x y : ℕ) : Decidable (passes x y) := by
  unfold passes
  infer_instance

private theorem verify : ∀ i j, i ≠ j → passes (mark i) (mark j) := by
  decide +kernel

theorem between {i j : Fin 17} (d : i ≠ j) :
    ∃ t, Closed t ∧ (∀ l, has (mark i) l → has (mark j) l → t l) ∧
      (∀ l, t l → has (mark i) l ∨ has (mark j) l) := by
  obtain ⟨v,h,u⟩ := verify i j d
  refine ⟨_,correct.mp v,?_,?_⟩
  · intro l a b
    have e := congrArg (fun x => Nat.testBit x (bitNumber l)) h
    unfold has at *
    simpa only [Nat.testBit_and,a,b,Bool.true_and] using e
  intro l a
  have e := congrArg (fun x => Nat.testBit x (bitNumber l)) u
  unfold has at *
  simpa only [Nat.testBit_and,Nat.testBit_or,a,Bool.true_and,Bool.or_eq_true] using e

end LowerBound

/-- A presentation uses no auxiliary atoms. Each of its n rules has
an arbitrary set of hypotheses and a single conclusion. -/
def Presents {n : ℕ} (p : Fin n → Law → Prop) (q : Fin n → Law) :=
  ∀ t : Law → Prop, Closed t ↔ ∀ j, (∀ l, p j l → t l) → t (q j)

open LowerBound

theorem minimum {n : ℕ} {p : Fin n → Law → Prop} {q : Fin n → Law}
    (h : Presents p q) : 17 ≤ n := by
  have e (i : Fin 17) : ∃ j, (∀ l, p j l → has (mark i) l) ∧ ¬ has (mark i) (q j) := by
    have a := mt (h _).mpr (fails i)
    obtain ⟨j,u⟩ := not_forall.mp a
    exact ⟨j,Classical.not_imp.mp u⟩
  let k := fun i => (e i).choose
  have prop (i) : (∀ l, p (k i) l → has (mark i) l) ∧ ¬ has (mark i) (q (k i)) :=
    (e i).choose_spec
  have inj : Function.Injective k := by
    intro i j g
    by_contra d
    obtain ⟨t,u,a,b⟩ := between d
    have s := prop i
    rw [g] at s
    have r := (h t).mp u (k j) fun l v => a l (s.1 l v) ((prop j).1 l v)
    exact (b _ r).elim s.2 (prop j).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k inj

end Hstar.Observation.Completion.TableLaws
