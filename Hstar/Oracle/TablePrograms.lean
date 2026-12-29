module

public import Hstar.Oracle.RankedData
import Hstar.Oracle.CompletedOrder

/-! # Programs for relation tables

A collection closed under application and containing all finite programs
supports comparisons on generated data. One fold builds the equality
selector for the first argument before testing the second.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Ctx)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "J" => embed (Algebra.denote Term.j)
local notation "BOT" => embed (⊥ : Behavior)

/-- No closure under infinite joins or arbitrary subsets is assumed. -/
structure ClosedPrograms (M : Completion → Prop) : Prop where
  finite : ∀ b, M (embed b)
  ap : ∀ {x y}, M x → M y → M (app x y)

variable {M : Completion → Prop} {z s k x y : Completion}
local notation "L" => Enumerated.language z s (Splits.fold k)

namespace ClosedPrograms
variable (m : ClosedPrograms M)
include m

theorem compose (hx : M x) (hy : M y) : M (comp x y) := m.ap (m.ap (m.finite _) hx) hy

theorem pairing (hx : M x) (hy : M y) : M (pair x y) := m.ap (m.ap (m.finite _) hx) hy

theorem join (hx : M x) (hy : M y) : M (x ⊔ y) := by
  rw [← j_apply]
  exact m.ap (m.ap (m.finite _) hx) hy

theorem hd : M concrete.hd := m.ap (m.ap (m.finite _) (m.finite _)) (m.finite _)

theorem tl : M concrete.tl :=
  m.ap (m.ap (m.finite _) (m.finite _)) (m.ap (m.finite _) (m.finite _))

theorem push (hx : M x) (hy : M y) : M (concrete.push x y) :=
  m.ap (m.ap (m.finite _) (m.compose (m.finite _) hx)) hy

theorem field (a : Field L x) : M x := by
  induction a with
  | hd => exact m.hd
  | tail _ ih => exact m.compose ih m.tl

theorem fold (hk : M k) : M (Splits.fold k) :=
  m.ap (m.finite _) (m.ap (m.finite _) hk)

theorem binary (hz : M z) (hs : M s) (hk : M k) (d : Binary L (Splits.fold k) x) : M x := by
  induction d with
  | ignore => exact m.compose (m.finite _) hs
  | iterate _ ih => exact m.ap (m.ap (m.fold hk) (m.finite _)) ih
  | start _ ih => exact m.ap (m.ap (m.fold hk) (m.ap (m.finite _) hz)) ih

theorem datum (hz : M z) (hs : M s) (hk : M k) {Γ : Ctx}
    (d : Datum L (Splits.fold k) Γ x) : M x := by
  induction d with
  | here => exact m.hd
  | skip _ ih => exact m.compose ih m.tl
  | seed => exact m.ap (m.finite _) hz
  | next _ ih => exact m.compose hs ih
  | binary a _ _ i j =>
    exact m.ap (m.ap (m.finite _) (m.compose (m.binary hz hs hk a) i)) j

theorem shift (hx : M x) : M (Orbit.shift x) :=
  m.ap (m.ap (m.finite _) (m.finite _)) hx

theorem boxed : M box := m.ap (m.finite _) (m.finite _)

theorem enumeration (hz : M z) (hs : M s) : M (orbit z s) :=
  m.compose (m.ap m.boxed hz) (m.ap (m.finite _) (m.shift hs))

end ClosedPrograms

def nextProbe (k : Completion) :=
  comp (Orbit.shift k) (comp (Orbit.shift (app box BOT)) box)

theorem nextProbe_at (k p : Completion) :
    app (nextProbe k) p = Splits.inspect k BOT p := by
  simp only [nextProbe, comp_apply, Orbit.shift, tran_apply]
  rfl

def equalityTest (k : Completion) :=
  app (concrete.foldWith (Splits.fold k) (app K (Splits.probe k 0))
    (comp K (nextProbe k))) BOT

theorem equalityTest_at (h : Splits z s k) (n : ℕ) :
    app (equalityTest k) (run z s n) = Splits.probe k n := by
  induction n with
  | zero => rw [equalityTest, run, h.isFold.seed, k_apply]
  | succ n ih =>
    unfold equalityTest at *
    rw [run, h.isFold.next, ih, comp_apply, k_apply, nextProbe_at]
    rfl

theorem equalityTest_zero (h : Splits z s k) (hx : Data z s x) (hy : Data z s y) :
    app (app (equalityTest k) x) y = BOT ↔ x ≠ y := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨i,rfl⟩ := hy
  rw [equalityTest_at h, h.probe_run, ne_eq, h.injective.eq_iff]
  split
  · next e =>
      exact iff_of_false (fun he => Plotkin.idB_ne_bot (embedding.injective he))
        (fun hn => hn e)
  exact iff_of_true rfl (by assumption)

theorem ClosedPrograms.test (m : ClosedPrograms M) (hk : M k) : M (equalityTest k) := by
  have init : M (Splits.probe k 0) :=
    m.compose (m.compose (m.ap m.boxed (m.finite _)) (m.ap m.boxed (m.finite _))) hk
  have next : M (nextProbe k) :=
    m.compose (m.shift hk) (m.compose (m.shift (m.ap m.boxed (m.finite _))) m.boxed)
  exact m.ap (m.ap (m.ap (m.fold hk) (m.ap (m.finite _) init))
    (m.compose (m.finite _) next)) (m.finite _)

end Hstar.Observation.Completion.Reflection
