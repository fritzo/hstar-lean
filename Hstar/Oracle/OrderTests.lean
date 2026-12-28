module

public import Hstar.Oracle.ExplicitMath
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.Transfer

/-! # Order tests on pairs of pure programs

An arbitrary intersection of such tests still has one comparison as a name.
The choice of this name is a semantic operation. A uniform combinator even
for the arrow into the empty relation is impossible.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.OrderTests
open ClosedLambda
open SystemF.Certificate (Rel)
open PartrecCompiler (encodeTerm encodeTerm_injective num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "G" => embed natGuard

structure Test where
  lhs : Completion
  rhs : Completion

def read (f : Completion) (x y : Behavior) := app (app f (embed x)) (embed y)
def Test.holds (p : Test) : Rel := fun x y => read p.lhs x y ≤ read p.rhs x y
def Named (r : Rel) := ∃ p : Test, ∀ x y, p.holds x y ↔ r x y

def triv : Test := ⟨BOT,BOT⟩

private def index (x : Behavior) := encodeTerm (termOf x)

private theorem index_inj : Function.Injective index := by
  intro x y h
  exact (denote_termOf x).symm.trans
    ((congrArg (Algebra.denote (D := Behavior)) (encodeTerm_injective h)).trans (denote_termOf y))

private def key (x y : Behavior) := Nat.pair (index x) (index y)

private theorem key_inj {a b x y : Behavior} (h : key a b = key x y) : a = x ∧ b = y := by
  obtain ⟨i,j⟩ := Nat.pair_eq_pair.mp h
  exact ⟨index_inj i,index_inj j⟩

/-- Curry the index last and guard it by the Scott numeral test. -/
def collectBody : Behavior :=
  lam3 (cst natGuard ⋆ (cst (Algebra.denote Term.c) ⋆
    (cst (Algebra.denote Term.c) ⋆ v2 ⋆ v1) ⋆ v0))

def collect (f : ℕ → Completion) :=
  app (embed collectBody) (familyOf DiscreteTestable.nat f)

local notation "C" => embed (Algebra.denote Term.c)

def rows (u x y : Completion) := app (app C (app (app C u) x)) y

theorem collect_eq (f : ℕ → Completion) (x y : Behavior) :
    read (collect f) x y =
      app G (rows (familyOf DiscreteTestable.nat f) (embed x) (embed y)) := by
  unfold read collect rows
  generalize familyOf DiscreteTestable.nat f = u
  approximate_completion
  unfold collectBody
  beta

theorem rows_apply (f : ℕ → Completion) (x y : Behavior) (n : ℕ) :
    app (rows (familyOf DiscreteTestable.nat f) (embed x) (embed y)) (embed (num n)) =
      read (f n) x y := by
  rw [rows, tran_apply, tran_apply, ← Reach.numeral_eq]
  exact congrArg (fun t => read t x y) (familyOf_encode DiscreteTestable.nat f n)

def sequence (p : ℕ → Test) : Test :=
  ⟨collect (fun n => (p n).lhs),collect (fun n => (p n).rhs)⟩

theorem sequence_iff (p : ℕ → Test) (x y : Behavior) :
    (sequence p).holds x y ↔ ∀ n, (p n).holds x y := by
  simp only [Test.holds, sequence, collect_eq, natGuard_le, rows_apply]

/-- Each excluded pair can choose a different witness against it. -/
theorem separation (r : Rel)
    (h : ∀ x y, ¬ r x y → ∃ p : Test, (∀ a b, r a b → p.holds a b) ∧ ¬ p.holds x y) :
    Named r := by
  classical
  have hn (n : ℕ) : ∃ p : Test, (∀ a b, r a b → p.holds a b) ∧
      (∀ x y, key x y = n → ¬ r x y → ¬ p.holds x y) := by
    by_cases e : ∃ x y, key x y = n ∧ ¬ r x y
    · obtain ⟨x,y,rfl,he⟩ := e
      obtain ⟨p,hp,hxy⟩ := h x y he
      refine ⟨p,hp,fun a b eq _ => ?_⟩
      obtain ⟨rfl,rfl⟩ := key_inj eq
      exact hxy
    exact ⟨triv,fun _ _ _ => le_rfl, fun x y he hr => (e ⟨x,y,he,hr⟩).elim⟩
  choose p hp using hn
  refine ⟨sequence p, fun x y => ?_⟩
  rw [sequence_iff]
  exact ⟨fun hxy => by_contra fun e => (hp _).2 x y rfl e (hxy _),
    fun hr n => (hp n).1 x y hr⟩

theorem intersection {ι : Type} (r : ι → Rel) (h : ∀ i, Named (r i)) :
    Named (fun x y => ∀ i, r i x y) := by
  apply separation
  intro x y he
  obtain ⟨i,hi⟩ := not_forall.mp he
  obtain ⟨p,hp⟩ := h i
  exact ⟨p, fun a b hr => (hp _ _).mpr (hr i), mt (hp _ _).mp hi⟩

/-- Precompose both arguments of a comparison with evaluation. -/
def applyBody : Behavior := lam5 (v4 ⋆ (v1 ⋆ v3) ⋆ (v0 ⋆ v2))

def atArgs (u : Completion) (x y : Behavior) :=
  app (app (app (embed applyBody) u) (embed x)) (embed y)

theorem atArgs_apply (u : Completion) (x y f g : Behavior) :
    read (atArgs u x y) f g = read u (Behavior.app f x) (Behavior.app g y) := by
  unfold read atArgs
  rw [← app_embed, ← app_embed]
  approximate_completion
  unfold applyBody
  beta

theorem arrow (r : Rel) {s : Rel} (hs : Named s) :
    Named (SystemF.Certificate.arrow r s) := by
  obtain ⟨p,hp⟩ := hs
  apply separation
  intro f g h
  change ¬ ∀ x y, r x y → s (Behavior.app f x) (Behavior.app g y) at h
  push Not at h
  obtain ⟨x,y,hxy,he⟩ := h
  let q : Test := ⟨atArgs p.lhs x y, atArgs p.rhs x y⟩
  have e (a b : Behavior) : q.holds a b ↔ s (Behavior.app a x) (Behavior.app b y) := by
    rw [← hp]
    simp only [q, Test.holds, atArgs_apply]
  exact ⟨q,fun a b hab => (e _ _).mpr (hab x y hxy), mt (e _ _).mp he⟩

/-- Use a constant comparison to represent truth independently of both inputs. -/
def gate (u : Completion) : Test := ⟨TOP,app K (app K u)⟩

theorem gate_iff (u : Completion) (x y : Behavior) : (gate u).holds x y ↔ TOP ≤ u := by
  simp only [gate, Test.holds, read, top_apply, k_apply]

/-- The value of an order test along a chain is closed under its limit. -/
theorem closed_chain (f g : Completion) (x : ℕ → Completion) (hx : Monotone x)
    (h : ∀ n, app f (x n) ≤ app g (x n)) : app f (⨆ n, x n) ≤ app g (⨆ n, x n) :=
  app_chain f x hx _ fun n => (h n).trans (app_mono le_rfl (le_iSup x n))

/-- No two continuous outputs can even report whether the arrow from this
one-parameter family into the empty relation contains the bottom pair. -/
theorem no_arrow_program :
    ¬ ∃ f g, ∀ u, app f u ≤ app g u ↔
      SystemF.Certificate.arrow (gate u).holds (fun _ _ => False) ⊥ ⊥ := by
  rintro ⟨f,g,h⟩
  obtain ⟨x,hx,hn,ht⟩ := not_compact_top
  have hp (n : ℕ) : app f (embed (x n)) ≤ app g (embed (x n)) := by
    apply (h _).mpr
    intro a b hab
    exact hn n (le_antisymm _root_.le_top ((embed_le_iff _ _).mp
      ((gate_iff _ _ _).mp hab)))
  have e := closed_chain f g (fun n => embed (x n))
    (fun _ _ h => (embed_le_iff _ _).mpr (hx h)) hp
  rw [ht] at e
  exact (h _).mp e ⊥ ⊥ ((gate_iff _ _ _).mpr le_rfl)

end Hstar.Observation.Completion.OrderTests
