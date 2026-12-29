module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Conditional order as absence of an equation solution

A single unary judgment can express comparison on the solutions of another
comparison. A counterexample carries the input and one separating observer.
All constructions on the programs are finite, even when the observer exists
only in the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

/-- At no input do the two projections agree. -/
def NoRoot (e : Completion) :=
  ∀ x, app hd (app e x) ≠ app tl (app e x)

theorem noRoot_push (f g : Completion) :
    NoRoot (concrete.push f g) ↔ ∀ x, app f x ≠ app g x := by
  simp only [NoRoot, push_at, hd_pair, tl_pair]

/-- One observer witnesses failure of order. -/
theorem separated_iff (x y : Completion) :
    (∃ p, app p x = TOP ∧ app p y = BOT) ↔ ¬ x ≤ y := by
  refine ⟨?_, fun h => ⟨annihilator y, annihilator_apply_of_not_le h,
    annihilator_apply_of_le le_rfl⟩⟩
  rintro ⟨p,hx,hy⟩ h
  have bad := hx.ge.trans ((app_mono le_rfl h).trans_eq hy)
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) bad))

/-- Test both sides with the same observer in the tail of the input. -/
def probe (f g : Completion) := concrete.push
  (app (app S tl) (comp f hd)) (app (app S tl) (comp g hd))

theorem probe_at (f g w : Completion) :
    app (probe f g) w = pair (app (app tl w) (app f (app hd w)))
      (app (app tl w) (app g (app hd w))) := by
  simp only [probe, push_at, subs_apply, comp_apply]

theorem not_le_iff (f g x : Completion) :
    ¬ app f x ≤ app g x ↔ ∃ y, app (probe f g) (pair x y) = pair TOP BOT := by
  simp only [probe_at, hd_pair, tl_pair, Cut.OpenModel.pair_eq, separated_iff]

/-- Universal Horn consequence over completed inputs. -/
def Entails (a b f g : Completion) :=
  ∀ x, app a x ≤ app b x → app f x ≤ app g x

/-- Pair the premise with the separating experiment on the conclusion. -/
def counterexample (a b f g : Completion) :=
  concrete.push (concrete.push (comp (a ⊔ b) hd) (probe f g))
    (concrete.push (comp b hd) (app K (pair TOP BOT)))

theorem counterexample_at (a b f g w : Completion) :
    app hd (app (counterexample a b f g) w) = app tl (app (counterexample a b f g) w) ↔
      app a (app hd w) ≤ app b (app hd w) ∧
      app (app tl w) (app f (app hd w)) = TOP ∧
      app (app tl w) (app g (app hd w)) = BOT := by
  simp only [counterexample, push_at, hd_pair, tl_pair, probe_at, Cut.OpenModel.pair_eq, comp_apply,
    k_apply, sup_app, sup_eq_right]

theorem entails_iff (a b f g : Completion) :
    Entails a b f g ↔ NoRoot (counterexample a b f g) := by
  constructor
  · intro h w hw
    obtain ⟨prem,hp⟩ := (counterexample_at _ _ _ _ _).mp hw
    exact (separated_iff _ _).mp ⟨_,hp⟩ (h _ prem)
  intro h x hx
  by_contra hn
  obtain ⟨p,hp⟩ := (separated_iff _ _).mpr hn
  apply h (pair x p)
  rw [counterexample_at, hd_pair, tl_pair]
  exact ⟨hx,hp⟩

theorem order_iff (f g : Completion) :
    f ≤ g ↔ NoRoot (concrete.push (probe f g) (app K (pair TOP BOT))) := by
  rw [noRoot_push]
  constructor
  · intro h w hw
    rw [probe_at, k_apply, Cut.OpenModel.pair_eq] at hw
    exact (separated_iff _ _).mp ⟨_,hw⟩ (app_mono h le_rfl)
  intro h
  apply le_of_app_le
  intro x
  by_contra hn
  obtain ⟨y,hy⟩ := (not_le_iff _ _ _).mp hn
  exact h (pair x y) (hy.trans (k_apply _ _).symm)

end Hstar.Observation.Completion.Reflection
