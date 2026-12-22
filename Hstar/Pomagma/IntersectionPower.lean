module

public import Hstar.Pomagma.CompletedBoundedIntersection
public import Hstar.Diffusion.LeafEdit
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedTypes

/-! # Binary iteration for lowering curried intersection to SKJ -/

@[expose] public section

namespace Hstar.Pomagma.Completed.Lowering

open Observation Completion

noncomputable def sem (t : Term) : Completion := embed (Algebra.denote t)

theorem sem_app (t u : Term) : sem (.app t u) = app (sem t) (sem u) :=
  (app_embed _ _).symm

/-- S (K S) K avoids expanding a bracket abstraction at every digit. -/
def shortB : Term := .app (.app .s (.app .k .s)) .k

def compose (t u : Term) : Term := .app (.app shortB t) u

def shortC : Term := .app (.app .s (compose shortB .s)) (.app .k .k)

theorem sem_shortB : sem shortB = sem .b := by
  apply ext_app
  intro f
  apply ext_app
  intro g
  apply ext_app
  intro x
  simp only [shortB, sem_app]
  simp only [sem, Completion.subs_apply, Completion.k_apply, b_eval]

theorem sem_comp (t u : Term) : sem (compose t u) = comp (sem t) (sem u) := by
  rw [compose, sem_app, sem_app, sem_shortB]
  rfl

theorem sem_shortC : sem shortC = sem .c := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  apply ext_app
  intro y
  simp only [shortC, sem_app, sem_comp, sem_shortB]
  simp only [sem, Completion.subs_apply, Completion.k_apply, Completion.comp_apply,
    b_eval, Completion.tran_apply]

def double : Term := .app (.app .s shortB) .identity

theorem double_apply (f x : Completion) :
    app (app (sem double) f) x = app f (app f x) := by
  simp only [double, sem_app, sem_shortB]
  simp only [sem, Completion.subs_apply, Completion.identity_apply, b_eval]

/-- A Church numeral, adding one copy of a fixed expression per binary digit. -/
def numeral (n : Nat) : Term :=
  if n = 0 then .app .k .identity else
    let twice := compose double (numeral (n / 2))
    if n % 2 = 0 then twice else .app (.app .s shortB) twice
termination_by n
decreasing_by omega

theorem numeral_apply (n : Nat) (f x : Completion) :
    app (app (sem (numeral n)) f) x = (app f)^[n] x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [numeral]
    split
    · subst n
      rw [sem_app, sem, Completion.k_apply, sem, Completion.identity_apply]
      rfl
    · let half := numeral (n / 2)
      have he (z : Completion) :
          app (app (sem (compose double half)) f) z =
            (app f)^[n / 2 + n / 2] z := by
        rw [sem_comp, Completion.comp_apply, double_apply,
          Function.iterate_add_apply]
        unfold half
        rw [ih _ (by omega), ih _ (by omega)]
      dsimp only
      split
      · rw [he, show n / 2 + n / 2 = n by omega]
      · rw [sem_app, sem_app, sem, Completion.subs_apply, sem_shortB, sem, b_eval, he]
        rw [← Function.iterate_succ_apply' (app f), show (n / 2 + n / 2).succ = n by omega]

/-- λc f. B (numeral n (B c (J I f))) c. Both operands occur once
in a fully applied program, independently of n. -/
def kernel (n : Nat) : Term :=
  .app (.app .s (compose shortB (.app shortC shortB)))
    (compose (.app shortB (numeral n)) (compose (.app (.app shortC shortB) (.app .j .identity)) shortB))

theorem kernel_apply (n : Nat) (c f : Completion) :
    app (app (sem (kernel n)) c) f = rounds c f n := by
  apply ext_app
  intro x
  have he (i : Nat) :
      (app (comp c (sem .identity ⊔ f)))^[i] (app c x) = app (rounds c f i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, rounds, Completion.comp_apply _ (rounds c f i)]
      rfl
  unfold kernel
  simp only [sem_comp, sem_app, sem_shortB, sem_shortC]
  simp only [sem, Completion.subs_apply, Completion.comp_apply,
    Completion.tran_apply, b_eval, Completion.j_apply]
  exact (numeral_apply n (comp c (sem .identity ⊔ f)) (app c x)).trans (he n)

private theorem numeral_size {n digits : Nat} (h : n < 2 ^ digits) :
    (numeral n).appCount ≤ 3 + 17 * digits := by
  induction digits generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    rw [this, numeral, ite_eq_left rfl]
    decide
  | succ digits ih =>
    rw [pow_succ] at h
    have hh := ih (n := n / 2) (by omega)
    rw [numeral]
    split
    · simp only [Term.identity, Term.appCount]
      omega
    · dsimp only
      split <;> simp only [compose, double, shortB, Term.identity, Term.appCount] <;> omega

/-- The bound counts raw SKJ applications, excluding the two operands. -/
theorem kernel_size {n digits : Nat} (h : n < 2 ^ digits) :
    (kernel n).appCount ≤ 64 + 17 * digits := by
  have := numeral_size h
  simp only [kernel, compose, shortC, shortB, Term.identity, Term.appCount]
  omega

end Hstar.Pomagma.Completed.Lowering
