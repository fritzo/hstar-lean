module

public import Hstar.Head.Exposure
public import Hstar.Semi.Candidate
import Mathlib.Data.List.OfFn

/-!
# SEMI repair from finite head information

Every observable input is raised to at least I by the elementary head
checker, hence also by the independent SEMI candidate. The proof uses only
the uniform head bound and arity checks, independently of the A generators.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem power_mono {f g : Behavior} (h : f ≤ g) (n : Nat) : power f n ≤ power g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Algebra.comp_mono h ih

theorem push_le_lower : push ≤ lower := by
  apply Algebra.le_of_app_le
  intro x
  change app push x ≤ app lower x
  rw [push_apply, lower_apply]
  exact app_mono le_rfl _root_.bot_le

theorem headCheck_lower_power (n : Nat) : app headCheck (power lower (n + 1)) = ⊤ := by
  have h := app_mono (le_refl headCheck) (power_mono push_le_lower (n + 1))
  rw [headCheck_push_power] at h
  exact h.antisymm' _root_.le_top

theorem identity_le_headCheck_raise_power (n : Nat) :
    Algebra.denote (.identity : Term) ≤ app headCheck (power raise n) := by
  cases n with
  | zero => exact headCheck_identity.ge
  | succ n => rw [headCheck_raise_power]; exact _root_.le_top

theorem identity_le_headCheck_lower_power (n : Nat) :
    Algebra.denote (.identity : Term) ≤ app headCheck (power lower n) := by
  cases n with
  | zero => exact headCheck_identity.ge
  | succ n => rw [headCheck_lower_power]; exact _root_.le_top

theorem lower_raise_power_cancel (n m : Nat) :
    Algebra.comp (power lower n) (power raise (n + m)) = power raise m := by
  apply ext
  intro x
  rw [comp_apply, power_apply, power_apply, power_apply,
    Function.iterate_add_apply, Function.LeftInverse.iterate lower_raise n]

theorem lower_power_raise_cancel (n m : Nat) :
    Algebra.comp (power lower (n + m)) (power raise n) = power lower m := by
  apply ext
  intro x
  rw [comp_apply, power_apply, power_apply, power_apply, Nat.add_comm n m,
    Function.iterate_add_apply, Function.LeftInverse.iterate lower_raise n]

theorem identity_le_headCheck_shape (n k : Nat) :
    Algebra.denote (.identity : Term) ≤
      app headCheck (Algebra.comp (power lower k) (power raise n)) := by
  rcases Nat.le_total n k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [lower_power_raise_cancel]
    exact identity_le_headCheck_lower_power m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [lower_raise_power_cancel]
    exact identity_le_headCheck_raise_power m

theorem headCheck_absorb {f g : Behavior} (h : g ≤ app headCheck f) :
    app headCheck g ≤ app headCheck f :=
  (app_mono le_rfl h).trans_eq (closure_idempotent headStep f)

theorem applyList_top_iterate (f : Behavior) (n : Nat) :
    applyList f (List.replicate n ⊤) = (app lower)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, applyList, ih, Function.iterate_succ_apply, lower_apply]

theorem applyList_raise_replicate (n m : Nat) (x marker : Behavior) :
    applyList ((app raise)^[n + m] x) (List.replicate n marker) = (app raise)^[m] x := by
  induction n with
  | zero => simp only [Nat.zero_add, List.replicate_zero, applyList]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, Function.iterate_succ_apply',
      List.replicate_succ, applyList]
    change applyList (app (app (Algebra.denote .k) ((app raise)^[n + m] x)) marker)
      (List.replicate n marker) = _
    rw [k_apply, ih]

theorem applyList_head_top (f x : Behavior) (n : Nat) :
    applyList f (List.ofFn (Fin.cases x (fun _ : Fin n => (⊤ : Behavior)))) =
      (app lower)^[n] (app f x) := by
  rw [List.ofFn_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, List.ofFn_const, applyList]
  exact applyList_top_iterate _ _

/-- The head-bound argument, specialized to the distinguished first input. -/
theorem head_shape_le_raise_iterate (f : Behavior) (n k : Nat)
    (h : ∀ env : Fin (n + 1) → Behavior,
      applyList (env 0) (List.replicate k ⊥) ≤ applyList f (List.ofFn env)) :
    Algebra.comp (power lower k) (power raise n) ≤ (app raiseAction)^[n + k] f := by
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp (power lower k) (power raise n)) x ≤
    app ((app raiseAction)^[n + k] f) x
  rw [comp_apply, power_apply, power_apply, raiseAction_iterate_at]
  have hx := h (Fin.cases ((app raise)^[n + k] x) (fun _ => ⊤))
  rw [Fin.cases_zero, applyList_head_top] at hx
  have hout := applyList_mono hx (List.replicate k ⊤)
  rw [Nat.add_comm n k, applyList_raise_replicate, applyList_top_iterate,
    applyList_top_iterate, ← Function.iterate_add_apply, Nat.add_comm k n] at hout
  exact hout

theorem headCheck_repair_of_converges {t : Code} (ht : Converges t) :
    Algebra.denote (.identity : Term) ≤ app headCheck (ofCode t) := by
  obtain ⟨n, htop | ⟨i, k, hvar⟩⟩ := converges_head_bound ht
  · have hb : ⊤ ≤ (app raiseAction)^[n] (ofCode t) := by
      apply Algebra.le_of_app_le
      intro x
      change app ⊤ x ≤ app ((app raiseAction)^[n] (ofCode t)) x
      rw [top_apply, raiseAction_iterate_at]
      have hx := htop (Fin.cases ((app raise)^[n] x) (fun _ => ⊤))
      rw [applyList_head_top] at hx
      exact hx
    exact _root_.le_top.trans (hb.trans (raise_iterate_le_headCheck (le_headCheck _) n))
  · revert hvar
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hvar
      have hb := head_shape_le_raise_iterate (ofCode t) n k hvar
      exact (identity_le_headCheck_shape n k).trans
        (headCheck_absorb (hb.trans (raise_iterate_le_headCheck (le_headCheck _) (n + k))))
    · intro hvar
      have hb : ⊤ ≤ (app raiseAction)^[n] (ofCode t) := by
        apply Algebra.le_of_app_le
        intro x
        change app ⊤ x ≤ app ((app raiseAction)^[n] (ofCode t)) x
        rw [top_apply, raiseAction_iterate_at]
        have hx := hvar (Fin.cases ((app raise)^[n] x) (fun _ => ⊤))
        rw [Fin.cases_succ, applyList_top, applyList_head_top] at hx
        exact hx
      exact _root_.le_top.trans (hb.trans (raise_iterate_le_headCheck (le_headCheck _) n))

/-- The elementary checker repairs every input other than BOT. -/
theorem headCheck_repair {f : Behavior} (hf : f ≠ ⊥) :
    Algebra.denote (.identity : Term) ≤ app headCheck f := by
  induction f using Quotient.inductionOn with | h f
  change ofCode f ≠ ⊥ at hf
  change Algebra.denote (.identity : Term) ≤ app headCheck (ofCode f)
  apply headCheck_repair_of_converges
  by_contra hn
  exact hf (sound ((equiv_bot_iff f).mpr hn))

/-- The independent SEMI candidate repairs every input other than BOT. -/
theorem semiCandidate_repair {f : Behavior} (hf : f ≠ ⊥) :
    Algebra.denote (.identity : Term) ≤ app semiCandidate f :=
  (headCheck_repair hf).trans (app_mono headCheck_le_semiCandidate le_rfl)

theorem semiCandidate_eq_identity_of_le {f : Behavior} (hf : f ≠ ⊥)
    (hle : f ≤ Algebra.denote .identity) : app semiCandidate f = Algebra.denote .identity :=
  ((app_mono le_rfl hle).trans_eq semiCandidate_identity).antisymm (semiCandidate_repair hf)

end Hstar.Observation.Behavior
