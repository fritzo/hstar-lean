module

public import Hstar.SearchObservers
import Mathlib.Data.Fin.SuccPred

/-!
# Occurrence pruning justified by checked binding contracts

`TypedOccurrence` checks each fixed function on an argument path using its
domain and result annotations. An unapplied lambda extends the environment
by `any`, since its argument is unrestricted in behavior equality. `bind`
instead checks its actual argument and uses that argument's contract.
`observe` enters a continuation lambda with the domain certified by its
observer, without asserting equality of the lambda outside that domain.
Erasure produces the scoped occurrence syntax and its ordinary compiler.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

inductive TypedOccurrence : Nat → Nat → Type where
  | hole {n : Nat} : TypedOccurrence n n
  | appLeft {n m : Nat} : TypedOccurrence n m → BindingExpr n → TypedOccurrence n m
  | appRight {n m : Nat} : BindingType → BindingType → BindingExpr n →
      TypedOccurrence n m → TypedOccurrence n m
  | joinLeft {n m : Nat} : TypedOccurrence n m → BindingExpr n → TypedOccurrence n m
  | joinRight {n m : Nat} : BindingExpr n → TypedOccurrence n m → TypedOccurrence n m
  | lam {n m : Nat} : TypedOccurrence (n + 1) m → TypedOccurrence n m
  | kon {n m : Nat} : TypedOccurrence n m → TypedOccurrence n m
  | bind {n m : Nat} : BindingType → BindingExpr n →
      TypedOccurrence (n + 1) m → TypedOccurrence n m
  | observe {n m : Nat} : BindingType → ObserverExpr n →
      TypedOccurrence (n + 1) m → TypedOccurrence n m

namespace TypedOccurrence

def erase {n m : Nat} : TypedOccurrence n m → LambdaKappa.Occurrence n m
  | .hole => .hole
  | .appLeft c x => .appLeft c.erase x.erase
  | .appRight _ _ f c => .appRight f.erase c.erase
  | .joinLeft c x => .joinLeft c.erase x.erase
  | .joinRight x c => .joinRight x.erase c.erase
  | .lam c => .lam c.erase
  | .kon c => .kon c.erase
  | .bind _ x c => .bind x.erase c.erase
  | .observe _ f c => .observe f.erase c.erase

def pathTest {n m : Nat} (Γ : Fin n → BindingType) : TypedOccurrence n m → Bool
  | .hole => true
  | .appLeft c _ | .joinLeft c _ | .joinRight _ c | .kon c => c.pathTest Γ
  | .appRight domain result f c => f.check Γ (.hom domain result) && c.pathTest Γ
  | .lam c => c.pathTest (Fin.cases .any Γ)
  | .bind domain x c => x.check Γ domain && c.pathTest (Fin.cases domain Γ)
  | .observe domain f c => f.check Γ domain && c.pathTest (Fin.cases domain Γ)

theorem pathTest_sound {n m : Nat} (c : TypedOccurrence n m)
    (Γ : Fin n → BindingType) (h : c.pathTest Γ = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) : c.erase.AdditiveAt env := by
  induction c with
  | hole => trivial
  | appLeft c x ih | joinLeft c x ih | joinRight x c ih | kon c ih => exact ih Γ h env he
  | appRight domain result f c ih =>
    obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(f.check_sound Γ (.hom domain result) hf env he).1, ih Γ hc env he⟩
  | lam c ih =>
    intro x
    change c.pathTest (Fin.cases BindingType.any Γ) = true at h
    exact ih (Fin.cases .any Γ) h (Fin.cases x env)
      (fun v => Fin.cases trivial (fun i => he i) v)
  | bind domain x c ih =>
    obtain ⟨hx, hc⟩ := Bool.and_eq_true_iff.mp h
    change c.erase.AdditiveAt (Fin.cases (x.erase.denote env) env)
    exact ih (Fin.cases domain Γ) hc (Fin.cases (x.erase.denote env) env)
      (fun v => Fin.cases (x.check_sound Γ domain hx env he) (fun i => he i) v)
  | observe domain f c ih =>
    obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨{x | domain.Holds x}, (f.check_sound Γ domain hf env he .any).1, ?_⟩
    intro x hx
    exact ih (Fin.cases domain Γ) hc (Fin.cases x env)
      (fun v => Fin.cases hx (fun i => he i) v)

theorem prune_join {n m : Nat} (c : TypedOccurrence n m)
    (Γ : Fin n → BindingType) (h : c.pathTest Γ = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) (p q : LambdaKappa m) :
    (c.erase.fill (.join p q)).denote env =
      (c.erase.fill p).denote env ⊔ (c.erase.fill q).denote env :=
  c.erase.prune_join env (c.pathTest_sound Γ h env he) p q

theorem prune_finite {n m : Nat} (c : TypedOccurrence n m)
    (Γ : Fin n → BindingType) (h : c.pathTest Γ = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) (p : LambdaKappa m) (ps : List (LambdaKappa m)) :
    (c.erase.fill (ps.foldl .join p)).denote env =
      ps.foldl (fun acc q => acc ⊔ (c.erase.fill q).denote env) ((c.erase.fill p).denote env) :=
  c.erase.prune_finite env (c.pathTest_sound Γ h env he) p ps

theorem compile_prune_join {m : Nat} (c : TypedOccurrence 0 m)
    (h : c.pathTest Fin.elim0 = true) (p q : LambdaKappa m) :
    (Algebra.denote (c.erase.fill (.join p q)).compile : Behavior) =
      Algebra.denote (c.erase.fill p).compile ⊔ Algebra.denote (c.erase.fill q).compile := by
  simp only [LambdaKappa.denote_compile]
  exact c.prune_join Fin.elim0 h Fin.elim0 (fun v => Fin.elim0 v) p q

theorem compile_prune_finite {m : Nat} (c : TypedOccurrence 0 m)
    (h : c.pathTest Fin.elim0 = true) (p : LambdaKappa m) (ps : List (LambdaKappa m)) :
    (Algebra.denote (c.erase.fill (ps.foldl .join p)).compile : Behavior) =
      ps.foldl (fun acc q => acc ⊔ Algebra.denote (c.erase.fill q).compile)
        (Algebra.denote (c.erase.fill p).compile) := by
  simp only [LambdaKappa.denote_compile]
  exact c.prune_finite Fin.elim0 h Fin.elim0 (fun v => Fin.elim0 v) p ps

end TypedOccurrence

namespace BindingExpr

theorem check_app {n : Nat} (Γ : Fin n → BindingType) (domain result : BindingType)
    (f x : BindingExpr n) (hf : f.check Γ (.hom domain result) = true)
    (hx : x.check Γ domain = true) : (app domain result f x).check Γ result = true := by
  cases result <;> simp [check, hf, hx]

/-- A free variable with a checked function contract now certifies the
lambda `λx. u x`, which the environment-independent test rejects. -/
theorem typed_eta_checked {n : Nat} (Γ : Fin n → BindingType) (v : Fin n)
    (domain result : BindingType) (hv : Γ v = .hom domain result) :
    (lam (app domain result (.var v.succ) (.var 0))).check Γ (.hom domain result) = true := by
  cases domain <;> cases result <;>
    simp [check, additiveInΓ, erase, LambdaKappa.avoids, hv, Fin.succ_ne_zero]

def arrows : Nat → BindingType → BindingType
  | 0, result => result
  | k + 1, result => .hom .any (arrows k result)

def ignoreArgs {n : Nat} : Nat → BindingExpr n → BindingExpr n
  | 0, t => t
  | k + 1, t => .kon (ignoreArgs k t)

def selector {n : Nat} : (k : Nat) → Fin k → BindingExpr n
  | 0, i => i.elim0
  | k + 1, i => Fin.cases (.lam (ignoreArgs k (.var 0)))
      (fun j => .kon (selector k j)) i

private theorem ignoreArgs_check {n : Nat} (Γ : Fin n → BindingType)
    (t : BindingExpr n) (result : BindingType) (k : Nat) :
    (ignoreArgs k t).check Γ (arrows k result) = t.check Γ result := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem ignoreArgs_additiveInΓ {n : Nat} (Γ : Fin n → BindingType)
    (t : BindingExpr n) (hole : Fin n) (k : Nat) :
    (ignoreArgs k t).additiveInΓ Γ hole = t.additiveInΓ Γ hole := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem selector_checked {n : Nat} (Γ : Fin n → BindingType) (k : Nat) (i : Fin k) :
    (selector k i : BindingExpr n).check Γ (arrows k .any) = true := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [selector, Fin.cases_zero, arrows, check, ignoreArgs_additiveInΓ,
        additiveInΓ, ignoreArgs_check, Bool.true_and]
    | succ i => exact ih i

private theorem ignoreArgs_applyList {n : Nat} (t : BindingExpr n)
    (env : Fin n → Behavior) (k : Nat) (xs : Fin k → Behavior) :
    Observation.Behavior.applyList ((ignoreArgs k t).erase.denote env) (List.ofFn xs) =
      t.erase.denote env := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ignoreArgs, erase, List.ofFn_succ, Observation.Behavior.applyList,
      LambdaKappa.denote_kon_apply]
    exact ih (fun i => xs i.succ)

theorem selector_applyList {n : Nat} (env : Fin n → Behavior)
    (k : Nat) (i : Fin k) (xs : Fin k → Behavior) :
    Observation.Behavior.applyList ((selector k i : BindingExpr n).erase.denote env)
      (List.ofFn xs) = xs i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [selector, Fin.cases_zero, erase, List.ofFn_succ,
        Observation.Behavior.applyList, LambdaKappa.denote_lam_apply]
      exact ignoreArgs_applyList (.var 0) (Fin.cases (xs 0) env) k (fun i => xs i.succ)
    | succ i =>
      simp only [selector, Fin.cases_succ, erase, List.ofFn_succ,
        Observation.Behavior.applyList, LambdaKappa.denote_kon_apply]
      exact ih i (fun j => xs j.succ)

theorem selector_denote_eq {n m : Nat} (env : Fin n → Behavior) (env' : Fin m → Behavior)
    (k : Nat) (i : Fin k) :
    (selector k i : BindingExpr n).erase.denote env =
      (selector k i : BindingExpr m).erase.denote env' := by
  apply Observation.Behavior.eq_of_applyList_ofFn k
  intro xs
  rw [selector_applyList, selector_applyList]

/-- Apply a fixed list of unrestricted peer probes, retaining the contract
of the remaining result. Result annotations are generated, not assumed. -/
def feed {n : Nat} (result : BindingType) (f : BindingExpr n) :
    List (BindingExpr n) → BindingExpr n
  | [] => f
  | x :: xs => feed result (.app .any (arrows xs.length result) f x) xs

theorem feed_checked {n : Nat} (Γ : Fin n → BindingType) (result : BindingType)
    (f : BindingExpr n) (xs : List (BindingExpr n))
    (hf : f.check Γ (arrows xs.length result) = true) :
    (feed result f xs).check Γ result = true := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    apply ih
    exact check_app Γ .any (arrows xs.length result) f x hf (by simp only [check])

/-- A homogeneous argument contract, unlike `arrows`' unrestricted arguments. -/
def arrowsOver : Nat → BindingType → BindingType → BindingType
  | 0, _, result => result
  | k + 1, domain, result => .hom domain (arrowsOver k domain result)

private theorem ignoreArgs_checkOver {n : Nat} (Γ : Fin n → BindingType)
    (t : BindingExpr n) (domain result : BindingType) (k : Nat) :
    (ignoreArgs k t).check Γ (arrowsOver k domain result) = t.check Γ result := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem selector_checked_over {n : Nat} (Γ : Fin n → BindingType)
    (k : Nat) (i : Fin k) (domain : BindingType) :
    (selector k i : BindingExpr n).check Γ (arrowsOver k domain domain) = true := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [selector, Fin.cases_zero, arrowsOver, check, ignoreArgs_additiveInΓ,
        additiveInΓ, ignoreArgs_checkOver, Bool.true_and]
      cases domain <;> simp [check]
    | succ i => exact ih i

def feedOver {n : Nat} (domain result : BindingType) (f : BindingExpr n) :
    List (BindingExpr n) → BindingExpr n
  | [] => f
  | x :: xs => feedOver domain result (.app domain (arrowsOver xs.length domain result) f x) xs

theorem feedOver_checked {n : Nat} (Γ : Fin n → BindingType) (domain result : BindingType)
    (f : BindingExpr n) (xs : List (BindingExpr n))
    (hf : f.check Γ (arrowsOver xs.length domain result) = true)
    (hx : ∀ x ∈ xs, x.check Γ domain = true) :
    (feedOver domain result f xs).check Γ result = true := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    apply ih
    · exact check_app Γ domain (arrowsOver xs.length domain result) f x hf (hx x (by simp))
    · exact fun x hm => hx x (by simp [hm])

theorem var_checked {n : Nat} (Γ : Fin n → BindingType) (v : Fin n) :
    (var v).check Γ (Γ v) = true := by
  cases h : Γ v <;> simp [check, h]

theorem feedOver_denote {n : Nat} (domain result : BindingType)
    (f : BindingExpr n) (xs : List (BindingExpr n)) (env : Fin n → Behavior) :
    (feedOver domain result f xs).erase.denote env =
      Observation.Behavior.applyList (f.erase.denote env) (xs.map (fun x => x.erase.denote env)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app domain (arrowsOver xs.length domain result) f x)

end BindingExpr
end Hstar
