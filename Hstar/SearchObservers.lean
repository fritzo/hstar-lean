module

public import Hstar.SearchBindings
public import Hstar.SearchOccurrences

/-!
# Contracts for functions observing a restricted continuation domain

`ObservesOn X f` means that `f` preserves binary joins and depends on a
continuation only at arguments in `X`. `Observes D R f` additionally maps
continuations sending `D` values to `R` values to an `R` value. These are
properties of full behaviors, without equating continuations outside `D`.

`ObserverExpr` describes nonempty finite choices of checked arguments.
Its erasure is exactly a join of `λuse. use value` terms.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

namespace Observation.Behavior

def Observes (domain result : BindingType) (f : Behavior) : Prop :=
  ObservesOn {x | domain.Holds x} f ∧
    ∀ g, (∀ x, domain.Holds x → result.Holds (app g x)) → result.Holds (app f g)

theorem Observes.sup {domain result : BindingType} {f g : Behavior}
    (hf : Observes domain result f) (hg : Observes domain result g) :
    Observes domain result (f ⊔ g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    rw [sup_app, sup_app, sup_app, hf.1.1, hg.1.1]
    exact sup_sup_sup_comm _ _ _ _
  · intro x y h
    rw [sup_app, sup_app, hf.1.2 x y h, hg.1.2 x y h]
  · intro k hk
    rw [sup_app]
    exact result.holds_sup (hf.2 k hk) (hg.2 k hk)

end Observation.Behavior

inductive ObserverExpr (n : Nat) where
  | use : BindingExpr n → ObserverExpr n
  | join : ObserverExpr n → ObserverExpr n → ObserverExpr n

namespace ObserverExpr

def erase {n : Nat} : ObserverExpr n → LambdaKappa n
  | .use x => .lam (.app (.var 0) (x.erase.rename Fin.succ))
  | .join f g => .join f.erase g.erase

def check {n : Nat} (Γ : Fin n → BindingType) (domain : BindingType) : ObserverExpr n → Bool
  | .use x => x.check Γ domain
  | .join f g => f.check Γ domain && g.check Γ domain

theorem use_apply {n : Nat} (x : BindingExpr n) (env : Fin n → Behavior) (g : Behavior) :
    app ((use x).erase.denote env) g = app g (x.erase.denote env) := by
  rw [erase, LambdaKappa.denote_lam_apply]
  change app g (LambdaKappa.denote (Fin.cases g env) (x.erase.rename Fin.succ)) = _
  rw [LambdaKappa.denote_rename]
  rfl

theorem join_apply {n : Nat} (f h : ObserverExpr n) (env : Fin n → Behavior) (g : Behavior) :
    app ((join f h).erase.denote env) g = app (f.erase.denote env) g ⊔ app (h.erase.denote env) g := by
  rw [erase, LambdaKappa.denote_join, sup_app]

theorem check_sound {n : Nat} (f : ObserverExpr n) (Γ : Fin n → BindingType)
    (domain : BindingType) (h : f.check Γ domain = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) (result : BindingType) :
    Observes domain result (f.erase.denote env) := by
  induction f with
  | use x =>
    have hx := x.check_sound Γ domain h env he
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g k
      rw [use_apply, use_apply, use_apply, sup_app]
    · intro g k hEq
      rw [use_apply, use_apply]
      exact hEq _ hx
    · intro g hg
      rw [use_apply]
      exact hg _ hx
  | join f g hf hg =>
    obtain ⟨hff, hgg⟩ := Bool.and_eq_true_iff.mp h
    rw [erase, LambdaKappa.denote_join]
    exact (hf hff).sup (hg hgg)

def choose {n : Nat} (first : BindingExpr n) (more : List (BindingExpr n)) : ObserverExpr n :=
  more.foldl (fun f x => .join f (.use x)) (.use first)

theorem choose_checked {n : Nat} (Γ : Fin n → BindingType) (domain : BindingType)
    (first : BindingExpr n) (more : List (BindingExpr n))
    (hf : first.check Γ domain = true) (hm : ∀ x ∈ more, x.check Γ domain = true) :
    (choose first more).check Γ domain = true := by
  have hfold (f : ObserverExpr n) (h : f.check Γ domain = true) :
      (more.foldl (fun f x => join f (.use x)) f).check Γ domain = true := by
    induction more generalizing f with
    | nil => exact h
    | cons x xs ih =>
      exact ih (fun x hx => hm x (by simp [hx])) (join f (.use x))
        (Bool.and_eq_true_iff.mpr ⟨h, hm x (by simp)⟩)
  exact hfold (.use first) hf

theorem choose_observes {n : Nat} (Γ : Fin n → BindingType) (domain result : BindingType)
    (first : BindingExpr n) (more : List (BindingExpr n))
    (hf : first.check Γ domain = true) (hm : ∀ x ∈ more, x.check Γ domain = true)
    (env : Fin n → Behavior) (he : ∀ v, (Γ v).Holds (env v)) :
    Observes domain result ((choose first more).erase.denote env) :=
  (choose first more).check_sound Γ domain (choose_checked Γ domain first more hf hm) env he result

theorem choose_apply {n : Nat} (first : BindingExpr n) (more : List (BindingExpr n))
    (env : Fin n → Behavior) (g : Behavior) :
    app ((choose first more).erase.denote env) g =
      more.foldl (fun acc x => acc ⊔ app g (x.erase.denote env)) (app g (first.erase.denote env)) := by
  have hfold (f : ObserverExpr n) :
      app ((more.foldl (fun f x => join f (.use x)) f).erase.denote env) g =
        more.foldl (fun acc x => acc ⊔ app g (x.erase.denote env)) (app (f.erase.denote env) g) := by
    induction more generalizing f with
    | nil => rfl
    | cons x xs ih =>
      change app ((xs.foldl _ (join f (.use x))).erase.denote env) g = _
      rw [ih]
      rw [join_apply, use_apply]
      rfl
  rw [choose, hfold, use_apply]

end ObserverExpr
end Hstar
