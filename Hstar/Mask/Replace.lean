module

public import Hstar.Mask.Rank
public import Hstar.Head.Replay
import Mathlib.Data.List.Forall2

/-! Inserting hereditary masks at arbitrary positions of a finite program. -/

@[expose] public section

namespace Hstar.Observation

open Behavior (app MaskRank)

inductive MaskReplace (n : Nat) : Code → Behavior → Prop where
  | refl (t : Code) : MaskReplace n t (Behavior.ofCode t)
  | app {f x : Code} {g y : Behavior} : MaskReplace n f g → MaskReplace n x y →
      MaskReplace n (.app f x) (app g y)
  | mask {t : Code} {u p : Behavior} : MaskRank n p → MaskReplace n t u → MaskReplace n t (app p u)

namespace MaskReplace

theorem antitone {n m : Nat} {t : Code} {u : Behavior} (h : MaskReplace n t u) (hm : m ≤ n) :
    MaskReplace m t u := by
  induction h with
  | refl t => exact .refl t
  | app _ _ hf hx => exact .app hf hx
  | mask hp _ ih => exact .mask (hp.antitone hm) ih

theorem list_antitone {n m : Nat} {xs : List Code} {ys : List Behavior}
    (h : List.Forall₂ (MaskReplace n) xs ys) (hm : m ≤ n) : List.Forall₂ (MaskReplace m) xs ys :=
  h.imp (fun _ _ hh => hh.antitone hm)

theorem form {n : Nat} {t : Code} {u : Behavior} (h : MaskReplace n t u) :
    ∃ p : Behavior, MaskRank n p ∧
      (u = Behavior.app p (Behavior.ofCode t) ∨
        ∃ (f x : Code) (g y : Behavior), t = .app f x ∧ MaskReplace n f g ∧ MaskReplace n x y ∧
          u = Behavior.app p (Behavior.app g y)) := by
  induction h with
  | refl t => exact ⟨Algebra.denote .identity, MaskRank.identity n, Or.inl (Behavior.identity_apply _).symm⟩
  | @app f x g y hf hx _ _ =>
    exact ⟨Algebra.denote .identity, MaskRank.identity n,
      Or.inr ⟨f, x, g, y, rfl, hf, hx, (Behavior.identity_apply _).symm⟩⟩
  | @mask t u p hp _ ih =>
    obtain ⟨q, hq, hqv | ⟨f, x, g, y, ht, hf, hx, hqv⟩⟩ := ih
    · refine ⟨Algebra.comp p q, hp.comp hq, Or.inl ?_⟩
      rw [hqv, Behavior.comp_apply]
    · refine ⟨Algebra.comp p q, hp.comp hq, Or.inr ⟨f, x, g, y, ht, hf, hx, ?_⟩⟩
      rw [hqv, Behavior.comp_apply]

theorem atomic_view {n : Nat} {t : Code} {u : Behavior} (h : MaskReplace n t u)
    (ht : ∀ f x, t ≠ .app f x) :
    ∃ p : Behavior, MaskRank n p ∧ u = Behavior.app p (Behavior.ofCode t) := by
  obtain ⟨p, hp, he | ⟨f, x, _, _, hfx, _⟩⟩ := h.form
  · exact ⟨p, hp, he⟩
  · exact False.elim (ht f x hfx)

theorem app_view {n : Nat} {f x : Code} {u : Behavior} (h : MaskReplace n (.app f x) u) :
    ∃ (p g y : Behavior), MaskRank n p ∧ MaskReplace n f g ∧ MaskReplace n x y ∧ u = Behavior.app p (Behavior.app g y) := by
  obtain ⟨p, hp, he | ⟨f', x', g, y, ht, hf, hx, he⟩⟩ := h.form
  · exact ⟨p, Behavior.ofCode f, Behavior.ofCode x, hp, .refl f, .refl x, he⟩
  · have hfx := Code.app.inj ht
    obtain ⟨rfl, rfl⟩ := hfx
    exact ⟨p, g, y, hp, hf, hx, he⟩

theorem list_refl (n : Nat) (xs : List Code) :
    List.Forall₂ (MaskReplace n) xs (xs.map Behavior.ofCode) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.refl x) ih

theorem eval {α : Type} {n : Nat} {env : α → Code} {target : α → Behavior}
    (h : ∀ i, MaskReplace n (env i) (target i)) (t : HeadExpr α) :
    MaskReplace n (t.instantiate env) (t.eval target) := by
  induction t with
  | var i => exact h i
  | const c => exact .refl c
  | app _ _ hf hx => exact .app hf hx

end MaskReplace
end Hstar.Observation
