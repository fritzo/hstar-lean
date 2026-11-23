module

public import Hstar.PureRange
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.TopSequential
import Mathlib.Data.Fin.VecNotation
import Hstar.GenericHeadTests

/-!
# Sequentiality of pure terms

A term built from S and K computes deterministically, so it has one first
demand. If it diverges when both of two arguments are BOT, then it already
diverges whenever one fixed argument is BOT. Parallel-or fails this property.
-/

@[expose] public section

namespace Hstar.Observation

open Behavior

private def rigidMask {m : Nat} : (k : Nat) → (Fin m → Bool) → Fin (m + k) → Bool
  | 0, e => e
  | k + 1, e => Fin.cases false (rigidMask k e)

private theorem hasRigid_bindMany {m : Nat} (k : Nat) (t : Bohm (m + k)) (e : Fin m → Bool) :
    (Bohm.bindMany k t).hasRigid e = t.hasRigid (rigidMask k e) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Bohm.bindMany, ih]; rfl

private theorem rigidMask_old {m : Nat} (k : Nat) (e : Fin m → Bool) (w : Fin (m + k))
    (h : rigidMask k e w = true) : ∃ v, w = ReadbackScope.old k v ∧ e v = true := by
  induction k with
  | zero => exact ⟨w, rfl, h⟩
  | succ k ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) w
    · intro h
      simp [rigidMask] at h
    · intro h
      obtain ⟨v, rfl, hv⟩ := ih j h
      exact ⟨v, rfl, hv⟩

private theorem hasRigid_joinMany {m : Nat} (ts : List (Bohm m)) (e : Fin m → Bool)
    (h : (Bohm.joinMany ts).hasRigid e = true) : ∃ b ∈ ts, b.hasRigid e = true := by
  induction ts with
  | nil => simp [Bohm.joinMany, Bohm.hasRigid] at h
  | cons t ts ih =>
    change (t.hasRigid e || (Bohm.joinMany ts).hasRigid e) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

private theorem joinFree_rename' {α β : Type} (t : HeadExpr α) (f : α → β) :
    (t.rename f).joinFree = t.joinFree := by
  induction t with
  | var | const => rfl
  | app f x ihf ihx => exact congrArg₂ (· && ·) ihf ihx

private theorem readbackVars_joinFree' (m q : Nat) :
    ∀ x ∈ readbackVars m q, x.joinFree = true := by
  intro x hx
  rw [readbackVars, List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rfl

/-- In a join-free term, a root head in the mask makes the term strict in
that variable. -/
private theorem strict_of_hasRigid (fuel : Nat) {m : Nat} (t : HeadExpr (Fin m))
    (ht : t.joinFree = true) (e : Fin m → Bool)
    (h : (normalReadback fuel t).hasRigid e = true) :
    ∃ v, e v = true ∧ ∀ env : Fin m → Behavior, env v = ⊥ → t.eval env = ⊥ := by
  induction fuel generalizing m with
  | zero => simp [normalReadback, Bohm.hasRigid] at h
  | succ fuel ih =>
    have layer (hl : (readbackLayer (fuel + 1) (normalReadback fuel) t).hasRigid e = true) :
        ∃ v, e v = true ∧ ∀ env : Fin m → Behavior, env v = ⊥ → t.eval env = ⊥ := by
      rw [readbackLayer, hasRigid_bindMany] at hl
      obtain ⟨b, hm, hb⟩ := hasRigid_joinMany _ _ hl
      obtain ⟨result, hr, rfl⟩ := List.mem_map.mp hm
      cases result with
      | top => simp [readbackResult, Bohm.hasRigid] at hb
      | var head args =>
        obtain ⟨v, rfl, hv⟩ := rigidMask_old _ e head hb
        refine ⟨v, hv, fun env hbot => le_bot_iff.mp ?_⟩
        apply (le_of_applyList_fin (3 * (fuel + 1)) _ _ ?_)
        intro zs
        have he := headExplore.sound (fuel + 1) _ _ (.var _ args) hr
        have hx := he.exact_of_joinFree ((joinFree_rename' t _).trans ht)
          (readbackVars_joinFree' m _) (ReadbackScope.extend env zs)
        rw [HeadExpr.evalStack, readbackVars_eval, HeadExpr.eval_rename] at hx
        have hl : HeadResult.eval (ReadbackScope.extend env zs)
            (.var (ReadbackScope.old _ v) args) = ⊥ := by
          simp only [HeadResult.eval, HeadExpr.evalStack, HeadExpr.eval,
            ReadbackScope.extend_old, hbot, Hstar.Observation.Behavior.applyList_bot]
        rw [hl] at hx
        have henv : (fun i => ReadbackScope.extend env zs (ReadbackScope.old _ i)) = env :=
          funext fun i => ReadbackScope.extend_old env zs i
        rw [henv] at hx
        rw [Hstar.Observation.Behavior.applyList_bot]
        exact hx.symm.le
    cases t with
    | var i => exact ⟨i, h, fun _ hbot => hbot⟩
    | const c =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ih _ ht e h
      · exact layer h
    | app f x =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ih _ ht e h
      · exact layer h

private theorem pure_joinFree' {f : Term} (hf : f.IsPure) : (Code.ofTerm f).joinFree = true := by
  induction f with
  | s | k => rfl
  | j => cases hf
  | app f x ihf ihx => exact Bool.and_eq_true_iff.mpr ⟨ihf hf.1, ihx hf.2⟩

/-- A pure binary function that diverges at `(BOT, BOT)` is strict in one
fixed coordinate. -/
theorem pure_sequential (f : Term) (hf : f.IsPure)
    (hbot : app (app (Algebra.denote f) ⊥) ⊥ = ⊥) :
    (∀ y, app (app (Algebra.denote f) ⊥) y = ⊥) ∨
      (∀ x, app (app (Algebra.denote f) x) ⊥ = ⊥) := by
  classical
  let t : HeadExpr (Fin 2) := .app (.app (.const (.ofTerm f)) (.var 0)) (.var 1)
  have heval (env : Fin 2 → Behavior) :
      t.eval env = app (app (Algebra.denote f) (env 0)) (env 1) := by
    simp only [t, HeadExpr.eval, denote_eq]
  have ht : t.joinFree = true := by
    simp [t, HeadExpr.joinFree, pure_joinFree' hf]
  let e₀ : Fin 2 → Bool := fun i => decide (i = 0)
  let e₁ : Fin 2 → Bool := fun i => decide (i = 1)
  by_cases r₀ : ∃ n, (normalReadback n t).hasRigid e₀ = true
  · obtain ⟨n, hn⟩ := r₀
    obtain ⟨v, hv, hs⟩ := strict_of_hasRigid n t ht e₀ hn
    have hv0 : v = 0 := of_decide_eq_true hv
    subst hv0
    left
    intro y
    simpa [heval] using hs ![⊥, y] rfl
  by_cases r₁ : ∃ n, (normalReadback n t).hasRigid e₁ = true
  · obtain ⟨n, hn⟩ := r₁
    obtain ⟨v, hv, hs⟩ := strict_of_hasRigid n t ht e₁ hn
    have hv1 : v = 1 := of_decide_eq_true hv
    subst hv1
    right
    intro x
    simpa [heval] using hs ![x, ⊥] rfl
  left
  intro y
  by_contra hne
  have hf₀ : ∀ n, (normalReadback n t).hasRigid e₀ = false := fun n => by
    simpa using fun h => r₀ ⟨n, h⟩
  have hf₁ : ∀ n, (normalReadback n t).hasRigid e₁ = false := fun n => by
    simpa using fun h => r₁ ⟨n, h⟩
  let p : Fin 2 → Behavior := ![⊥, y]
  let q : Fin 2 → Behavior := ![⊥, ⊥]
  have hp : t.eval p ≠ ⊥ := by simpa [heval, p] using hne
  obtain ⟨cp, hcp⟩ : ∃ c : Fin 2 → Code, (fun v => ofCode (c v)) = p :=
    ⟨fun v => Quotient.out (p v), funext fun v => Quotient.out_eq (p v)⟩
  rw [← hcp] at hp
  obtain ⟨n, hn⟩ := exists_normalReadback_ne_bot t cp hp
  rw [hcp] at hn
  have hmask (i : Fin 2) (h₀ : e₀ i = false) (h₁ : e₁ i = false) : False := by
    match i, h₀, h₁ with
    | ⟨0, _⟩, h₀, _ => simp [e₀] at h₀
    | ⟨1, _⟩, _, h₁ => simp [e₁] at h₁
  have hq := (normalReadback n t).ne_bot_of_not_hasRigid e₀ e₁ (hf₀ n) (hf₁ n) p q
    (fun i h₀ h₁ => (hmask i h₀ h₁).elim) (fun i h₀ h₁ => (hmask i h₀ h₁).elim) hn
  apply hq
  have hle := normalReadback_le n t q
  rw [heval] at hle
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, hbot] at hle
  exact le_bot_iff.mp hle

end Hstar.Observation
