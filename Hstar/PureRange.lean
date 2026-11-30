module

public import Hstar.Bohm.Rigidity
import Hstar.Bohm.Out
public import Hstar.Polynomial.Shape
import Hstar.ArityJoin
import Hstar.ExactArityClashes
import Hstar.Head.Readback
import Hstar.ZeroCompositeDensity
public import Hstar.GenericHeadTests

/-!
# Two observation lemmas for the pure range theorem

Open readback validates the constant case with arbitrary SKJ substitutions.
In the exposed-variable case, closed pure padding terms realize infinitely
many distinct behaviors even when the observation contexts admit join.
-/

@[expose] public section

namespace Hstar

namespace Term

def IsPure : Term → Prop
  | .s | .k => True
  | .j => False
  | .app f x => f.IsPure ∧ x.IsPure

def paddedIdentity : Nat → Term
  | 0 => .identity
  | n + 1 => .app .k (paddedIdentity n)

theorem paddedIdentity_isPure (n : Nat) : (paddedIdentity n).IsPure := by
  induction n with
  | zero => exact ⟨⟨trivial, trivial⟩, trivial⟩
  | succ n ih => exact ⟨trivial, ih⟩

end Term

namespace Observation

open Behavior

/-- If every symbolic readback omits the hole, substitutions by arbitrary
SKJ terms give equal observations. -/
theorem eval_eq_of_readbacks_avoid (t : HeadExpr (Fin 1))
    (ha : ∀ n, (normalReadback n t).avoids 0 = true) (x y : Behavior) :
    t.eval (fun _ => x) = t.eval (fun _ => y) := by
  have hl (x y : Code) :
      t.eval (fun _ => ofCode x) ≤ t.eval (fun _ => ofCode y) := by
    apply (traces_le_iff _ _).mp
    intro args hp
    rw [HeadExpr.eval_instantiate] at hp
    change Probe (t.instantiate (fun _ => x)) args at hp
    obtain ⟨j, hj⟩ := hp
    obtain ⟨n, hn⟩ := hj.bounded
    have hd := normalReadback_demand n t (fun _ => x) (fun _ => ofCode x)
      (fun _ => Demand.refl n x)
    have he := hd.observe (Demand.list_refl (n - 1) _) hn
    have heq := (normalReadback n t).denote_eq_of_avoids 0 (ha n)
      (fun _ => ofCode x) (fun _ => ofCode y) (fun v hv => False.elim (hv (Subsingleton.elim _ _)))
    rw [heq] at he
    have hbound := applyList_mono (normalReadback_le n t (fun _ => ofCode y))
      ((args ++ List.replicate j Code.top).map ofCode)
    rw [he] at hbound
    apply (trace_iff_applyList_ne_bot _ _).mpr
    intro hbot
    rw [List.map_append, applyList_append, hbot, applyList_bot] at hbound
    exact not_le_of_gt bot_lt_top hbound
  induction x using Quotient.inductionOn with | h x
  induction y using Quotient.inductionOn with | h y
  exact (hl x y).antisymm (hl y x)

theorem denote_paddedIdentity (n : Nat) :
    (Algebra.denote (Term.paddedIdentity n) : Behavior) =
      Polynomial.constant n (Algebra.denote .identity) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change app raise (Algebra.denote (Term.paddedIdentity n)) = _
    rw [ih]
    change app raise ((app raise)^[n] (Algebra.denote .identity)) =
      (app raise)^[n + 1] (Algebra.denote .identity)
    rw [Function.iterate_succ_apply']

private theorem constant_identity_ne_bot (n : Nat) :
    Polynomial.constant n (Algebra.denote .identity) ≠ ⊥ := by
  intro h
  have he := raise_iterate_applyList n (Algebra.denote .identity : Behavior)
    (List.replicate n ⊥) List.length_replicate
  change applyList (Polynomial.constant n (Algebra.denote .identity)) _ = _ at he
  rw [h, applyList_bot] at he
  have hh := congrArg (fun f : Behavior => app f ⊤) he
  rw [bot_apply, Observation.Behavior.identity_apply] at hh
  exact Observation.Behavior.bot_ne_top hh

private theorem constant_identity_injective :
    Function.Injective (fun n => Polynomial.constant n (Algebra.denote .identity)) := by
  have sep (n m : Nat) (hn : n < m) :
      Polynomial.constant n (Algebra.denote .identity) ≠
        Polynomial.constant m (Algebra.denote .identity) := by
    intro h
    have he := congrArg (fun f : Behavior => applyList f (List.replicate n ⊥)) h
    unfold Polynomial.constant at he
    rw [raise_iterate_applyList _ _ _ List.length_replicate,
      raise_iterate_applyList_partial _ _ _ (by simp; omega), List.length_replicate] at he
    obtain ⟨d, hd⟩ : ∃ d, m - n = d + 1 := ⟨m - n - 1, by omega⟩
    rw [hd, Function.iterate_succ_apply'] at he
    have hh := congrArg (fun f : Behavior => app f ⊥) he
    rw [Observation.Behavior.identity_apply] at hh
    change (⊥ : Behavior) =
      app (app (Algebra.denote .k) (Polynomial.constant d (Algebra.denote .identity))) ⊥ at hh
    rw [k_apply] at hh
    exact constant_identity_ne_bot d hh.symm
  intro n m h
  rcases lt_trichotomy n m with hlt | he | hgt
  · exact False.elim (sep n m hlt h)
  · exact he
  · exact False.elim (sep m n hgt h.symm)

/-- A finite Böhm-out spine exposing the input at fixed arity gives an
injective family of outputs on closed pure inputs. The head arguments
may depend arbitrarily on the input. -/
theorem infinite_pure_range_of_bohm_out (f : Behavior) (out : List Behavior) (k : Nat)
    (h : ∀ x, ∃ args : List Behavior, args.length = k ∧
      applyList (app f x) out = applyList x args) :
    ∃ xs : Nat → Term, (∀ n, (xs n).IsPure) ∧
      Function.Injective (fun n => app f (Algebra.denote (xs n))) := by
  let xs := fun n => Term.paddedIdentity (k + n)
  refine ⟨xs, fun n => Term.paddedIdentity_isPure _, ?_⟩
  have he (n : Nat) : applyList (app f (Algebra.denote (xs n))) out =
      Polynomial.constant n (Algebra.denote .identity) := by
    obtain ⟨args, ha, hh⟩ := h (Algebra.denote (xs n))
    rw [hh]
    dsimp only [xs]
    rw [denote_paddedIdentity, Polynomial.constant,
      raise_iterate_applyList_partial _ _ _ (by omega), ha]
    congr 2
    omega
  intro n m hnm
  apply constant_identity_injective
  change Polynomial.constant n (Algebra.denote .identity) =
    Polynomial.constant m (Algebra.denote .identity)
  change app f (Algebra.denote (xs n)) = app f (Algebra.denote (xs m)) at hnm
  rw [← he n, ← he m, hnm]

theorem _root_.Hstar.Term.IsPure.joinFree_ofTerm {f : Term} (hf : f.IsPure) : (Code.ofTerm f).joinFree = true := by
  induction f with
  | s | k => rfl
  | j => cases hf
  | app f x ihf ihx => exact Bool.and_eq_true_iff.mpr ⟨ihf hf.1, ihx hf.2⟩

/-- The constant alternative quantifies over every behavior, and the
infinite alternative already has closed pure witnesses. -/
theorem pure_range_singleton_or_infinite (f : Term) (hf : f.IsPure) :
    (∀ x y : Behavior, app (Algebra.denote f) x = app (Algebra.denote f) y) ∨
      ∃ xs : Nat → Term, (∀ n, (xs n).IsPure) ∧
        Function.Injective (fun n => app (Algebra.denote f) (Algebra.denote (xs n))) := by
  let t : HeadExpr (Fin 1) := .app (.const (.ofTerm f)) (.var 0)
  have he (x : Behavior) : t.eval (fun _ => x) = app (Algebra.denote f) x := by
    simp only [t, HeadExpr.eval, denote_eq]
  by_cases ha : ∀ n, (normalReadback n t).avoids 0 = true
  · left
    intro x y
    simpa only [he] using eval_eq_of_readbacks_avoid t ha x y
  · right
    obtain ⟨out, arity, hout⟩ := bohm_out_of_readback
      (t := t) (Bool.and_eq_true_iff.mpr ⟨hf.joinFree_ofTerm, rfl⟩) (not_forall.mp ha)
    exact infinite_pure_range_of_bohm_out _ out arity (by simpa only [he] using hout)

end Observation
end Hstar
