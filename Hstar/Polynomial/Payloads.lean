module

public import Hstar.TypeClosure
import Hstar.Polynomial.Erasure
public import Hstar.Polynomial.Casts

/-!
# Polynomial payload closures commute with the raw cast

Payload maps act on handlers by precomposition in each payload field.
They are finite iterated hereditary arrows. Commutation with the raw cast
holds for arbitrary payload functions; their closure property is needed
only for closure of the map and its composite with the cast.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction

/-- λf x₁ ... xₙ. f (c₁ x₁) ... (cₙ xₙ). -/
def payloadAction : List Behavior → Behavior
  | [] => Algebra.denote .identity
  | c :: cs => arrow c (payloadAction cs)

def payloadActionTerm : List Term → Term
  | [] => .identity
  | c :: cs => .app (.app .typeArrow c) (payloadActionTerm cs)

theorem denote_payloadActionTerm (cs : List Term) :
    (Algebra.denote (payloadActionTerm cs) : Behavior) =
      payloadAction (cs.map Algebra.denote) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change arrow (Algebra.denote c) (Algebra.denote (payloadActionTerm cs)) = _
    rw [ih]
    rfl

theorem payloadAction_isClosure (cs : List Behavior)
    (hc : ∀ c ∈ cs, IsClosure c) : IsClosure (payloadAction cs) := by
  induction cs with
  | nil => exact isClosure_identity
  | cons c cs ih =>
    exact (hc c (by simp)).arrow (ih (fun d hd => hc d (by simp [hd])))

theorem payloadAction_applyList (cs xs : List Behavior) (h : xs.length = cs.length)
    (f : Behavior) :
    applyList (app (payloadAction cs) f) xs = applyList f (List.zipWith app cs xs) := by
  induction cs generalizing xs f with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp h
    subst xs
    exact Observation.Behavior.identity_apply f
  | cons c cs ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      change applyList (app (app (arrow c (payloadAction cs)) f) x) xs = _
      rw [arrow_apply, ih xs (Nat.succ.inj h)]
      rfl

/-- Precomposition in payload fields commutes with answer postcomposition. -/
theorem payloadAction_post (cs : List Behavior) (s f : Behavior) :
    app (payloadAction cs) (app (post cs.length s) f) =
      app (post cs.length s) (app (payloadAction cs) f) := by
  induction cs generalizing f with
  | nil => rw [payloadAction, Observation.Behavior.identity_apply,
      Observation.Behavior.identity_apply]
  | cons c cs ih =>
    apply ext
    intro x
    change app (app (arrow c (payloadAction cs)) (app (post (cs.length + 1) s) f)) x = _
    rw [arrow_apply]
    have hp (g y : Behavior) : app (app (post (cs.length + 1) s) g) y =
        app (post cs.length s) (app g y) := Algebra.b_apply _ _ _
    change app (payloadAction cs) (app (app (post (cs.length + 1) s) f) (app c x)) =
      app (app (post (cs.length + 1) s) (app (arrow c (payloadAction cs)) f)) x
    rw [hp, ih, hp, arrow_apply]

/-- Map each constructor's fields. Lists use payload application order;
handler slots use the library's reversed slot convention. -/
def payloadMap {m : Nat} (cs : Fin m → List Behavior) : Behavior :=
  payloadAction (List.ofFn (fun i => payloadAction (cs i))).reverse

def payloadMapTerm {m : Nat} (cs : Fin m → List Term) : Term :=
  payloadActionTerm (List.ofFn (fun i => payloadActionTerm (cs i))).reverse

theorem denote_payloadMapTerm {m : Nat} (cs : Fin m → List Term) :
    (Algebra.denote (payloadMapTerm cs) : Behavior) =
      payloadMap (fun i => (cs i).map Algebra.denote) := by
  rw [payloadMapTerm, denote_payloadActionTerm]
  simp only [List.map_reverse, List.map_ofFn, Function.comp_def, denote_payloadActionTerm, payloadMap]

theorem payloadMap_apply {m : Nat} (cs : Fin m → List Behavior) (f : Behavior)
    (env : Fin m → Behavior) :
    applyList (app (payloadMap cs) f) (List.ofFn env).reverse =
      applyList f (List.ofFn (fun i => app (payloadAction (cs i)) (env i))).reverse := by
  rw [payloadMap, payloadAction_applyList _ _ (by simp)]
  congr 1
  rw [← List.reverse_zipWith (by simp)]
  congr 1
  have hz {n : Nat} (ds es : Fin n → Behavior) :
      List.zipWith app (List.ofFn ds) (List.ofFn es) = List.ofFn (fun i => app (ds i) (es i)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]
  exact hz _ _

theorem payloadMap_isClosure {m : Nat} (cs : Fin m → List Behavior)
    (hc : ∀ i c, c ∈ cs i → IsClosure c) : IsClosure (payloadMap cs) := by
  apply payloadAction_isClosure
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hd)
  exact payloadAction_isClosure (cs i) (hc i)

theorem Cast.payloadMap_comm {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (cs : Fin m → List Behavior) (hlen : ∀ i, (cs i).length = arity i) :
    Algebra.comp cast.raw (payloadMap cs) = Algebra.comp (payloadMap cs) cast.raw := by
  have hm (s : Behavior) (env : Fin m → Behavior) :
      (fun i => app (payloadAction (cs i)) (handlers arity s env i)) =
        handlers arity s (fun i => app (payloadAction (cs i)) (env i)) := by
    funext i
    unfold handlers
    rw [← hlen i, payloadAction_post]
  apply ext
  intro f
  -- This theorem uses handler application order, hence reverse the
  -- arbitrary environment before applying the head-supremum contract.
  have he (env : Fin m → Behavior) :
      applyList (app cast.raw (app (payloadMap cs) f)) (List.ofFn env).reverse =
        applyList (app (payloadMap cs) (app cast.raw f)) (List.ofFn env).reverse := by
    rw [payloadMap_apply]
    apply le_antisymm
    · apply (cast.head_le_iff _ _ _).mpr
      intro r s hadm
      rw [cast.transport_apply, payloadMap_apply, hm]
      rw [← cast.transport_apply]
      exact (cast.head_le_iff _ _ _).mp le_rfl r s hadm
    · apply (cast.head_le_iff _ _ _).mpr
      intro r s hadm
      rw [cast.transport_apply, ← hm, ← payloadMap_apply, ← cast.transport_apply]
      exact (cast.head_le_iff _ _ _).mp le_rfl r s hadm
  apply le_antisymm
  · apply le_of_applyList_fin m
    intro env
    simpa only [Observation.Behavior.comp_apply] using (he env).le
  · apply le_of_applyList_fin m
    intro env
    simpa only [Observation.Behavior.comp_apply] using (he env).ge

theorem Cast.payloadMap_comp_isClosure {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (cs : Fin m → List Behavior) (hlen : ∀ i, (cs i).length = arity i)
    (hc : ∀ i c, c ∈ cs i → IsClosure c) :
    IsClosure (Algebra.comp cast.raw (payloadMap cs)) := by
  have hm := payloadMap_isClosure cs hc
  apply isClosure_of_extensive_idempotent
  · intro f
    rw [Observation.Behavior.comp_apply]
    exact (hm.extensive f).trans (cast.extensive _)
  · intro f
    have he := cast.payloadMap_comm cs hlen
    have hx := congrArg (fun g => app g (app cast.raw (app (payloadMap cs) f))) he
    simp only [Observation.Behavior.comp_apply] at hx ⊢
    rw [hx, cast.idempotent_all, ← Observation.Behavior.comp_apply,
      ← he, Observation.Behavior.comp_apply, hm.idempotent]

end Hstar.Polynomial
