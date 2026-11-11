module

public import Hstar.CostDemand
public import Hstar.Solvability
import Hstar.BohmStrictness
import Hstar.ClockedProjection
import Hstar.HeadSpineInversion
import Hstar.JoinedHeadSpine
import Mathlib.Data.List.Forall2

/-! A uniform upper bound by a finite join of payloads gives a cheaper
successful computation of one payload with the original continuation. -/

@[expose] public section

namespace Hstar.Observation

open Behavior

def payloadJoin {k : Nat} (values : Fin k → Behavior) : Behavior :=
  (List.ofFn values).foldr (· ⊔ ·) ⊥

theorem payloadJoin_le {k : Nat} {values : Fin k → Behavior} {v : Behavior}
    (h : ∀ i, values i ≤ v) : payloadJoin values ≤ v := by
  unfold payloadJoin
  have hb : ∀ x ∈ List.ofFn values, x ≤ v := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i
  generalize List.ofFn values = xs at hb ⊢
  induction xs with
  | nil => exact _root_.bot_le
  | cons x xs ih => exact sup_le (hb x List.mem_cons_self) (ih fun y hy => hb y (List.mem_cons_of_mem _ hy))

theorem le_payloadJoin {k : Nat} (values : Fin k → Behavior) (i : Fin k) :
    values i ≤ payloadJoin values := by
  unfold payloadJoin
  have hm : values i ∈ List.ofFn values := List.mem_ofFn.mpr ⟨i, rfl⟩
  generalize List.ofFn values = xs at hm ⊢
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with hx | hrest
    · exact hx.symm ▸ le_sup_left
    · exact (ih hrest).trans le_sup_right

def payloadPending (m k : Nat) : List (Fin m ⊕ Fin k) :=
  (List.ofFn (fun i : Fin m => Sum.inl i)).reverse

theorem payloadPending_values {α : Type} {m k : Nat} (xs : Fin m → α) (ys : Fin k → α) :
    (payloadPending m k).map (Sum.elim xs ys) = (List.ofFn xs).reverse := by
  simp only [payloadPending, List.map_reverse, List.map_ofFn, Function.comp_def, Sum.elim_inl]

private def identifyPayloads (m k : Nat) : Fin m ⊕ Fin k → Fin (m + 1) :=
  Sum.elim Fin.castSucc (fun _ => Fin.last m)

private theorem identifyPayloads_pending (m k : Nat) :
    (payloadPending m k).map (identifyPayloads m k) = etaPending m := by
  simp [identifyPayloads, payloadPending_values, etaPending]

theorem payload_head_spine_inversion (m k : Nat) (v : Fin m ⊕ Fin k)
    (args : List (HeadExpr (Fin m ⊕ Fin k)))
    (h : ∀ env : Fin m ⊕ Fin k → Behavior,
      applyList (env v) (args.map (HeadExpr.eval env)) ≤
        applyList (payloadJoin (fun i => env (.inr i))) ((payloadPending m k).map env)) :
    (∃ i, v = .inr i) ∧
      ∀ env : Fin m ⊕ Fin k → Behavior,
        List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) ((payloadPending m k).map env) := by
  let ρ := identifyPayloads m k
  have hcollapse := head_spine_inversion m (ρ v) (args.map (HeadExpr.rename ρ))
    (fun env => by
      have hle := h (env ∘ ρ)
      have hpay : payloadJoin (fun i => env (ρ (.inr i))) ≤ env (Fin.last m) :=
        payloadJoin_le (fun _ => le_rfl)
      rw [← List.map_map, identifyPayloads_pending] at hle
      simpa only [List.map_map, Function.comp_def, HeadExpr.eval_rename] using
        hle.trans (applyList_mono hpay ((etaPending m).map env)))
  have hv : ∃ i, v = .inr i := by
    cases v with
    | inr i => exact ⟨i, rfl⟩
    | inl i =>
      have he : i.castSucc = Fin.last m := hcollapse.1
      exact False.elim ((Fin.ne_of_lt (Fin.castSucc_lt_last i)) he)
  refine ⟨hv, fun env => ?_⟩
  let merged : Fin (m + 1) → Behavior :=
    Fin.snoc (fun i : Fin m => env (.inl i)) (payloadJoin fun i => env (.inr i))
  have hmerge (a : Fin m ⊕ Fin k) : env a ≤ merged (ρ a) := by
    cases a with
    | inl i => simp only [merged, ρ, identifyPayloads, Sum.elim_inl, Fin.snoc_castSucc, le_rfl]
    | inr i =>
      simp only [merged, ρ, identifyPayloads, Sum.elim_inr, Fin.snoc_last]
      exact le_payloadJoin _ i
  have hp : (etaPending m).map merged = (payloadPending m k).map env := by
    rw [Behavior.etaPending_values]
    simp only [payloadPending, List.map_reverse, List.map_ofFn, Function.comp_def]
  have hr := hcollapse.2 merged
  rw [hp] at hr
  have transport (us : List (HeadExpr (Fin m ⊕ Fin k))) (ys : List Behavior) :
      List.Forall₂ (· ≤ ·) ((us.map (HeadExpr.rename ρ)).map (HeadExpr.eval merged)) ys →
        List.Forall₂ (· ≤ ·) (us.map (HeadExpr.eval env)) ys := by
    induction us generalizing ys with
    | nil => intro hs; cases hs; exact .nil
    | cons u us ih =>
      intro hs
      cases hs with
      | cons hu hs =>
        rw [HeadExpr.eval_rename] at hu
        exact .cons ((u.eval_mono_env hmerge).trans hu) (ih _ hs)
  exact transport args _ hr

theorem finite_payload_spine_cost (fuel m k : Nat) (t : HeadExpr (Fin m ⊕ Fin k))
    (stack : List (HeadExpr (Fin m ⊕ Fin k)))
    (hbound : ∀ env : Fin m ⊕ Fin k → Behavior,
      t.evalStack env stack ≤
        applyList (payloadJoin (fun i => env (.inr i))) ((payloadPending m k).map env))
    (inputs : Fin m → Code) (payloads : Fin k → Code) (ys : List Code)
    (hargs : List.Forall₂ (CostDemand (fuel - 1)) (List.ofFn inputs).reverse ys)
    (hsource : Within fuel (t.instantiate (Sum.elim inputs payloads))
      (stack.map (HeadExpr.instantiate (Sum.elim inputs payloads)))) :
    ∃ (i : Fin k) (cost : Nat), cost ≤ fuel ∧ Within cost (payloads i) ys ∧
      ((∀ v, t ≠ .var v) → cost < fuel) := by
  let codes : Fin m ⊕ Fin k → Code := Sum.elim inputs payloads
  obtain ⟨result, cost, hr, hw, hc, halt⟩ := HeadExposure.replay codes fuel t stack hsource
  have hsem (env : Fin m ⊕ Fin k → Behavior) :
      result.eval env ≤ applyList (payloadJoin (fun i => env (.inr i))) ((payloadPending m k).map env) :=
    (hr.sound env).trans (hbound env)
  cases result with
  | top =>
    have hbot : payloadJoin (fun _ : Fin k => (⊥ : Behavior)) = ⊥ :=
      (payloadJoin_le (fun _ => le_rfl)).antisymm _root_.bot_le
    have he := hsem (fun _ => ⊥)
    change ⊤ ≤ applyList (payloadJoin (fun _ => ⊥)) _ at he
    rw [hbot, applyList_bot] at he
    exact False.elim (not_le_of_gt bot_lt_top he)
  | var v args =>
    have hv : ∀ env : Fin m ⊕ Fin k → Behavior,
        applyList (env v) (args.map (HeadExpr.eval env)) ≤
          applyList (payloadJoin (fun i => env (.inr i))) ((payloadPending m k).map env) := hsem
    obtain ⟨⟨i, rfl⟩, hrel⟩ := payload_head_spine_inversion m k v args hv
    have hcost := uniform_args_cost (cost - 1) (unary_projection_cost (cost - 1))
      args (payloadPending m k) hrel codes
    rw [show (payloadPending m k).map codes = (List.ofFn inputs).reverse from
      payloadPending_values inputs payloads] at hcost
    have hargs' := hargs.imp (fun _ _ h => h.antitone (Nat.sub_le_sub_right hc 1))
    obtain ⟨n, hn, hsuccess⟩ := (CostDemand.refl cost (payloads i)).observe
      (CostDemand.list_trans hcost hargs') hw
    refine ⟨i, n, hn.trans hc, hsuccess, ?_⟩
    intro hnvar
    rcases halt with hlt | htop | ⟨v, hvar⟩
    · exact hn.trans_lt hlt
    · cases htop
    · exact False.elim (hnvar v hvar)

/-- A finite family of independent symbolic payloads suffices for strict
cost descent. The retraction may inspect a join argument nonlinearly. -/
theorem admissible_payload_cover_cost {k : Nat} (r sec : Code)
    (hadm : Algebra.Admissible (ofCode r) (ofCode sec))
    (template : HeadExpr (Fin k)) (hbound : ∀ env : Fin k → Behavior,
      template.eval env ≤ app (ofCode sec) (payloadJoin env))
    (payloads : Fin k → Code) {fuel : Nat} {args : List Code}
    (hsource : Within fuel r (template.instantiate payloads :: args)) :
    ∃ (i : Fin k) (cost : Nat), cost < fuel ∧ Within cost (payloads i) args := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let t : HeadExpr (Fin m ⊕ Fin k) := .const r
  let stack := template.rename Sum.inr :: (payloadPending m k).map HeadExpr.var
  have hb (env : Fin m ⊕ Fin k → Behavior) :
      t.evalStack env stack ≤
        applyList (payloadJoin (fun i => env (.inr i))) ((payloadPending m k).map env) := by
    have he : (template.rename (Sum.inr : Fin k → Fin m ⊕ Fin k)).eval env ≤
        app (ofCode sec) (payloadJoin (fun i => env (.inr i))) := by
      rw [HeadExpr.eval_rename]
      exact hbound _
    have hr := (app_mono (le_rfl : ofCode r ≤ ofCode r) he).trans
      ((Algebra.admissible_iff _ _).mp hadm (payloadJoin (fun i => env (.inr i))))
    simpa only [t, stack, HeadExpr.evalStack, HeadExpr.eval, List.map_cons, List.map_map,
      Function.comp_def, applyList] using applyList_mono hr ((payloadPending m k).map env)
  have hs : stack.map (HeadExpr.instantiate (Sum.elim inputs payloads)) =
      template.instantiate payloads :: args := by
    simp only [stack, List.map_cons, List.map_map, Function.comp_def, HeadExpr.instantiate,
      HeadExpr.instantiate_rename, Sum.elim_inr]
    rw [show (payloadPending m k).map (fun a => Sum.elim inputs payloads a) =
      (List.ofFn inputs).reverse from payloadPending_values inputs payloads, hinputs]
  obtain ⟨i, cost, _, he, hlt⟩ := finite_payload_spine_cost fuel m k t stack hb inputs payloads args
    (by rw [hinputs]; exact CostDemand.list_refl _ _) (by rwa [hs])
  refine ⟨i, cost, hlt ?_, he⟩
  intro v hv
  change (HeadExpr.const r : HeadExpr (Fin m ⊕ Fin k)) = .var v at hv
  cases hv

end Hstar.Observation
