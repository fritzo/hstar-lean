module

public import Hstar.Hereditary.VariableRepair
import Hstar.Hereditary.HeadComparison
import Hstar.Hereditary.Closure
public import Hstar.Hereditary.Coverage
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! A type-directed repair of finite Böhm trees. Extra binders at an atomic
answer can be erased only through checked eta forwarding. -/

public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open Forwarding

private def repairArgs {m n : Nat} (child : TypeCode → Bohm m → LambdaKappa n) :
    TypeCode → LambdaKappa n → List (Bohm m) → Option (TypeCode × LambdaKappa n)
  | a, e, [] => some (a, e)
  | .atom _, _, _ :: _ => none
  | .arrow a b, e, x :: xs => repairArgs child b (.app e (child a x)) xs

private theorem repairArgs_longHead {m n : Nat} {Γ : Fin n → TypeCode}
    (child : TypeCode → Bohm m → LambdaKappa n) (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, LongForm Γ (child a x) a)
    {a : TypeCode} {e : LambdaKappa n} (he : LongHead Γ e a)
    {b : TypeCode} {u : LambdaKappa n} (hout : repairArgs child a e xs = some (b, u)) :
    LongHead Γ u b := by
  induction xs generalizing a e with
  | nil => rw [repairArgs] at hout; cases hout; exact he
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      exact ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (.app he (hc x (List.mem_cons_self ..) a)) hout

-- A source binder maps to a typed binder or to a forwarding-only variable.
private def repairTree : (fuel : Nat) → {m n : Nat} → (Fin n → TypeCode) →
    (Fin m → Option (Fin n)) → List (Fin m) → TypeCode → Bohm m → LambdaKappa n
  | 0, _, _, _, _, _, _, _ => .bot
  | fuel + 1, _, _, Γ, scope, pending, t, tree =>
    match tree with
    | .bot => .bot
    | .top => .top
    | .join x y => .join (repairTree fuel Γ scope pending t x) (repairTree fuel Γ scope pending t y)
    | .lam body =>
      match t with
      | .arrow a b =>
        .lam (repairTree fuel (Fin.cases a Γ)
          (Fin.cases (some 0) (fun i => (scope i).map Fin.succ)) [] b body)
      | .atom i =>
        repairTree fuel Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0]) (.atom i) body
    | .kon body =>
      match t with
      | .arrow _ b => .kon (repairTree fuel Γ scope [] b body)
      | .atom i =>
        repairTree fuel Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0])
          (.atom i) (body.rename Fin.succ)
    | .head i args =>
      match scope i with
      | none => .top
      | some j =>
        let arity := (domains (Γ j)).length
        let actual := if pending.isEmpty then args.elems else args.elems.take arity
        let trailing := BohmArgs.ofList (args.elems.drop arity)
        if pending.isEmpty || trailing.test (fun b v => etaCompare fuel b v []) pending then
          match repairArgs (repairTree fuel Γ scope []) (Γ j) (.var j) actual with
          | none => .top
          | some (a, e) => repairUse a t e
        else .top

private theorem repairTree_longForm (fuel : Nat) {m n : Nat} (Γ : Fin n → TypeCode)
    (scope : Fin m → Option (Fin n)) (pending : List (Fin m)) (t : TypeCode) (b : Bohm m) :
    LongForm Γ (repairTree fuel Γ scope pending t b) t := by
  induction fuel generalizing m n t with
  | zero => exact .bot _ _
  | succ fuel ih =>
    cases b with
    | bot => exact .bot _ _
    | top => exact .top _ _
    | join x y => exact .join (ih Γ scope pending t x) (ih Γ scope pending t y)
    | lam body =>
      cases t with
      | atom i => exact ih _ _ _ _ _
      | arrow a b => exact .lam (ih _ _ _ _ _)
    | kon body =>
      cases t with
      | atom i => exact ih _ _ _ _ _
      | arrow a b => exact .kon (ih _ _ _ _ _)
    | head i args =>
      simp only [repairTree]
      split
      · exact .top _ _
      · rename_i j _
        split
        · generalize hh : repairArgs _ _ _ _ = result
          cases result with
          | none => exact .top _ _
          | some p =>
            obtain ⟨a, e⟩ := p
            exact repairUse_longForm a t
              (repairArgs_longHead _ _ (fun x _ a => ih Γ scope [] a x) (.var Γ j) hh)
        · exact .top _ _

private theorem repairArgs_upper {m n : Nat}
    (child : TypeCode → Bohm m → LambdaKappa n) (source : Fin m → Behavior)
    (env : Fin n → Behavior) (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, x.denote source ≤ (child a x).denote env)
    {a b : TypeCode} {e u : LambdaKappa n} (hout : repairArgs child a e xs = some (b, u)) :
    applyList (e.denote env) (xs.map (Bohm.denote source)) ≤ u.denote env := by
  induction xs generalizing a e with
  | nil =>
    rw [repairArgs] at hout
    cases hout
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      exact (applyList_mono (app_mono le_rfl (hc x (List.mem_cons_self ..) a)) _).trans
        (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hout)

private theorem repairTree_upper (fuel : Nat) {m n : Nat} (Γ : Fin n → TypeCode)
    (scope : Fin m → Option (Fin n)) (pending : List (Fin m)) (t : TypeCode) (b : Bohm m)
    (source : Fin m → Behavior) (env : Fin n → Behavior)
    (he : ∀ i j, scope i = some j → source i = env j)
    (hp : pending = [] ∨ (domains t).isEmpty) (hw : b.weight ≤ fuel) :
    b.denote source ≤ applyList ((repairTree fuel Γ scope pending t b).denote env) (pending.map source) := by
  induction fuel generalizing m n t with
  | zero =>
    exact False.elim (b.weight_pos.not_ge hw)
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
    | top => simp only [repairTree, Bohm.denote_top]; rw [show (.top : LambdaKappa n).denote env = ⊤ from denote_top, applyList_top]
    | join x y =>
      rw [repairTree, Bohm.denote_join, LambdaKappa.denote_join, applyList_sup]
      change x.weight + y.weight + 1 ≤ fuel + 1 at hw
      exact sup_le_sup (ih Γ scope pending t x source env he hp (by omega))
        (ih Γ scope pending t y source env he hp (by omega))
    | lam body =>
      have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
      cases t with
      | atom i =>
        rw [repairTree]
        apply le_of_app_le
        intro x
        rw [Bohm.denote_lam_apply]
        have hadd := ih Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0]) (.atom i)
          body (Fin.cases x source) env (fun j => Fin.cases (by simp) he j) (Or.inr rfl) hb
        simpa only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
          Fin.cases_succ, Fin.cases_zero, applyList_append, applyList] using hadd
      | arrow a b =>
        obtain rfl := hp.resolve_right (by simp [domains])
        rw [repairTree]
        apply le_of_app_le
        intro x
        change app ((Bohm.lam body).denote source) x ≤ app ((LambdaKappa.lam _).denote env) x
        rw [Bohm.denote_lam_apply, LambdaKappa.denote_lam_apply]
        refine ih (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
          [] b body (Fin.cases x source) (Fin.cases x env) ?_ (Or.inl rfl) hb
        intro i j
        refine Fin.cases ?_ (fun k => ?_) i
        · intro h
          have hj : j = 0 := (Option.some.inj h).symm
          subst j
          rfl
        · intro h
          change (scope k).map Fin.succ = some j at h
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
          exact he k v hv
    | kon body =>
      have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
      cases t with
      | atom i =>
        rw [repairTree]
        apply le_of_app_le
        intro x
        rw [Bohm.denote_kon_apply]
        have hadd := ih Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0]) (.atom i)
          (body.rename Fin.succ) (Fin.cases x source) env (fun j => Fin.cases (by simp) he j) (Or.inr rfl) (by rwa [Bohm.weight_rename])
        rw [Bohm.denote_rename] at hadd
        simpa only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
          Fin.cases_succ, Fin.cases_zero, applyList_append, applyList] using hadd
      | arrow a b =>
        obtain rfl := hp.resolve_right (by simp [domains])
        rw [repairTree]
        apply le_of_app_le
        intro x
        change app (body.kon.denote source) x ≤ app ((LambdaKappa.kon _).denote env) x
        rw [Bohm.denote_kon_apply, LambdaKappa.denote_kon_apply]
        exact ih Γ scope [] b body source env he (Or.inl rfl) hb
    | head i args =>
      rw [repairTree]
      cases hs : scope i with
      | none =>
        rw [show (.top : LambdaKappa n).denote env = ⊤ from denote_top, applyList_top]
        exact _root_.le_top
      | some j =>
        let arity := (domains (Γ j)).length
        let actual := if pending.isEmpty then args.elems else args.elems.take arity
        let trailing := BohmArgs.ofList (args.elems.drop arity)
        let child := fun a x => repairTree fuel Γ scope [] a x
        change _ ≤ applyList ((if pending.isEmpty || trailing.test
          (fun b v => etaCompare fuel b v []) pending then
          match repairArgs child (Γ j) (.var j) actual with
          | none => (LambdaKappa.top : LambdaKappa n)
          | some (a, e) => repairUse a t e
        else .top).denote env) _
        split
        · rename_i htest
          cases hout : repairArgs child (Γ j) (.var j) actual with
          | none =>
            rw [show (.top : LambdaKappa n).denote env = ⊤ from denote_top, applyList_top]
            exact _root_.le_top
          | some p =>
            obtain ⟨a, e⟩ := p
            have hc (x : Bohm m) (hx : x ∈ actual) (a : TypeCode) : x.denote source ≤ (child a x).denote env :=
              ih Γ scope [] a x source env he (Or.inl rfl) (by
                have hm : x ∈ args.elems := by
                  dsimp only [actual] at hx
                  split at hx
                  · exact hx
                  · exact List.mem_of_mem_take hx
                have hargs : args.weight ≤ fuel := by change args.weight + 1 ≤ fuel + 1 at hw; omega
                exact (args.weight_le_of_mem x hm).trans hargs)
            have hf := (repairArgs_upper child source env actual hc hout).trans (repairUse_inflates a t e env)
            rw [Bohm.denote_head_values, BohmArgs.values_elems, he i j hs]
            cases pending with
            | nil => exact hf
            | cons v pending =>
              have htest' : trailing.test (fun b v => etaCompare fuel b v []) (v :: pending) = true := htest
              have hforward := trailing.test_eta_sound fuel (v :: pending) source htest'
              have hsplit : args.elems.map (Bohm.denote source) =
                  actual.map (Bohm.denote source) ++ trailing.values source := by
                rw [Polynomial.args_values_ofList, ← List.map_append]
                exact congrArg _ (List.take_append_drop _ _).symm
              rw [hsplit, applyList_append]
              exact applyList_mono₂ hf hforward
        · rw [show (.top : LambdaKappa n).denote env = ⊤ from denote_top, applyList_top]
          exact _root_.le_top

private theorem repairArgs_length {m n : Nat} (child : TypeCode → Bohm m → LambdaKappa n)
    (a : TypeCode) (e : LambdaKappa n) (xs : List (Bohm m)) :
    match repairArgs child a e xs with
    | none => (domains a).length < xs.length
    | some (b, _) => (domains b).length + xs.length = (domains a).length := by
  induction xs generalizing a e with
  | nil => simp [repairArgs]
  | cons x xs ih =>
    cases a with
    | atom i => simp [repairArgs, domains]
    | arrow a b =>
      have h := ih b (.app e (child a x))
      simp only [repairArgs, domains, List.length_cons]
      cases hh : repairArgs child b (.app e (child a x)) xs with
      | none => rw [hh] at h; omega
      | some v => obtain ⟨t, u⟩ := v; rw [hh] at h; omega

private theorem repairArgs_payload {p : Layout} {m n limit : Nat} (rank : Nat)
    (child : TypeCode → Bohm m → LambdaKappa n) (src : Fin m → Behavior) (env : Fin n → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit →
      (child a x).denote env ≤ rProbe (p := p) rank a (x.denote src))
    {a b : TypeCode} (ha : typeSize a ≤ limit)
    {e u : LambdaKappa n} (hout : repairArgs child a e xs = some (b, u)) :
    u.denote env ≤ applyList (e.denote env)
      (List.zipWith (rProbe (p := p) rank) (domains a) (xs.map (Bohm.denote src))) := by
  induction xs generalizing a e with
  | nil =>
    rw [repairArgs] at hout
    cases hout
    simp only [List.map_nil, List.zipWith_nil_right, applyList]
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      have hh := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (show typeSize b ≤ limit by simp only [typeSize] at ha; omega) hout
      exact hh.trans (applyList_mono (app_mono le_rfl (hc x (List.mem_cons_self ..) a
        (by simp only [typeSize] at ha; omega))) _)

private theorem repairArgs_section {p : Layout} {m n limit : Nat} (rank : Nat)
    (child : TypeCode → Bohm m → LambdaKappa n) (src : Fin m → Behavior) (env : Fin n → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit →
      (child a x).denote env ≤ rProbe (p := p) rank a (x.denote src))
    {a b : TypeCode} (ha : typeSize a ≤ limit)
    {e u : LambdaKappa n} (hout : repairArgs child a e xs = some (b, u)) :
    sProbe (p := p) rank b (u.denote env) ≤
      applyList (sProbe (p := p) rank a (e.denote env)) (xs.map (Bohm.denote src)) := by
  induction xs generalizing a e with
  | nil =>
    rw [repairArgs] at hout
    cases hout
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      have hchild := hc x (List.mem_cons_self ..) a (by simp only [typeSize] at ha; omega)
      have hh := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (show typeSize b ≤ limit by simp only [typeSize] at ha; omega) hout
      let r := retract (p := p) rank
      let s := sectionMap (p := p) rank
      change _ ≤ applyList (app (app (action (.arrow a b) r s).2 (e.denote env)) (x.denote src)) _
      rw [action_section_apply]
      exact hh.trans (applyList_mono (app_mono le_rfl (app_mono le_rfl hchild)) _)

private theorem repairArgs_residual_size {m n : Nat} (child : TypeCode → Bohm m → LambdaKappa n)
    (xs : List (Bohm m)) {a b : TypeCode} {e u : LambdaKappa n}
    (hout : repairArgs child a e xs = some (b, u)) : typeSize b ≤ typeSize a := by
  induction xs generalizing a e with
  | nil => rw [repairArgs] at hout; cases hout; exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a c => have hh := ih hout; simp only [typeSize]; omega

private theorem elems_ofList {m : Nat} (xs : List (Bohm m)) :
    (BohmArgs.ofList xs).elems = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem probe_top {p : Layout} (rank : Nat) (w : Fin p.worlds) (t : TypeCode) :
    rProbe (p := p) rank t ⊤ = ⊤ := by
  induction t with
  | atom i =>
    exact _root_.le_top.antisymm ((applyList_top _).ge.trans (observe_lower rank none ⊤ w))
  | arrow a b _ ih =>
    apply ext
    intro x
    change app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 ⊤) x = _
    rw [action_retract_apply, top_apply, top_apply]
    exact ih

private theorem probe_sup {p : Layout} (rank : Nat) (t : TypeCode) (x y : Behavior) :
    rProbe (p := p) rank t (x ⊔ y) =
      rProbe (p := p) rank t x ⊔ rProbe (p := p) rank t y := by
  induction t generalizing x y with
  | atom i =>
    apply le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
    apply observe_upper
    intro w
    rw [applyList_sup]
    exact sup_le_sup (observe_lower rank none x w) (observe_lower rank none y w)
  | arrow a b _ ih =>
    apply ext
    intro u
    rw [sup_app]
    change app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 (x ⊔ y)) u =
      app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 x) u ⊔
      app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 y) u
    rw [action_retract_apply, action_retract_apply, action_retract_apply, sup_app]
    exact ih _ _

private theorem encoded_reject {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (k : Nat) (hk : k + e.arity ≤ p.width) (hx : xs.length ≤ p.width)
    (h : e.tag ≠ none ∨ xs.length ≠ k + e.arity) :
    applyList (applyList e.value xs) ((probeStack rank w none).drop k) = ⊤ := by
  by_cases hlen : xs.length = k + e.arity
  · obtain ⟨_, _, he⟩ := e.aligned xs rank w none k hk hlen
    rw [he]
    simp [answer, h.resolve_right (not_not_intro hlen)]
  · exact e.unaligned xs rank w none k hk hx hlen

private theorem probe_head_reject {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (t : TypeCode)
    (ha : e.arity ≤ p.width) (hx : xs.length + (domains t).length ≤ p.width)
    (h : e.tag ≠ none ∨ xs.length + (domains t).length ≠ e.arity) :
    rProbe (p := p) rank t (applyList e.value xs) = ⊤ := by
  apply _root_.le_top.antisymm
  apply le_of_applyList_fin (domains t).length
  intro env
  let ys := (List.ofFn env).reverse
  have hy : ys.length = (domains t).length := by simp [ys]
  change applyList ⊤ ys ≤ applyList (rProbe rank t (applyList e.value xs)) ys
  rw [applyList_top, rProbe_args _ _ _ _ hy, ← applyList_append]
  let zs := xs ++ List.zipWith (sProbe (p := p) rank) (domains t) ys
  have hz : zs.length = xs.length + (domains t).length := by simp [zs, hy]
  have he := encoded_reject e zs rank w 0 (by simpa using ha) (by simpa [hz] using hx)
    (by simpa [hz] using h)
  exact he.ge.trans (observe_lower rank none _ w)

private def RepairLower {p : Layout} (rank : Nat) (w : Fin p.worlds) (k : Nat)
    (t : TypeCode) (source target : Behavior) : Prop :=
  match t with
  | .atom _ => target ≤ applyList source ((probeStack rank w none).drop k)
  | .arrow _ _ => target ≤ rProbe (p := p) rank t source

private theorem RepairLower.toProbe {p : Layout} {rank : Nat} {w : Fin p.worlds}
    {t : TypeCode} {source target : Behavior} (h : RepairLower rank w 0 t source target) :
    target ≤ rProbe (p := p) rank t source := by
  cases t with
  | atom i => exact h.trans (observe_lower rank none source w)
  | arrow a b => exact h

private def RepairEnv {p : Layout} {m n : Nat} (Γ : Fin n → TypeCode)
    (scope : Fin m → Option (Fin n)) (enc : Fin m → Encoded p) (rank : Nat)
    (env : Fin n → Behavior) : Prop :=
  ∀ i, match scope i with
  | none => (enc i).tag ≠ none
  | some j => enc i = typedEntry p rank (Γ j) (env j)

private theorem RepairEnv.bindMarker {p : Layout} {m n : Nat} {Γ : Fin n → TypeCode}
    {scope : Fin m → Option (Fin n)} {enc : Fin m → Encoded p} {rank limit fuel : Nat}
    {w : Fin p.worlds} {pending : List (Fin m)} {env : Fin n → Behavior}
    (he : RepairEnv Γ scope enc rank env) (frame : Frame enc limit (fuel + 1) rank w pending) :
    RepairEnv Γ (Fin.cases none scope) frame.nextEnv rank env :=
  fun i => Fin.cases (by simp [Frame.nextEnv, markerEntry]) he i

private theorem RepairEnv.bindTyped {p : Layout} {m n : Nat} {Γ : Fin n → TypeCode}
    {scope : Fin m → Option (Fin n)} {enc : Fin m → Encoded p} {rank : Nat} {env : Fin n → Behavior}
    (he : RepairEnv Γ scope enc rank env) (a : TypeCode) (x : Behavior) :
    RepairEnv (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
      (Fin.cases (typedEntry p rank a x) enc) rank (Fin.cases x env) := by
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  have hj := he j
  cases hs : scope j <;>
    simpa only [Fin.cases_succ, hs, Option.map_none, Option.map_some] using hj

private theorem encoded_values_cases {p : Layout} {m : Nat} (entry : Encoded p)
    (enc : Fin m → Encoded p) :
    (fun i : Fin (m + 1) => (Fin.cases (motive := fun _ => Encoded p) entry enc i).value) =
      (Fin.cases entry.value (fun i => (enc i).value) : Fin (m + 1) → Behavior) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

set_option maxHeartbeats 900000 in
-- This large proof exceeds the default heartbeat limit; profile before raising further.
private theorem repairTree_lower (fuel : Nat) {p : Layout} {m n : Nat} (Γ : Fin n → TypeCode)
    (scope : Fin m → Option (Fin n)) (pending : List (Fin m)) (t : TypeCode) (b : Bohm m)
    (enc : Fin m → Encoded p) (env : Fin n → Behavior) (limit rank : Nat) (w : Fin p.worlds)
    (frame : Frame enc limit fuel rank w pending) (he : RepairEnv Γ scope enc rank env)
    (hΓ : ∀ i, typeSize (Γ i) ≤ limit) (ht : typeSize t ≤ limit)
    (hp : pending = [] ∨ (domains t).isEmpty) (hw : b.weight ≤ fuel) :
    RepairLower rank w pending.length t (b.denote (fun i => (enc i).value))
      ((repairTree fuel Γ scope pending t b).denote env) := by
  induction fuel generalizing m n t w with
  | zero => exact False.elim (b.weight_pos.not_ge hw)
  | succ fuel ih =>
    cases b with
    | bot =>
      rw [Bohm.denote_bot, repairTree, show (.bot : LambdaKappa n).denote env = ⊥ from denote_bottom]
      cases t <;> exact _root_.bot_le
    | top =>
      rw [Bohm.denote_top, repairTree]
      cases t with
      | atom i => unfold RepairLower; rw [applyList_top]; exact _root_.le_top
      | arrow a b => unfold RepairLower; rw [probe_top rank w]; exact _root_.le_top
    | join x y =>
      rw [Bohm.denote_join, repairTree, LambdaKappa.denote_join]
      change x.weight + y.weight + 1 ≤ fuel + 1 at hw
      have hx := ih Γ scope pending t x enc env w (frame.smaller (Nat.le_succ _)) he hΓ ht hp (by omega)
      have hy := ih Γ scope pending t y enc env w (frame.smaller (Nat.le_succ _)) he hΓ ht hp (by omega)
      cases t with
      | atom i =>
        unfold RepairLower at *
        rw [applyList_sup]
        exact sup_le_sup hx hy
      | arrow a b =>
        unfold RepairLower at *
        rw [probe_sup]
        exact sup_le_sup hx hy
    | lam body =>
      have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
      cases t with
      | atom i =>
        rw [repairTree]
        unfold RepairLower
        rw [frame.probe_cons none, applyList, Bohm.denote_lam_apply]
        have h := ih Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0]) (.atom i) body
          frame.nextEnv env w frame.bind (he.bindMarker frame) hΓ ht (Or.inr rfl) hb
        change _ ≤ applyList (body.denote (Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value))) _
        have heq : (fun i => (frame.nextEnv i).value) =
            Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value) :=
          funext (fun i => Fin.cases rfl (fun _ => rfl) i)
        unfold RepairLower at h
        rwa [heq] at h
      | arrow a b =>
        obtain rfl := hp.resolve_right (by simp [domains])
        rw [repairTree]
        unfold RepairLower
        apply le_of_app_le
        intro x
        rw [LambdaKappa.denote_lam_apply]
        change _ ≤ app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 _) x
        rw [action_retract_apply, Bohm.denote_lam_apply]
        have ha : typeSize a ≤ limit := by simp only [typeSize] at ht; omega
        have h := (ih (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ)) [] b body
          (Fin.cases (typedEntry p rank a x) enc) (Fin.cases x env) w (frame.enter_typed a x ha)
          (he.bindTyped a x) (fun i => Fin.cases ha hΓ i) (by simp only [typeSize] at ht; omega)
          (Or.inl rfl) hb).toProbe
        change _ ≤ rProbe rank b
          (body.denote (Fin.cases (typedEntry p rank a x).value (fun i => (enc i).value)))
        rwa [encoded_values_cases] at h
    | kon body =>
      have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
      cases t with
      | atom i =>
        rw [repairTree]
        unfold RepairLower
        rw [frame.probe_cons none, applyList, Bohm.denote_kon_apply]
        have h := ih Γ (Fin.cases none scope) (pending.map Fin.succ ++ [0]) (.atom i)
          (body.rename Fin.succ) frame.nextEnv env w frame.bind (he.bindMarker frame) hΓ ht
          (Or.inr rfl) (by rwa [Bohm.weight_rename])
        simpa only [RepairLower, Bohm.denote_rename, Frame.nextEnv, Fin.cases_succ] using h
      | arrow a b =>
        obtain rfl := hp.resolve_right (by simp [domains])
        rw [repairTree]
        unfold RepairLower
        apply le_of_app_le
        intro x
        rw [LambdaKappa.denote_kon_apply]
        change _ ≤ app (app (action (.arrow a b) (retract (p := p) rank) (sectionMap (p := p) rank)).1 _) x
        rw [action_retract_apply, Bohm.denote_kon_apply]
        exact (ih Γ scope [] b body enc env w (frame.smaller (Nat.le_succ _)) he hΓ
          (by simp only [typeSize] at ht; omega) (Or.inl rfl) hb).toProbe
    | head i args =>
      let src : Fin m → Behavior := fun j => (enc j).value
      let child := fun a x => repairTree fuel Γ scope [] a x
      let xs := args.elems
      have harg : args.weight ≤ fuel := by change args.weight + 1 ≤ fuel + 1 at hw; omega
      have hx : xs.length ≤ fuel := args.length_le_weight.trans harg
      have hwidth : fuel + limit ≤ p.width := by have := frame.width; omega
      have hlimit : limit ≤ p.width := by omega
      have hc (x : Bohm m) (hx : x ∈ xs) (a : TypeCode) (ha : typeSize a ≤ limit) :
          (child a x).denote env ≤ rProbe (p := p) rank a (x.denote src) := by
        have hb := (args.weight_le_of_mem x hx).trans harg
        obtain ⟨w', hframe⟩ := frame.restart (g := fuel) (rank' := rank)
          (by have := x.weight_pos; omega) (Nat.le_succ _) ((Nat.le_succ _).trans frame.rank_le)
        exact (ih Γ scope [] a x enc env w' hframe he hΓ ha (Or.inl rfl) hb).toProbe
      have hi := he i
      rw [repairTree, Bohm.denote_head_values, BohmArgs.values_elems]
      cases hs : scope i with
      | none =>
        simp only [hs] at hi
        cases t with
        | atom j =>
          unfold RepairLower
          rw [encoded_reject (enc i) _ rank w pending.length
            (by have := frame.width; have := frame.envArity i; omega)
            (by simpa only [List.length_map] using hx.trans (show fuel ≤ p.width by have := frame.width; omega))
            (Or.inl hi)]
          exact _root_.le_top
        | arrow a b =>
          obtain rfl := hp.resolve_right (by simp [domains])
          unfold RepairLower
          rw [probe_head_reject (enc i) _ rank w (.arrow a b) ((frame.envArity i).trans hlimit)
            (by rw [List.length_map]; change xs.length + (domains (.arrow a b)).length ≤ p.width
                have := (domains_length_le (.arrow a b)).trans ht; omega)
            (Or.inl hi)]
          exact _root_.le_top
      | some j =>
        simp only [hs] at hi
        let a := Γ j
        let l := (domains a).length
        let rest := BohmArgs.ofList (xs.drop l)
        have ha := hΓ j
        have hi' : (enc i).arity = l := congrArg Encoded.arity hi
        cases t with
        | arrow d t =>
          obtain rfl := hp.resolve_right (by simp [domains])
          unfold RepairLower
          simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte]
          change (match repairArgs child a (.var j) xs with
            | none => LambdaKappa.top
            | some (b, u) => repairUse b (.arrow d t) u).denote env ≤ _
          have hl := repairArgs_length child a (.var j) xs
          cases ho : repairArgs child a (.var j) xs with
          | none =>
            rw [ho] at hl
            change l < xs.length at hl
            have hlen : (xs.map (Bohm.denote src)).length + (domains (.arrow d t)).length ≤ p.width := by
              rw [List.length_map]
              have := (domains_length_le (.arrow d t)).trans ht
              omega
            have hne : (xs.map (Bohm.denote src)).length + (domains (.arrow d t)).length ≠ (enc i).arity := by
              rw [List.length_map, hi']
              omega
            rw [probe_head_reject (enc i) _ rank w (.arrow d t) ((frame.envArity i).trans hlimit)
              hlen (Or.inr hne)]
            exact _root_.le_top
          | some result =>
            obtain ⟨b, u⟩ := result
            have hsize := (repairArgs_residual_size child xs ho).trans (ha.trans hlimit)
            have hsec := repairArgs_section rank child src env xs hc ha ho
            rw [← repairUse_eq_probe rank w b (.arrow d t) hsize (ht.trans hlimit)]
            change rProbe rank (.arrow d t) (sProbe rank b (u.denote env)) ≤
              rProbe rank (.arrow d t) (applyList (enc i).value (xs.map (Bohm.denote src)))
            rw [hi]
            exact app_mono le_rfl hsec
        | atom j' =>
          unfold RepairLower
          have hk : pending.length + (enc i).arity ≤ p.width := by
            have := frame.width
            have := frame.envArity i
            omega
          have hxs : (xs.map (Bohm.denote src)).length ≤ p.width := by
            rw [List.length_map]
            have := frame.width
            omega
          by_cases hlen : xs.length = pending.length + l
          · have holen : (xs.map (Bohm.denote src)).length = pending.length + (enc i).arity := by
              simpa only [List.length_map, hi'] using hlen
            obtain ⟨fields, hf, hev⟩ := (enc i).aligned (xs.map (Bohm.denote src)) rank w none pending.length hk holen
            rw [hev]
            have hrest : rest.elems.length = pending.length := by
              change (BohmArgs.ofList (xs.drop l)).elems.length = _
              rw [elems_ofList, List.length_drop]
              omega
            have hfields : (List.ofFn fields).reverse =
                rest.values src ++ (markers rank w).drop pending.length := by
              simpa only [hi', rest, Polynomial.args_values_ofList, ← List.map_drop] using hf
            cases htest : rest.test (fun b v => etaCompare fuel b v []) pending with
            | false =>
              have herr : guardValue (guards p (rank + 1)) w fields = ⊤ := by
                apply frame.guard_error rest hrest htest fields hfields rank
                intro x hmem v hv hbad
                have hmem' : x ∈ xs := List.mem_of_mem_drop (by
                  simpa only [rest, elems_ofList] using hmem)
                apply observe_failed_eta fuel x v enc limit rank
                · have := frame.width; omega
                · have := frame.worlds; omega
                · exact (Nat.le_succ _).trans frame.rank_le
                · exact fun i => (Nat.le_succ _).trans (frame.envRank i)
                · exact frame.envArity
                · exact frame.distinct
                · exact hv
                · exact (args.weight_le_of_mem x hmem').trans harg
                · exact hbad
              rw [hi, show (typedEntry p rank a (env j)).rank = rank + 1 from rfl, herr, sup_top_eq]
              exact _root_.le_top
            | true =>
              change (if pending.isEmpty || rest.test (fun b v => etaCompare fuel b v []) pending then
                match repairArgs child a (.var j) (if pending.isEmpty then xs else xs.take l) with
                | none => LambdaKappa.top
                | some (b, u) => repairUse b (.atom j') u
              else LambdaKappa.top).denote env ≤ _
              have htake : (if pending.isEmpty then xs else xs.take l) = xs.take l := by
                cases pending with
                | nil => exact (List.take_of_length_le (by simpa using hlen.le)).symm
                | cons v vs => rfl
              rw [htest, Bool.or_true, ite_eq_left rfl, htake]
              have hlen' : (xs.take l).length = l := by rw [List.length_take]; omega
              have hh := repairArgs_length child a (.var j) (xs.take l)
              cases ho : repairArgs child a (.var j) (xs.take l) with
              | none => rw [ho, hlen'] at hh; exact False.elim (Nat.lt_irrefl _ hh)
              | some result =>
                obtain ⟨b, u⟩ := result
                rw [ho, hlen'] at hh
                have hb : (domains b).length = 0 := by change _ + l = l at hh; omega
                have hatom : b = .atom () := by
                  cases b with
                  | atom k => cases k; rfl
                  | arrow c d => simp [domains] at hb
                subst b
                cases j'
                change (repairUse (.atom ()) (.atom ()) u).denote env ≤ _
                rw [repairUse, hi]
                change u.denote env ≤
                  applyList (env j)
                    (List.zipWith (rProbe (p := p) rank) (domains a) ((xs.map (Bohm.denote src)).take l)) ⊔ _
                rw [← List.map_take]
                exact (repairArgs_payload rank child src env (xs.take l)
                  (fun x h a ha => hc x (List.mem_of_mem_take h) a ha) ha ho).trans le_sup_left
          · have hbad : (xs.map (Bohm.denote src)).length ≠ pending.length + (enc i).arity := by
              simpa only [List.length_map, hi'] using hlen
            rw [encoded_reject (enc i) _ rank w pending.length hk hxs (Or.inr hbad)]
            exact _root_.le_top

/-- Finite readback at every one-atom arrow code. -/
def repair (t : TypeCode) (b : Bohm 0) : LambdaKappa 0 :=
  repairTree b.weight Fin.elim0 Fin.elim0 [] t b

theorem repair_longForm (t : TypeCode) (b : Bohm 0) : LongForm Fin.elim0 (repair t b) t :=
  repairTree_longForm _ _ _ _ _ _

theorem repair_typed (t : TypeCode) (b : Bohm 0) : (repair t b).HasType Fin.elim0 t :=
  (repair_longForm t b).typed

theorem raw_le_repair (t : TypeCode) (b : Bohm 0) :
    app (raw t) (b.denote Fin.elim0) ≤ (repair t b).denote Fin.elim0 := by
  have h := repairTree_upper b.weight Fin.elim0 Fin.elim0 [] t b Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (Or.inl rfl) le_rfl
  exact (app_mono le_rfl h).trans_eq (raw_fixes_typed (repair_typed t b))

/-- The finite raw cast is exactly the denotation of the typed repair. -/
theorem raw_finite_eq_repair (t : TypeCode) (b : Bohm 0) :
    app (raw t) (b.denote Fin.elim0) = (repair t b).denote Fin.elim0 := by
  apply le_antisymm (raw_le_repair t b)
  let p := finiteLayout t b
  let w : Fin p.worlds := ⟨0, by simp [p, finiteLayout]⟩
  let enc : Fin 0 → Encoded p := Fin.elim0
  have hf : Frame enc (typeSize t) b.weight b.weight w [] :=
    Frame.start le_rfl (by simp [p, finiteLayout]) le_rfl
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have h := (repairTree_lower b.weight Fin.elim0 Fin.elim0 [] t b enc Fin.elim0
    (typeSize t) b.weight w hf (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) le_rfl (Or.inl rfl) le_rfl).toProbe
  rw [raw_finite_eq_probe]
  have he : (fun i => (enc i).value) = (Fin.elim0 : Fin 0 → Behavior) := funext (fun i => Fin.elim0 i)
  rwa [he] at h

theorem typedOutputCover (t : TypeCode) : TypedOutputCover t :=
  typedOutputCover_of_finite_readback (fun b => ⟨repair t b, repair_typed t b, raw_finite_eq_repair t b⟩)

theorem raw_fixed_iff_typedCover (t : TypeCode) (f : Behavior) :
    app (raw t) f = f ↔ TypedCover t f :=
  raw_fixed_iff_typedCover_of_outputCover (typedOutputCover t) f

/-- An ill-typed argument may raise locally, under a surviving typed head. -/
theorem higher_repair_rejects_argument :
    let a : TypeCode := .atom ()
    let t := ((a.arrow a).arrow a).arrow a
    let b : Bohm 0 := .lam (.head 0 (.cons (.lam (.lam (.head 1 .nil))) .nil))
    let u : LambdaKappa 0 := .lam (.app (.var 0) .top)
    app (raw t) (b.denote Fin.elim0) = u.denote Fin.elim0 := by
  dsimp only
  rw [raw_finite_eq_repair]
  suffices h :
      repair ((((ProbeType.atom ()).arrow (.atom ())).arrow (.atom ())).arrow (.atom ()))
        (.lam (.head 0 (.cons (.lam (.lam (.head 1 .nil))) .nil))) =
        .lam (.app (.var 0) (.lam .top)) by
    rw [h]
    apply ext
    intro x
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    apply congrArg (app x)
    apply ext
    intro y
    change app ((.lam .top : LambdaKappa 1).denote (Fin.cases x Fin.elim0)) y =
      app ((.top : LambdaKappa 1).denote (Fin.cases x Fin.elim0)) y
    rw [LambdaKappa.denote_lam_apply,
      show (.top : LambdaKappa 1).denote (Fin.cases x Fin.elim0) = ⊤ from denote_top, top_apply]
    exact denote_top
  cbv

end Hstar.Hereditary
