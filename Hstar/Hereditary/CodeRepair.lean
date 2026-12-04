module

public import Hstar.Hereditary.Codes
public import Hstar.Hereditary.PrenexSpines

/-!
# A type-directed repair of finite Böhm trees at codes

This is the code analogue of the one-atom repair `repair` in
`Hstar.Archive.HereditaryRepair`. The output lives in a context with two
extra variables: `pv` fills the free variables of payloads at `any`
positions and `mv` replaces every detected misuse. With both variables set
to TOP the output is a code-typed term above the source; with one of them
set to BOT it is the target of one of the two lower-bound arguments.

The repair at an `any` position keeps the whole source subtree and
replaces each of its free variables by `fun z1 ... zk => P BOT`, where `P`
is the value of `pv` and `k` is the arity of the variable's type plus a
padding `N`. With `P` equal to TOP every free variable becomes TOP.
-/

@[expose] public section

namespace Hstar.Hereditary.CodeRepair

open Observation (Behavior)
open Observation.Behavior
open Tagged (domains typeSize domains_length_le domain_size_lt)

local notation "TOP" => (Top.top : Behavior)

variable {n : Nat}

/-! ## Constant fills -/

/-- `fun z1 ... zk => P BOT`, where `P` is the variable `pv`. -/
def padConst : (k : Nat) → {m : Nat} → Fin m → LambdaKappa m
  | 0, _, pv => .app (.var pv) .bot
  | k + 1, _, pv => .lam (padConst k pv.succ)

theorem padConst_apply (k : Nat) {m : Nat} (pv : Fin m) (env : Fin m → Behavior)
    (xs : List Behavior) (hx : xs.length = k) :
    applyList ((padConst k pv).denote env) xs = app (env pv) ⊥ := by
  induction k generalizing m env xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hx
    change app (env pv) ((LambdaKappa.bot : LambdaKappa m).denote env) = _
    rw [show (LambdaKappa.bot : LambdaKappa m).denote env = ⊥ from denote_bottom]
  | succ k ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      change applyList (app ((LambdaKappa.lam (padConst k pv.succ)).denote env) x) xs = _
      rw [LambdaKappa.denote_lam_apply, ih pv.succ _ xs (Nat.succ.inj hx)]
      rfl

theorem padConst_le (k : Nat) {m : Nat} (pv : Fin m) (env : Fin m → Behavior) (y : Behavior)
    (h : ∀ xs : List Behavior, xs.length = k → app (env pv) ⊥ ≤ applyList y xs) :
    (padConst k pv).denote env ≤ y := by
  apply le_of_applyList_fin k
  intro e
  rw [padConst_apply k pv env _ (by simp)]
  exact h _ (by simp)

theorem padConst_top (k : Nat) {m : Nat} (pv : Fin m) (env : Fin m → Behavior)
    (h : env pv = TOP) : (padConst k pv).denote env = TOP := by
  apply le_antisymm _root_.le_top
  apply le_of_applyList_fin k
  intro e
  rw [applyList_top, padConst_apply k pv env _ (by simp), h, top_apply]

theorem padConst_bot (k : Nat) {m : Nat} (pv : Fin m) (env : Fin m → Behavior)
    (h : env pv = ⊥) : (padConst k pv).denote env = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply padConst_le k pv env
  intro xs _
  rw [h, bot_apply]
  exact _root_.bot_le

theorem padConst_closed (k : Nat) {m : Nat} (pv : Fin m) (env env' : Fin m → Behavior)
    (h : env pv = env' pv) : (padConst k pv).denote env = (padConst k pv).denote env' := by
  apply le_antisymm
  · apply padConst_le k pv env
    intro xs hx
    rw [padConst_apply k pv env' xs hx, h]
  · apply padConst_le k pv env'
    intro xs hx
    rw [padConst_apply k pv env xs hx, h]

/-- The substitution of the free variables of a payload. Typed variables of
arity `k` receive `padConst (k + N) pv`; forwarding-only variables receive
`pv` itself. -/
def paySub (N : Nat) {m k : Nat} (Γ : Fin k → Code n) (scope : Fin m → Option (Fin k))
    (pv : Fin k) (i : Fin m) : LambdaKappa k :=
  match scope i with
  | some j => padConst ((domains (Γ j)).length + N) pv
  | none => .var pv

theorem paySub_closed (N : Nat) {m k : Nat} (Γ : Fin k → Code n) (scope : Fin m → Option (Fin k))
    (pv : Fin k) (i : Fin m) (env env' : Fin k → Behavior) (h : env pv = env' pv) :
    (paySub N Γ scope pv i).denote env = (paySub N Γ scope pv i).denote env' := by
  unfold paySub
  split
  · exact padConst_closed _ pv env env' h
  · exact h

theorem paySub_top (N : Nat) {m k : Nat} (Γ : Fin k → Code n) (scope : Fin m → Option (Fin k))
    (pv : Fin k) (i : Fin m) (env : Fin k → Behavior) (h : env pv = TOP) :
    (paySub N Γ scope pv i).denote env = TOP := by
  unfold paySub
  split
  · exact padConst_top _ pv env h
  · exact h

/-! ## The repair -/

def crepairArgs {m k : Nat} (child : Code n → Bohm m → LambdaKappa k) :
    Code n → LambdaKappa k → List (Bohm m) → Option (Code n × LambdaKappa k)
  | a, e, [] => some (a, e)
  | .atom _, _, _ :: _ => none
  | .arrow a b, e, x :: xs => crepairArgs child b (.app e (child a x)) xs

/-- The fill for a misuse at the expected type `t` after `extra` surplus
arguments. At a type whose result atom is `any` no retraction observes the
misuse; the value lands in a payload and is filled through `pv`. -/
def misFill (N : Nat) (t : Code n) (extra : Nat) {k : Nat} (pv mv : Fin k) : LambdaKappa k :=
  if t.resultAtom = none ∧ (domains t).length ≤ N - extra then padConst (N - extra) pv
  else .var mv

/-- Convert a head of type `a` to the expected type `b`. Arrows
eta-expand, matching bound atoms keep the head, a value at an `any`
position becomes a payload fill, and every other mismatch is a misuse. -/
def crepairUse (N : Nat) (a b : Code n) {k : Nat} (pv mv : Fin k) (e : LambdaKappa k) :
    LambdaKappa k :=
  match a, b with
  | .atom (some i), .atom (some j) => if i = j then e else .var mv
  | .atom none, .atom none => e
  | .atom none, .atom (some _) => .var mv
  | .atom none, .arrow _ _ => .var mv
  | .atom (some _), .atom none => padConst N pv
  | .atom (some _), .arrow b₁ b₂ => misFill N (.arrow b₁ b₂) 0 pv mv
  | .arrow a₁ a₂, .atom none => padConst ((domains (.arrow a₁ a₂)).length + N) pv
  | .arrow _ _, .atom (some _) => .var mv
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    .lam (crepairUse N a₂ b₂ pv.succ mv.succ
      (.app (e.rename Fin.succ) (crepairUse N b₁ a₁ pv.succ mv.succ (.var 0))))
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

/-- The code repair. A source binder maps to a typed binder or to a
forwarding-only variable, as in the one-atom repair. -/
def crepair (N : Nat) : (fuel : Nat) → {m k : Nat} → (Fin k → Code n) →
    (Fin m → Option (Fin k)) → Fin k → Fin k → List (Fin m) → Code n → Bohm m → LambdaKappa k
  | 0, _, _, _, _, _, _, _, _, _ => .bot
  | fuel + 1, _, _, Γ, scope, pv, mv, pending, t, tree =>
    if t = Code.any then tree.toLambda.subst (paySub N Γ scope pv) else
    match tree with
    | .bot => .bot
    | .top => .top
    | .join x y =>
      .join (crepair N fuel Γ scope pv mv pending t x) (crepair N fuel Γ scope pv mv pending t y)
    | .lam body =>
      match t with
      | .arrow a b =>
        .lam (crepair N fuel (Fin.cases a Γ)
          (Fin.cases (some 0) (fun i => (scope i).map Fin.succ)) pv.succ mv.succ [] b body)
      | .atom i =>
        crepair N fuel Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0]) (.atom i) body
    | .kon body =>
      match t with
      | .arrow _ b => .kon (crepair N fuel Γ scope pv mv [] b body)
      | .atom i =>
        crepair N fuel Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0])
          (.atom i) (body.rename Fin.succ)
    | .head i args =>
      match scope i with
      | none => misFill N t 0 pv mv
      | some j =>
        let arity := (domains (Γ j)).length
        let actual := if pending.isEmpty then args.elems else args.elems.take arity
        let trailing := BohmArgs.ofList (args.elems.drop arity)
        if pending.isEmpty || trailing.test (fun b v => etaCompare fuel b v []) pending then
          match crepairArgs (crepair N fuel Γ scope pv mv []) (Γ j) (.var j) actual with
          | none => misFill N t (actual.length - arity) pv mv
          | some (a, e) => crepairUse N a t pv mv e
        else misFill N t 0 pv mv

/-! ## Typing -/

/-- Code-typed forms with a misuse variable `mv` at every type and payloads
which depend only on the fill variable `pv`. -/
inductive CForm : {k : Nat} → (Fin k → Code n) → Fin k → Fin k → LambdaKappa k → Code n → Prop
  | var {k : Nat} (Γ : Fin k → Code n) (pv mv j : Fin k) (hp : j ≠ pv) (hm : j ≠ mv) :
      CForm Γ pv mv (.var j) (Γ j)
  | bot {k : Nat} (Γ : Fin k → Code n) (pv mv : Fin k) (a : Code n) : CForm Γ pv mv .bot a
  | top {k : Nat} (Γ : Fin k → Code n) (pv mv : Fin k) (a : Code n) : CForm Γ pv mv .top a
  | mis {k : Nat} (Γ : Fin k → Code n) (pv mv : Fin k) (a : Code n) : CForm Γ pv mv (.var mv) a
  | app {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {f x : LambdaKappa k} {a b : Code n} :
      CForm Γ pv mv f (.arrow a b) → CForm Γ pv mv x a → CForm Γ pv mv (.app f x) b
  | join {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {x y : LambdaKappa k} {a : Code n} :
      CForm Γ pv mv x a → CForm Γ pv mv y a → CForm Γ pv mv (.join x y) a
  | lam {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {body : LambdaKappa (k + 1)}
      {a b : Code n} :
      CForm (Fin.cases a Γ) pv.succ mv.succ body b → CForm Γ pv mv (.lam body) (.arrow a b)
  | kon {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {body : LambdaKappa k} {a b : Code n} :
      CForm Γ pv mv body b → CForm Γ pv mv (.kon body) (.arrow a b)
  | payload {k : Nat} (Γ : Fin k → Code n) (pv mv : Fin k) (e : LambdaKappa k)
      (h : ∀ env env' : Fin k → Behavior, env pv = env' pv → e.denote env = e.denote env') :
      CForm Γ pv mv e Code.any

/-- The constant TOP or BOT term. -/
def fill {k : Nat} (b : Bool) : LambdaKappa k := if b then .top else .bot

theorem fill_rename {k l : Nat} (b : Bool) (ρ : Fin k → Fin l) :
    (fill b : LambdaKappa k).rename ρ = fill b := by
  cases b <;> rfl

theorem fill_denote {k : Nat} (b : Bool) (env : Fin k → Behavior) :
    (fill b : LambdaKappa k).denote env = if b then TOP else ⊥ := by
  cases b
  · exact denote_bottom
  · exact denote_top

theorem CForm.subst {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {e : LambdaKappa k}
    {a : Code n} (h : CForm Γ pv mv e a) {l : Nat} (Δ : Fin l → Code n)
    (σ : Fin k → LambdaKappa l) (bp bm : Bool) (hp : σ pv = fill bp) (hm : σ mv = fill bm)
    (hv : ∀ j, j ≠ pv → j ≠ mv → ∃ j', σ j = .var j' ∧ Δ j' = Γ j) :
    CodeTyped Δ (e.subst σ) a := by
  induction h generalizing l with
  | var Γ pv mv j hjp hjm =>
    obtain ⟨j', hj, hΔ⟩ := hv j hjp hjm
    change CodeTyped Δ (σ j) _
    rw [hj, ← hΔ]
    exact .var Δ j'
  | bot => exact .bot Δ _
  | top => exact .top Δ _
  | mis Γ pv mv a =>
    change CodeTyped Δ (σ mv) a
    rw [hm]
    cases bm
    · exact .bot Δ a
    · exact .top Δ a
  | app _ _ ihf ihx => exact .app (ihf Δ σ hp hm hv) (ihx Δ σ hp hm hv)
  | join _ _ ihx ihy => exact .join (ihx Δ σ hp hm hv) (ihy Δ σ hp hm hv)
  | @lam k Γ pv mv body a b _ ih =>
    apply CodeTyped.lam
    apply ih (Fin.cases a Δ) (LambdaKappa.liftSub σ)
    · change (σ pv).rename Fin.succ = _
      rw [hp, fill_rename]
    · change (σ mv).rename Fin.succ = _
      rw [hm, fill_rename]
    · intro j
      refine Fin.cases ?_ (fun j hjp hjm => ?_) j
      · intro _ _
        exact ⟨0, rfl, rfl⟩
      · obtain ⟨j', hj, hΔ⟩ := hv j (fun he => hjp (by rw [he])) (fun he => hjm (by rw [he]))
        refine ⟨j'.succ, ?_, hΔ⟩
        change (σ j).rename Fin.succ = _
        rw [hj]
        rfl
  | kon _ ih => exact .kon (ih Δ σ hp hm hv)
  | payload Γ pv mv e he =>
    apply CodeTyped.payload
    intro env env'
    rw [LambdaKappa.denote_subst, LambdaKappa.denote_subst]
    apply he
    rw [hp, fill_denote, fill_denote]

theorem CForm.rename {k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k} {e : LambdaKappa k}
    {a : Code n} (h : CForm Γ pv mv e a) {l : Nat} (Δ : Fin l → Code n) (ρ : Fin k → Fin l)
    (hρ : Function.Injective ρ) (hΔ : ∀ i, Δ (ρ i) = Γ i) :
    CForm Δ (ρ pv) (ρ mv) (e.rename ρ) a := by
  induction h generalizing l with
  | var Γ pv mv j hjp hjm =>
    rw [← hΔ j]
    exact .var Δ _ _ (ρ j) (fun he => hjp (hρ he)) (fun he => hjm (hρ he))
  | bot => exact .bot Δ _ _ _
  | top => exact .top Δ _ _ _
  | mis => exact .mis Δ _ _ _
  | app _ _ ihf ihx => exact .app (ihf Δ ρ hρ hΔ) (ihx Δ ρ hρ hΔ)
  | join _ _ ihx ihy => exact .join (ihx Δ ρ hρ hΔ) (ihy Δ ρ hρ hΔ)
  | @lam k Γ pv mv body a b _ ih =>
    apply CForm.lam
    have h := ih (Fin.cases a Δ) (LambdaKappa.liftRen ρ)
      (by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro he
        · rfl
        · exact absurd he (Fin.succ_ne_zero _).symm
        · exact absurd he (Fin.succ_ne_zero _)
        · exact congrArg Fin.succ (hρ (Fin.succ_injective _ he)))
      (fun i => Fin.cases rfl (fun j => hΔ j) i)
    exact h
  | kon _ ih => exact .kon (ih Δ ρ hρ hΔ)
  | payload Γ pv mv e he =>
    apply CForm.payload
    intro env env' hpv
    rw [LambdaKappa.denote_rename, LambdaKappa.denote_rename]
    exact he _ _ hpv

theorem padConst_cform (k : Nat) {l : Nat} (Γ : Fin l → Code n) (pv mv : Fin l) :
    CForm Γ pv mv (padConst k pv) Code.any :=
  .payload Γ pv mv _ (fun env env' h => padConst_closed k pv env env' h)

theorem padConst_cform_arrow (t : Code n) (J : Nat) {l : Nat} (Γ : Fin l → Code n)
    (pv mv : Fin l) (ht : t.resultAtom = none) (hJ : (domains t).length ≤ J) :
    CForm Γ pv mv (padConst J pv) t := by
  induction t generalizing J l with
  | atom o =>
    obtain rfl : o = none := ht
    exact padConst_cform J Γ pv mv
  | arrow a b _ ih =>
    cases J with
    | zero => simp [domains] at hJ
    | succ J =>
      exact .lam (ih J _ _ _ ht (by simpa [domains] using hJ))

theorem misFill_cform (N : Nat) (t : Code n) (extra : Nat) {l : Nat} (Γ : Fin l → Code n)
    (pv mv : Fin l) : CForm Γ pv mv (misFill N t extra pv mv) t := by
  unfold misFill
  split
  · rename_i h
    exact padConst_cform_arrow t _ Γ pv mv h.1 h.2
  · exact .mis _ _ _ _

theorem misFill_top (N : Nat) (t : Code n) (extra : Nat) {l : Nat} (pv mv : Fin l)
    (env : Fin l → Behavior) (hp : env pv = TOP) (hm : env mv = TOP) :
    (misFill N t extra pv mv).denote env = TOP := by
  unfold misFill
  split
  · exact padConst_top _ pv env hp
  · exact hm

theorem crepairUse_cform (N : Nat) (a b : Code n) {k : Nat} {Γ : Fin k → Code n}
    {pv mv : Fin k} {e : LambdaKappa k} (he : CForm Γ pv mv e a) :
    CForm Γ pv mv (crepairUse N a b pv mv e) b := by
  match a, b with
  | .atom (some i), .atom (some j) =>
    rw [crepairUse]
    split
    · rename_i h
      subst h
      exact he
    · exact .mis _ _ _ _
  | .atom none, .atom none => rw [crepairUse]; exact he
  | .atom none, .atom (some _) => rw [crepairUse]; exact .mis _ _ _ _
  | .atom none, .arrow _ _ => rw [crepairUse]; exact .mis _ _ _ _
  | .atom (some _), .atom none => rw [crepairUse]; exact padConst_cform _ _ _ _
  | .atom (some _), .arrow _ _ => rw [crepairUse]; exact misFill_cform _ _ _ _ _ _
  | .arrow a₁ a₂, .atom none => rw [crepairUse]; exact padConst_cform _ _ _ _
  | .arrow _ _, .atom (some _) => rw [crepairUse]; exact .mis _ _ _ _
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    rw [crepairUse]
    apply CForm.lam
    apply crepairUse_cform N a₂ b₂
    apply CForm.app
    · exact he.rename (Fin.cases b₁ Γ) Fin.succ (Fin.succ_injective _) (fun _ => rfl)
    · exact crepairUse_cform N b₁ a₁
        (.var (Fin.cases b₁ Γ) pv.succ mv.succ 0 (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm)
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

theorem crepairArgs_cform {m k : Nat} {Γ : Fin k → Code n} {pv mv : Fin k}
    (child : Code n → Bohm m → LambdaKappa k) (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, CForm Γ pv mv (child a x) a)
    {a : Code n} {e : LambdaKappa k} (he : CForm Γ pv mv e a)
    {b : Code n} {u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    CForm Γ pv mv u b := by
  induction xs generalizing a e with
  | nil => rw [crepairArgs] at hout; cases hout; exact he
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      exact ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (.app he (hc x (List.mem_cons_self ..) a)) hout

/-- Scope targets avoid the two fill variables. -/
def ScopeAvoids {m k : Nat} (scope : Fin m → Option (Fin k)) (pv mv : Fin k) : Prop :=
  ∀ i j, scope i = some j → j ≠ pv ∧ j ≠ mv

theorem ScopeAvoids.bindTyped {m k : Nat} {scope : Fin m → Option (Fin k)} {pv mv : Fin k}
    (h : ScopeAvoids scope pv mv) :
    ScopeAvoids (Fin.cases (some 0) (fun i => (scope i).map Fin.succ) :
      Fin (m + 1) → Option (Fin (k + 1))) pv.succ mv.succ := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj
    cases hj
    exact ⟨(Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm⟩
  · intro hj
    change (scope i).map Fin.succ = some j at hj
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨h1, h2⟩ := h i v hv
    exact ⟨fun he => h1 (Fin.succ_injective _ he), fun he => h2 (Fin.succ_injective _ he)⟩

theorem ScopeAvoids.bindMarker {m k : Nat} {scope : Fin m → Option (Fin k)} {pv mv : Fin k}
    (h : ScopeAvoids scope pv mv) :
    ScopeAvoids (Fin.cases none scope : Fin (m + 1) → Option (Fin k)) pv mv := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj; cases hj
  · exact h i j

theorem crepair_cform (N fuel : Nat) {m k : Nat} (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (pv mv : Fin k) (hs : ScopeAvoids scope pv mv)
    (pending : List (Fin m)) (t : Code n) (b : Bohm m) :
    CForm Γ pv mv (crepair N fuel Γ scope pv mv pending t b) t := by
  induction fuel generalizing m k t with
  | zero => exact .bot _ _ _ _
  | succ fuel ih =>
    simp only [crepair]
    split
    · rename_i ht
      subst ht
      apply CForm.payload
      intro env env' hpv
      rw [LambdaKappa.denote_subst, LambdaKappa.denote_subst]
      congr 1
      funext i
      exact paySub_closed N Γ scope pv i env env' hpv
    · cases b with
      | bot => exact .bot _ _ _ _
      | top => exact .top _ _ _ _
      | join x y => exact .join (ih Γ scope pv mv hs pending t x) (ih Γ scope pv mv hs pending t y)
      | lam body =>
        cases t with
        | atom i => exact ih Γ _ pv mv hs.bindMarker _ _ _
        | arrow a b => exact .lam (ih _ _ _ _ hs.bindTyped _ _ _)
      | kon body =>
        cases t with
        | atom i => exact ih Γ _ pv mv hs.bindMarker _ _ _
        | arrow a b => exact .kon (ih _ _ _ _ hs _ _ _)
      | head i args =>
        simp only
        split
        · exact misFill_cform _ _ _ _ _ _
        · rename_i j hj
          split
          · generalize hh : crepairArgs _ _ _ _ = result
            cases result with
            | none => exact misFill_cform _ _ _ _ _ _
            | some r =>
              obtain ⟨a, e⟩ := r
              exact crepairUse_cform N a t
                (crepairArgs_cform _ _ (fun x _ a => ih Γ scope pv mv hs [] a x)
                  (.var Γ pv mv j (hs i j hj).1 (hs i j hj).2) hh)
          · exact misFill_cform _ _ _ _ _ _

/-! ## The upper bound -/

theorem crepairUse_inflates (N : Nat) (a b : Code n) {k : Nat} (pv mv : Fin k)
    (e : LambdaKappa k) (env : Fin k → Behavior) (hp : env pv = TOP) (hm : env mv = TOP) :
    e.denote env ≤ (crepairUse N a b pv mv e).denote env := by
  match a, b with
  | .atom (some i), .atom (some j) =>
    rw [crepairUse]
    split
    · exact le_rfl
    · change _ ≤ env mv; rw [hm]; exact _root_.le_top
  | .atom none, .atom none => rw [crepairUse]
  | .atom none, .atom (some _) => rw [crepairUse]; change _ ≤ env mv; rw [hm]; exact _root_.le_top
  | .atom none, .arrow _ _ => rw [crepairUse]; change _ ≤ env mv; rw [hm]; exact _root_.le_top
  | .atom (some _), .atom none => rw [crepairUse, padConst_top _ _ _ hp]; exact _root_.le_top
  | .atom (some _), .arrow _ _ =>
    rw [crepairUse, misFill_top N _ 0 pv mv env hp hm]; exact _root_.le_top
  | .arrow a₁ a₂, .atom none => rw [crepairUse, padConst_top _ _ _ hp]; exact _root_.le_top
  | .arrow _ _, .atom (some _) =>
    rw [crepairUse]; change _ ≤ env mv; rw [hm]; exact _root_.le_top
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    rw [crepairUse]
    apply le_of_app_le
    intro x
    rw [LambdaKappa.denote_lam_apply]
    let env' : Fin (k + 1) → Behavior := Fin.cases x env
    have hx := crepairUse_inflates N b₁ a₁ pv.succ mv.succ (.var 0) env' hp hm
    have hy := crepairUse_inflates N a₂ b₂ pv.succ mv.succ
      (.app (e.rename Fin.succ) (crepairUse N b₁ a₁ pv.succ mv.succ (.var 0))) env' hp hm
    change app ((e.rename Fin.succ).denote env')
      ((crepairUse N b₁ a₁ pv.succ mv.succ (.var 0)).denote env') ≤ _ at hy
    rw [LambdaKappa.denote_rename] at hy
    exact (app_mono le_rfl hx).trans hy
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

theorem crepairArgs_upper {m k : Nat}
    (child : Code n → Bohm m → LambdaKappa k) (source : Fin m → Behavior)
    (env : Fin k → Behavior) (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, x.denote source ≤ (child a x).denote env)
    {a b : Code n} {e u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    applyList (e.denote env) (xs.map (Bohm.denote source)) ≤ u.denote env := by
  induction xs generalizing a e with
  | nil =>
    rw [crepairArgs] at hout
    cases hout
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      exact (applyList_mono (app_mono le_rfl (hc x (List.mem_cons_self ..) a)) _).trans
        (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hout)

/-- Forwarding-only binders occur only at atoms of bound type variables. -/
def PendingOk {α : Type} (pending : List α) (t : Code n) : Prop :=
  pending = [] ∨ ∃ i, t = .atom (some i)

private theorem top_denote {k : Nat} (env : Fin k → Behavior) :
    (LambdaKappa.top : LambdaKappa k).denote env = TOP := denote_top

theorem crepair_upper (N fuel : Nat) {m k : Nat} (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (pv mv : Fin k) (pending : List (Fin m)) (t : Code n)
    (b : Bohm m) (source : Fin m → Behavior) (env : Fin k → Behavior)
    (he : ∀ i j, scope i = some j → source i = env j) (hpv : env pv = TOP) (hmv : env mv = TOP)
    (hp : PendingOk pending t) (hw : b.weight ≤ fuel) :
    b.denote source ≤
      applyList ((crepair N fuel Γ scope pv mv pending t b).denote env) (pending.map source) := by
  induction fuel generalizing m k t with
  | zero =>
    exact False.elim (b.weight_pos.not_ge hw)
  | succ fuel ih =>
    simp only [crepair]
    split
    · rename_i ht
      subst ht
      obtain rfl : pending = [] := hp.resolve_right (by rintro ⟨i, hi⟩; cases hi)
      change b.toLambda.denote source ≤ (b.toLambda.subst _).denote env
      rw [LambdaKappa.denote_subst]
      apply LambdaKappa.denote_mono_env
      intro i
      rw [paySub_top N Γ scope pv i env hpv]
      exact _root_.le_top
    · rename_i hne
      cases b with
      | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
      | top =>
        simp only [Bohm.denote_top]
        rw [show (LambdaKappa.top : LambdaKappa k).denote env = TOP from denote_top, applyList_top]
      | join x y =>
        simp only
        rw [Bohm.denote_join, LambdaKappa.denote_join, applyList_sup]
        change x.weight + y.weight + 1 ≤ fuel + 1 at hw
        exact sup_le_sup (ih Γ scope pv mv pending t x source env he hpv hmv hp (by omega))
          (ih Γ scope pv mv pending t y source env he hpv hmv hp (by omega))
      | lam body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        cases t with
        | atom i =>
          simp only
          apply le_of_app_le
          intro x
          rw [Bohm.denote_lam_apply]
          have hadd := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0]) (.atom i)
            body (Fin.cases x source) env (fun j => Fin.cases (by simp) he j) hpv hmv
            (Or.inr (by
              cases i with
              | none => exact absurd rfl hne
              | some i => exact ⟨i, rfl⟩)) hb
          simpa only [List.map_append, List.map_map, List.map_cons, List.map_nil,
            Function.comp_def, Fin.cases_succ, Fin.cases_zero, applyList_append, applyList] using hadd
        | arrow a b =>
          obtain rfl : pending = [] := hp.resolve_right (by rintro ⟨i, hi⟩; cases hi)
          simp only
          apply le_of_app_le
          intro x
          change app ((Bohm.lam body).denote source) x ≤ app ((LambdaKappa.lam _).denote env) x
          rw [Bohm.denote_lam_apply, LambdaKappa.denote_lam_apply]
          refine ih (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
            pv.succ mv.succ [] b body (Fin.cases x source) (Fin.cases x env) ?_ (by simpa using hpv)
            (by simpa using hmv) (Or.inl rfl) hb
          intro i j
          refine Fin.cases ?_ (fun l => ?_) i
          · intro h
            have hj : j = 0 := (Option.some.inj h).symm
            subst j
            rfl
          · intro h
            change (scope l).map Fin.succ = some j at h
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
            exact he l v hv
      | kon body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        cases t with
        | atom i =>
          simp only
          apply le_of_app_le
          intro x
          rw [Bohm.denote_kon_apply]
          have hadd := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0]) (.atom i)
            (body.rename Fin.succ) (Fin.cases x source) env (fun j => Fin.cases (by simp) he j)
            hpv hmv (Or.inr (by
              cases i with
              | none => exact absurd rfl hne
              | some i => exact ⟨i, rfl⟩)) (by rwa [Bohm.weight_rename])
          rw [Bohm.denote_rename] at hadd
          simpa only [List.map_append, List.map_map, List.map_cons, List.map_nil,
            Function.comp_def, Fin.cases_succ, Fin.cases_zero, applyList_append, applyList] using hadd
        | arrow a b =>
          obtain rfl : pending = [] := hp.resolve_right (by rintro ⟨i, hi⟩; cases hi)
          simp only
          apply le_of_app_le
          intro x
          change app (body.kon.denote source) x ≤ app ((LambdaKappa.kon _).denote env) x
          rw [Bohm.denote_kon_apply, LambdaKappa.denote_kon_apply]
          exact ih Γ scope pv mv [] b body source env he hpv hmv (Or.inl rfl) hb
      | head i args =>
        simp only
        cases hs : scope i with
        | none =>
          rw [misFill_top N _ _ pv mv env hpv hmv, applyList_top]
          exact _root_.le_top
        | some j =>
          simp only
          let arity := (domains (Γ j)).length
          let actual := if pending.isEmpty then args.elems else args.elems.take arity
          let trailing := BohmArgs.ofList (args.elems.drop arity)
          let child := fun a x => crepair N fuel Γ scope pv mv [] a x
          split
          · rename_i htest
            generalize hout : crepairArgs child (Γ j) (.var j) actual = result
            cases result with
            | none =>
              rw [misFill_top N _ _ pv mv env hpv hmv, applyList_top]
              exact _root_.le_top
            | some r =>
              obtain ⟨a, e⟩ := r
              simp only
              have hc (x : Bohm m) (hx : x ∈ actual) (a : Code n) :
                  x.denote source ≤ (child a x).denote env :=
                ih Γ scope pv mv [] a x source env he hpv hmv (Or.inl rfl) (by
                  have hm : x ∈ args.elems := by
                    dsimp only [actual] at hx
                    split at hx
                    · exact hx
                    · exact List.mem_of_mem_take hx
                  have hargs : args.weight ≤ fuel := by
                    change args.weight + 1 ≤ fuel + 1 at hw; omega
                  exact (args.weight_le_of_mem x hm).trans hargs)
              have hf := (crepairArgs_upper child source env actual hc hout).trans
                (crepairUse_inflates N a t pv mv e env hpv hmv)
              rw [Bohm.denote_head_values, BohmArgs.values_elems, he i j hs]
              cases pending with
              | nil => exact hf
              | cons v pending =>
                have htest' : trailing.test (fun b v => etaCompare fuel b v []) (v :: pending) =
                    true := htest
                have hforward := trailing.test_eta_sound fuel (v :: pending) source htest'
                have hsplit : args.elems.map (Bohm.denote source) =
                    actual.map (Bohm.denote source) ++ trailing.values source := by
                  rw [Polynomial.args_values_ofList, ← List.map_append]
                  exact congrArg _ (List.take_append_drop _ _).symm
                rw [hsplit, applyList_append]
                exact applyList_mono₂ hf hforward
          · rw [misFill_top N _ _ pv mv env hpv hmv, applyList_top]
            exact _root_.le_top

end Hstar.Hereditary.CodeRepair
