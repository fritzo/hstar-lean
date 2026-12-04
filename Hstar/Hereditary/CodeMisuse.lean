module

public import Hstar.Hereditary.CodeRepair

/-!
# The misuse lower bound for code repairs

The tagged ranked probe of `PrenexClosure`, extended by the identity pair
at `any`, attains every detected misuse of the code repair. The payload
fill is lowered to BOT here: each payload of the source lies above its
BOT-filled copy, whatever its environment. The argument follows the
one-atom proof `repairTree_lower` in `Hstar.Archive.HereditaryRepair`,
with three changes:

* an expected `any` position compares the payload directly;
* a typed variable answers with its payload tagged by its own result atom,
  and the comparison projects the answer at the expected atom;
* a misuse at a type whose result atom is `any` is not observed, and the
  repair fills it through the payload variable, which is BOT here.

Codes are restricted to positive occurrences of `any`: binders have
negative types, whose result atoms are bound type variables.
-/

@[expose] public section

namespace Hstar.Hereditary.CodeMisuse

open Observation (Behavior)
open Observation.Behavior
open Forwarding
open Tagged (domains typeSize domains_length_le domain_size_lt assign proj inj proj_top
  proj_mono proj_sup proj_inj assign_cancel assign_reject assign_section_apply
  assign_retract_apply)
open CodeRepair

local notation "TOP" => (Top.top : Behavior)

variable {n : Nat}

/-! ## Polarity -/

theorem resultAtom_of_neg {t : Code n} (h : Code.AnyAt false t) :
    ∃ c, t.resultAtom = some c := by
  induction t with
  | atom o =>
    cases o with
    | none => exact absurd h (by simp [Code.AnyAt])
    | some c => exact ⟨c, rfl⟩
  | arrow a b _ ihb => exact ihb h.2

theorem domains_pos_of_neg {t : Code n} (h : Code.AnyAt false t) :
    ∀ d ∈ domains t, Code.AnyAt true d := by
  induction t with
  | atom o => intro d hd; cases hd
  | arrow a b _ ihb =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · exact ihb h.2 d hd

theorem domains_neg_of_pos {t : Code n} (h : Code.AnyAt true t) :
    ∀ d ∈ domains t, Code.AnyAt false d := by
  induction t with
  | atom o => intro d hd; cases hd
  | arrow a b _ ihb =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · exact ihb h.2 d hd

/-! ## Tagged probes with the identity at `any` -/

def cassign (p : Layout) (rank : Nat) : Option (Fin n) → PairData := extendAssign (assign p rank)

def rProbe (p : Layout) (rank : Nat) (t : Code n) (x : Behavior) : Behavior :=
  app (probePair (cassign p rank) t).1 x

def sProbe (p : Layout) (rank : Nat) (t : Code n) (x : Behavior) : Behavior :=
  app (probePair (cassign p rank) t).2 x

theorem rProbe_args (p : Layout) (rank : Nat) (t : Code n) (x : Behavior) (xs : List Behavior)
    (h : xs.length = (domains t).length) :
    applyList (rProbe p rank t x) xs =
      app (cassign p rank t.resultAtom).1
        (applyList x (List.zipWith (sProbe p rank) (domains t) xs)) :=
  Tagged.probe_retract_args _ t x xs h

theorem sProbe_args (p : Layout) (rank : Nat) (t : Code n) (x : Behavior) (xs : List Behavior)
    (h : xs.length = (domains t).length) :
    applyList (sProbe p rank t x) xs =
      app (cassign p rank t.resultAtom).2
        (applyList x (List.zipWith (rProbe p rank) (domains t) xs)) :=
  Tagged.probe_section_args _ t x xs h

theorem cassign_retract_some (p : Layout) (rank : Nat) (c : Fin n) (x : Behavior) :
    app (cassign p rank (some c)).1 x = app (proj c) (observe (p := p) rank none x) :=
  assign_retract_apply p rank c x

theorem cassign_retract_none (p : Layout) (rank : Nat) (x : Behavior) :
    app (cassign (n := n) p rank none).1 x = x := Observation.Behavior.identity_apply x

theorem cassign_section_none (p : Layout) (rank : Nat) (x : Behavior) :
    app (cassign (n := n) p rank none).2 x = x := Observation.Behavior.identity_apply x

theorem rProbe_arrow (p : Layout) (rank : Nat) (a b : Code n) (f x : Behavior) :
    app (rProbe p rank (.arrow a b) f) x = rProbe p rank b (app f (sProbe p rank a x)) :=
  probe_retract_at _ a b f x

theorem sProbe_arrow (p : Layout) (rank : Nat) (a b : Code n) (f x : Behavior) :
    app (sProbe p rank (.arrow a b) f) x = sProbe p rank b (app f (rProbe p rank a x)) :=
  probe_section_at _ a b f x

theorem rProbe_mono (p : Layout) (rank : Nat) (t : Code n) {x y : Behavior} (h : x ≤ y) :
    rProbe p rank t x ≤ rProbe p rank t y := app_mono le_rfl h

theorem rProbe_top {p : Layout} (rank : Nat) (w : Fin p.worlds) (t : Code n) :
    rProbe p rank t TOP = TOP := by
  induction t with
  | atom o =>
    cases o with
    | none => exact cassign_retract_none p rank TOP
    | some c =>
      change app (cassign p rank (some c)).1 TOP = TOP
      rw [cassign_retract_some]
      have ho : observe (p := p) rank none TOP = TOP :=
        _root_.le_top.antisymm ((applyList_top _).ge.trans (observe_lower rank none TOP w))
      rw [ho, proj_top]
  | arrow a b _ ih =>
    apply ext
    intro x
    rw [rProbe_arrow, top_apply, top_apply]
    exact ih

/-- A typed variable whose type has result atom `c`. -/
def typedEntry (p : Layout) (rank : Nat) (t : Code n) (c : Fin n) (hc : t.resultAtom = some c)
    (x : Behavior) : Encoded p where
  value := sProbe p rank t x
  arity := (domains t).length
  rank := rank + 1
  tag := none
  marker_arity h := False.elim (h rfl)
  payload xs := inj c (applyList x (List.zipWith (rProbe p rank) (domains t) xs))
  apply_exact xs h := by
    rw [sProbe_args p rank t x xs h, hc]
    exact assign_section_apply p rank c _

theorem frame_enter {p : Layout} {m : Nat} {limit rank fuel : Nat}
    {enc : Fin m → Encoded p} {w : Fin p.worlds}
    (h : Frame enc limit (fuel + 1) rank w []) (e : Encoded p) (htag : e.tag = none)
    (hrank : e.rank = rank + 1) (har : e.arity ≤ limit) :
    Frame (Fin.cases e enc) limit fuel rank w [] := by
  apply Frame.start (by have := h.width; simp only [List.length_nil, Nat.zero_add] at this; omega)
    (by have := h.worlds; omega) ((Nat.le_succ _).trans h.rank_le)
  · intro i
    refine Fin.cases ?_ (fun j => (Nat.le_succ _).trans (h.envRank j)) i
    change fuel ≤ e.rank
    rw [hrank]
    have := h.rank_le
    omega
  · intro i
    exact Fin.cases har h.envArity i
  · intro i j label
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _ _; rfl
    · intro h _; change e.tag = _ at h; rw [htag] at h; cases h
    · intro _ h; change e.tag = _ at h; rw [htag] at h; cases h
    · intro hi hj; exact congrArg Fin.succ (h.distinct i j label hi hj)
  · intro i j
    refine Fin.cases ?_ (fun i hi => ?_) i
    · intro h; change e.tag = _ at h; rw [htag] at h; cases h
    · have := h.used i j hi
      simp at this

/-! ## Rejections -/

theorem encoded_reject {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (k : Nat) (hk : k + e.arity ≤ p.width) (hx : xs.length ≤ p.width)
    (h : e.tag ≠ none ∨ xs.length ≠ k + e.arity) :
    applyList (applyList e.value xs) ((probeStack rank w none).drop k) = TOP := by
  by_cases hlen : xs.length = k + e.arity
  · obtain ⟨_, _, he⟩ := e.aligned xs rank w none k hk hlen
    rw [he]
    simp [answer, h.resolve_right (not_not_intro hlen)]
  · exact e.unaligned xs rank w none k hk hx hlen

theorem probe_head_reject {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (t : Code n) (c : Fin n) (hc : t.resultAtom = some c)
    (ha : e.arity ≤ p.width) (hx : xs.length + (domains t).length ≤ p.width)
    (h : e.tag ≠ none ∨ xs.length + (domains t).length ≠ e.arity) :
    rProbe p rank t (applyList e.value xs) = TOP := by
  apply _root_.le_top.antisymm
  apply le_of_applyList_fin (domains t).length
  intro env
  let ys := (List.ofFn env).reverse
  have hy : ys.length = (domains t).length := by simp [ys]
  change applyList TOP ys ≤ applyList (rProbe p rank t (applyList e.value xs)) ys
  rw [applyList_top, rProbe_args _ _ _ _ _ hy, hc, cassign_retract_some, ← applyList_append]
  let zs := xs ++ List.zipWith (sProbe p rank) (domains t) ys
  have hz : zs.length = xs.length + (domains t).length := by simp [zs, hy]
  have he := encoded_reject e zs rank w 0 (by simpa using ha) (by simpa [hz] using hx)
    (by simpa [hz] using h)
  rw [List.drop_zero] at he
  have ho : observe (p := p) rank none (applyList e.value zs) = TOP :=
    _root_.le_top.antisymm (he.ge.trans (observe_lower rank none _ w))
  rw [ho, proj_top]

/-- A typed variable used at a type with a different number of arguments
is raised, when the expected type ends in a bound atom. -/
theorem probeUse_arity_mismatch {p : Layout} (rank : Nat) (w : Fin p.worlds)
    (a b : Code n) (ca cb : Fin n) (hca : a.resultAtom = some ca) (hcb : b.resultAtom = some cb)
    (ha : typeSize a ≤ p.width) (hb : typeSize b ≤ p.width)
    (hne : (domains b).length ≠ (domains a).length) (y : Behavior) :
    rProbe p rank b (sProbe p rank a y) = TOP := by
  have h := probe_head_reject (typedEntry p rank a ca hca y) [] rank w b cb hcb
    ((domains_length_le a).trans ha) (by simpa using (domains_length_le b).trans hb)
    (Or.inr (by simpa [typedEntry] using hne))
  simpa [typedEntry, applyList] using h

/-! ## Comparing a head conversion with the probe -/

theorem misFill_bot (N : Nat) (t : Code n) (extra : Nat) {l : Nat} (pv mv : Fin l)
    (env : Fin l → Behavior) (hp : env pv = ⊥) (ht : t.resultAtom = none)
    (hJ : (domains t).length ≤ N - extra) :
    (misFill N t extra pv mv).denote env = ⊥ := by
  unfold misFill
  rw [ite_eq_left ⟨ht, hJ⟩]
  exact padConst_bot _ pv env hp

theorem misFill_some (N : Nat) (t : Code n) (extra : Nat) {l : Nat} (pv mv : Fin l)
    (env : Fin l → Behavior) (ht : t.resultAtom ≠ none) :
    (misFill N t extra pv mv).denote env = env mv := by
  unfold misFill
  rw [ite_eq_right (fun h => ht h.1)]
  rfl

/-- The code conversion lies below the tagged probe of a section, when the
payload variable is BOT and the misuse variable is TOP. -/
theorem crepairUse_le {p : Layout} (hworld : 0 < p.worlds) (rank : Nat) (w : Fin p.worlds)
    (N L : Nat) (hL : L ≤ p.width) (hLN : L ≤ N) (a b : Code n)
    (ha : typeSize a ≤ L) (hb : typeSize b ≤ L)
    (hna : Code.AnyAt false a) (hpb : Code.AnyAt true b)
    {k : Nat} (pv mv : Fin k) (e : LambdaKappa k) (env : Fin k → Behavior)
    (hp : env pv = ⊥) (hm : env mv = TOP) :
    (crepairUse N a b pv mv e).denote env ≤ rProbe p rank b (sProbe p rank a (e.denote env)) := by
  match a, b with
  | .atom (some i), .atom (some j) =>
    rw [crepairUse]
    split
    · rename_i h
      subst h
      exact (assign_cancel hworld rank i _).ge
    · rename_i h
      change env mv ≤ app (assign p rank j).1 (app (assign p rank i).2 _)
      rw [hm, assign_reject hworld rank h]
  | .atom none, _ => exact absurd hna (by simp [Code.AnyAt])
  | .atom (some _), .atom none =>
    rw [crepairUse, padConst_bot _ pv env hp]; exact _root_.bot_le
  | .atom (some c), .arrow b₁ b₂ =>
    rw [crepairUse]
    by_cases hr : (ProbeType.arrow b₁ b₂).resultAtom = none
    · rw [misFill_bot N _ 0 pv mv env hp hr (by
        have := (domains_length_le (.arrow b₁ b₂)).trans hb; omega)]
      exact _root_.bot_le
    · rw [misFill_some N _ 0 pv mv env hr, hm]
      obtain ⟨cb, hcb⟩ := Option.ne_none_iff_exists'.mp hr
      rw [probeUse_arity_mismatch rank w _ _ c cb rfl hcb (ha.trans hL) (hb.trans hL)
        (by simp [domains])]
  | .arrow a₁ a₂, .atom none =>
    rw [crepairUse, padConst_bot _ pv env hp]; exact _root_.bot_le
  | .arrow a₁ a₂, .atom (some j) =>
    rw [crepairUse]
    change env mv ≤ _
    rw [hm]
    obtain ⟨ca, hca⟩ := resultAtom_of_neg hna
    rw [probeUse_arity_mismatch rank w _ _ ca j hca rfl (ha.trans hL) (hb.trans hL)
      (by simp [domains])]
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    rw [crepairUse]
    apply le_of_app_le
    intro x
    rw [LambdaKappa.denote_lam_apply, rProbe_arrow, sProbe_arrow]
    let env' : Fin (k + 1) → Behavior := Fin.cases x env
    have hx := crepairUse_le hworld rank w N L hL hLN b₁ a₁
      (by simp only [typeSize] at hb; omega) (by simp only [typeSize] at ha; omega)
      hpb.1 hna.1 pv.succ mv.succ (.var 0) env' hp hm
    have hy := crepairUse_le hworld rank w N L hL hLN a₂ b₂
      (by simp only [typeSize] at ha; omega) (by simp only [typeSize] at hb; omega)
      hna.2 hpb.2 pv.succ mv.succ
      (.app (e.rename Fin.succ) (crepairUse N b₁ a₁ pv.succ mv.succ (.var 0))) env' hp hm
    change _ ≤ rProbe p rank b₂ (sProbe p rank a₂
      (app ((e.rename Fin.succ).denote env')
        ((crepairUse N b₁ a₁ pv.succ mv.succ (.var 0)).denote env'))) at hy
    rw [LambdaKappa.denote_rename] at hy
    exact hy.trans (rProbe_mono p rank b₂ (app_mono le_rfl (app_mono le_rfl hx)))
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

/-! ## Spines of arguments -/

theorem crepairArgs_length {m k : Nat} (child : Code n → Bohm m → LambdaKappa k)
    (a : Code n) (e : LambdaKappa k) (xs : List (Bohm m)) :
    match crepairArgs child a e xs with
    | none => (domains a).length < xs.length
    | some (b, _) => (domains b).length + xs.length = (domains a).length := by
  induction xs generalizing a e with
  | nil => simp [crepairArgs]
  | cons x xs ih =>
    cases a with
    | atom i => simp [crepairArgs, domains]
    | arrow a b =>
      have h := ih b (.app e (child a x))
      simp only [crepairArgs, domains, List.length_cons]
      cases hh : crepairArgs child b (.app e (child a x)) xs with
      | none => rw [hh] at h; omega
      | some v => obtain ⟨t, u⟩ := v; rw [hh] at h; omega

theorem crepairArgs_residual {m k : Nat} (child : Code n → Bohm m → LambdaKappa k)
    (xs : List (Bohm m)) {a b : Code n} {e u : LambdaKappa k}
    (hout : crepairArgs child a e xs = some (b, u)) :
    typeSize b ≤ typeSize a ∧ (Code.AnyAt false a → Code.AnyAt false b) := by
  induction xs generalizing a e with
  | nil => rw [crepairArgs] at hout; cases hout; exact ⟨le_rfl, id⟩
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a c =>
      obtain ⟨h1, h2⟩ := ih hout
      exact ⟨by simp only [typeSize]; omega, fun h => h2 h.2⟩

theorem crepairArgs_payload {p : Layout} {m k limit : Nat} (rank : Nat)
    (child : Code n → Bohm m → LambdaKappa k) (src : Fin m → Behavior) (env : Fin k → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit → Code.AnyAt true a →
      (child a x).denote env ≤ rProbe p rank a (x.denote src))
    {a b : Code n} (ha : typeSize a ≤ limit) (hna : Code.AnyAt false a)
    {e u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    u.denote env ≤ applyList (e.denote env)
      (List.zipWith (rProbe p rank) (domains a) (xs.map (Bohm.denote src))) := by
  induction xs generalizing a e with
  | nil =>
    rw [crepairArgs] at hout
    cases hout
    simp only [List.map_nil, List.zipWith_nil_right, applyList]
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      have hh := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (show typeSize b ≤ limit by simp only [typeSize] at ha; omega) hna.2 hout
      exact hh.trans (applyList_mono (app_mono le_rfl (hc x (List.mem_cons_self ..) a
        (by simp only [typeSize] at ha; omega) hna.1)) _)

theorem crepairArgs_section {p : Layout} {m k limit : Nat} (rank : Nat)
    (child : Code n → Bohm m → LambdaKappa k) (src : Fin m → Behavior) (env : Fin k → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit → Code.AnyAt true a →
      (child a x).denote env ≤ rProbe p rank a (x.denote src))
    {a b : Code n} (ha : typeSize a ≤ limit) (hna : Code.AnyAt false a)
    {e u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    sProbe p rank b (u.denote env) ≤
      applyList (sProbe p rank a (e.denote env)) (xs.map (Bohm.denote src)) := by
  induction xs generalizing a e with
  | nil =>
    rw [crepairArgs] at hout
    cases hout
    exact le_rfl
  | cons x xs ih =>
    cases a with
    | atom i => cases hout
    | arrow a b =>
      have hchild := hc x (List.mem_cons_self ..) a (by simp only [typeSize] at ha; omega) hna.1
      have hh := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (show typeSize b ≤ limit by simp only [typeSize] at ha; omega) hna.2 hout
      change _ ≤ applyList (app (sProbe p rank (.arrow a b) (e.denote env)) (x.denote src)) _
      rw [sProbe_arrow]
      exact hh.trans (applyList_mono (app_mono le_rfl (app_mono le_rfl hchild)) _)

private theorem elems_ofList {m : Nat} (xs : List (Bohm m)) :
    (BohmArgs.ofList xs).elems = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-! ## The lower bound -/

def RepairLower {p : Layout} (rank : Nat) (w : Fin p.worlds) (k : Nat)
    (t : Code n) (source target : Behavior) : Prop :=
  match t with
  | .atom none => target ≤ source
  | .atom (some c) => target ≤ app (proj c) (applyList source ((probeStack rank w none).drop k))
  | .arrow _ _ => target ≤ rProbe p rank t source

theorem RepairLower.toProbe {p : Layout} {rank : Nat} {w : Fin p.worlds}
    {t : Code n} {source target : Behavior} (h : RepairLower rank w 0 t source target) :
    target ≤ rProbe p rank t source := by
  match t with
  | .atom none =>
    change target ≤ app (cassign p rank none).1 source
    rw [cassign_retract_none]
    exact h
  | .atom (some c) =>
    change target ≤ app (cassign p rank (some c)).1 source
    rw [cassign_retract_some]
    exact h.trans (proj_mono c (observe_lower rank none source w))
  | .arrow a b => exact h

def RepairEnv {p : Layout} {m k : Nat} (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (enc : Fin m → Encoded p) (rank : Nat)
    (env : Fin k → Behavior) : Prop :=
  ∀ i, match scope i with
  | none => (enc i).tag ≠ none
  | some j => ∃ c hc, enc i = typedEntry p rank (Γ j) c hc (env j)

theorem RepairEnv.bindMarker {p : Layout} {m k : Nat} {Γ : Fin k → Code n}
    {scope : Fin m → Option (Fin k)} {enc : Fin m → Encoded p} {rank limit fuel : Nat}
    {w : Fin p.worlds} {pending : List (Fin m)} {env : Fin k → Behavior}
    (he : RepairEnv Γ scope enc rank env) (frame : Frame enc limit (fuel + 1) rank w pending) :
    RepairEnv Γ (Fin.cases none scope) frame.nextEnv rank env :=
  fun i => Fin.cases (by simp [Frame.nextEnv, markerEntry]) he i

theorem RepairEnv.bindTyped {p : Layout} {m k : Nat} {Γ : Fin k → Code n}
    {scope : Fin m → Option (Fin k)} {enc : Fin m → Encoded p} {rank : Nat}
    {env : Fin k → Behavior}
    (he : RepairEnv Γ scope enc rank env) (a : Code n) (c : Fin n) (hc : a.resultAtom = some c)
    (x : Behavior) :
    RepairEnv (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
      (Fin.cases (typedEntry p rank a c hc x) enc) rank (Fin.cases x env) := by
  intro i
  refine Fin.cases ⟨c, hc, rfl⟩ (fun j => ?_) i
  have hj := he j
  cases hs : scope j <;>
    simpa only [Fin.cases_succ, hs, Option.map_none, Option.map_some] using hj

private theorem encoded_values_cases {p : Layout} {m : Nat} (entry : Encoded p)
    (enc : Fin m → Encoded p) :
    (fun i : Fin (m + 1) => (Fin.cases (motive := fun _ => Encoded p) entry enc i).value) =
      (Fin.cases entry.value (fun i => (enc i).value) : Fin (m + 1) → Behavior) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Types of the scope are negative and fit the frame. -/
def TypesOk {m k : Nat} (Γ : Fin k → Code n) (scope : Fin m → Option (Fin k)) (limit : Nat) :
    Prop :=
  ∀ i j, scope i = some j → typeSize (Γ j) ≤ limit ∧ Code.AnyAt false (Γ j)

theorem TypesOk.bindMarker {m k : Nat} {Γ : Fin k → Code n} {scope : Fin m → Option (Fin k)}
    {limit : Nat} (h : TypesOk Γ scope limit) :
    TypesOk Γ (Fin.cases none scope : Fin (m + 1) → Option (Fin k)) limit := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj; cases hj
  · exact h i j

theorem TypesOk.bindTyped {m k : Nat} {Γ : Fin k → Code n} {scope : Fin m → Option (Fin k)}
    {limit : Nat} (h : TypesOk Γ scope limit) (a : Code n) (ha : typeSize a ≤ limit)
    (hna : Code.AnyAt false a) :
    TypesOk (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ) :
      Fin (m + 1) → Option (Fin (k + 1))) limit := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj
    cases hj
    exact ⟨ha, hna⟩
  · intro hj
    change (scope i).map Fin.succ = some j at hj
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact h i v hv

set_option maxHeartbeats 1600000 in
-- This large proof follows `repairTree_lower`; profile before raising further.
theorem crepair_lower (N fuel : Nat) {p : Layout} {m k : Nat} (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (pv mv : Fin k) (pending : List (Fin m)) (t : Code n)
    (b : Bohm m) (enc : Fin m → Encoded p) (env : Fin k → Behavior) (limit rank : Nat)
    (w : Fin p.worlds) (frame : Frame enc limit fuel rank w pending)
    (he : RepairEnv Γ scope enc rank env) (hΓ : TypesOk Γ scope limit)
    (ht : typeSize t ≤ limit) (htp : Code.AnyAt true t)
    (hpv : env pv = ⊥) (hmv : env mv = TOP) (hN : limit + fuel ≤ N)
    (hp : PendingOk pending t) (hw : b.weight ≤ fuel) :
    RepairLower rank w pending.length t (b.denote (fun i => (enc i).value))
      ((crepair N fuel Γ scope pv mv pending t b).denote env) := by
  have hworld : 0 < p.worlds := Nat.zero_lt_of_lt w.isLt
  induction fuel generalizing m k t w with
  | zero => exact False.elim (b.weight_pos.not_ge hw)
  | succ fuel ih =>
    simp only [crepair]
    split
    · rename_i hany
      subst hany
      change (b.toLambda.subst _).denote env ≤ b.toLambda.denote _
      rw [LambdaKappa.denote_subst]
      apply LambdaKappa.denote_mono_env
      intro i
      unfold paySub
      split
      · rw [padConst_bot _ pv env hpv]; exact _root_.bot_le
      · change env pv ≤ _; rw [hpv]; exact _root_.bot_le
    · rename_i hne
      have hpend : pending = [] ∨ ∃ c, t = .atom (some c) := hp
      cases b with
      | bot =>
        rw [Bohm.denote_bot, show (LambdaKappa.bot : LambdaKappa k).denote env = ⊥ from denote_bottom]
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) => exact _root_.bot_le
        | .arrow _ _ => exact _root_.bot_le
      | top =>
        rw [Bohm.denote_top]
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          change _ ≤ app (proj c) (applyList TOP _)
          rw [applyList_top, proj_top]; exact _root_.le_top
        | .arrow a b =>
          change _ ≤ rProbe p rank _ TOP
          rw [rProbe_top rank w]; exact _root_.le_top
      | join x y =>
        simp only
        rw [Bohm.denote_join, LambdaKappa.denote_join]
        change x.weight + y.weight + 1 ≤ fuel + 1 at hw
        have hx := ih Γ scope pv mv pending t x enc env w (frame.smaller (Nat.le_succ _)) he hΓ ht
          htp hpv hmv (by omega) hp (by omega)
        have hy := ih Γ scope pv mv pending t y enc env w (frame.smaller (Nat.le_succ _)) he hΓ ht
          htp hpv hmv (by omega) hp (by omega)
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          exact sup_le (hx.trans (proj_mono c (applyList_mono le_sup_left _)))
            (hy.trans (proj_mono c (applyList_mono le_sup_right _)))
        | .arrow a b =>
          exact sup_le (hx.trans (rProbe_mono p rank _ le_sup_left))
            (hy.trans (rProbe_mono p rank _ le_sup_right))
      | lam body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          simp only
          change _ ≤ app (proj c) _
          rw [frame.probe_cons none, applyList, Bohm.denote_lam_apply]
          have h := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0])
            (.atom (some c)) body frame.nextEnv env w frame.bind (he.bindMarker frame)
            hΓ.bindMarker ht htp hpv hmv (by omega) (Or.inr ⟨c, rfl⟩) hb
          change _ ≤ app (proj c) (applyList (body.denote
            (Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value))) _)
          have heq : (fun i => (frame.nextEnv i).value) =
              Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value) :=
            funext (fun i => Fin.cases rfl (fun _ => rfl) i)
          change _ ≤ app (proj c) _ at h
          rwa [heq] at h
        | .arrow a b =>
          obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
          simp only
          change _ ≤ rProbe p rank (.arrow a b) _
          apply le_of_app_le
          intro x
          rw [LambdaKappa.denote_lam_apply, rProbe_arrow, Bohm.denote_lam_apply]
          have ha : typeSize a ≤ limit := by simp only [typeSize] at ht; omega
          obtain ⟨c, hc⟩ := resultAtom_of_neg htp.1
          have h := (ih (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
            pv.succ mv.succ [] b body (Fin.cases (typedEntry p rank a c hc x) enc)
            (Fin.cases x env) w
            (frame_enter frame _ rfl rfl ((domains_length_le a).trans ha))
            (he.bindTyped a c hc x) (hΓ.bindTyped a ha htp.1)
            (by simp only [typeSize] at ht; omega) htp.2 (by simpa using hpv) (by simpa using hmv)
            (by omega) (Or.inl rfl) hb).toProbe
          change _ ≤ rProbe p rank b
            (body.denote (Fin.cases (typedEntry p rank a c hc x).value (fun i => (enc i).value)))
          rwa [encoded_values_cases] at h
      | kon body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          simp only
          change _ ≤ app (proj c) _
          rw [frame.probe_cons none, applyList, Bohm.denote_kon_apply]
          have h := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0])
            (.atom (some c)) (body.rename Fin.succ) frame.nextEnv env w frame.bind
            (he.bindMarker frame) hΓ.bindMarker ht htp hpv hmv (by omega) (Or.inr ⟨c, rfl⟩)
            (by rwa [Bohm.weight_rename])
          change _ ≤ app (proj c) _ at h
          simpa only [Bohm.denote_rename, Frame.nextEnv, Fin.cases_succ] using h
        | .arrow a b =>
          obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
          simp only
          change _ ≤ rProbe p rank (.arrow a b) _
          apply le_of_app_le
          intro x
          rw [LambdaKappa.denote_kon_apply, rProbe_arrow, Bohm.denote_kon_apply]
          exact (ih Γ scope pv mv [] b body enc env w (frame.smaller (Nat.le_succ _)) he hΓ
            (by simp only [typeSize] at ht; omega) htp.2 hpv hmv (by omega) (Or.inl rfl)
            hb).toProbe
      | head i args =>
        let src : Fin m → Behavior := fun j => (enc j).value
        let child := fun a x => crepair N fuel Γ scope pv mv [] a x
        let xs := args.elems
        have harg : args.weight ≤ fuel := by change args.weight + 1 ≤ fuel + 1 at hw; omega
        have hx : xs.length ≤ fuel := args.length_le_weight.trans harg
        have hwidth : fuel + limit ≤ p.width := by have := frame.width; omega
        have hlimit : limit ≤ p.width := by omega
        have hc (x : Bohm m) (hx : x ∈ xs) (a : Code n) (ha : typeSize a ≤ limit)
            (hpa : Code.AnyAt true a) :
            (child a x).denote env ≤ rProbe p rank a (x.denote src) := by
          have hb := (args.weight_le_of_mem x hx).trans harg
          obtain ⟨w', hframe⟩ := frame.restart (g := fuel) (rank' := rank)
            (by have := x.weight_pos; omega) (Nat.le_succ _) ((Nat.le_succ _).trans frame.rank_le)
          exact (ih Γ scope pv mv [] a x enc env w' hframe he hΓ ha hpa hpv hmv (by omega)
            (Or.inl rfl) hb).toProbe
        have hi := he i
        simp only
        rw [Bohm.denote_head_values, BohmArgs.values_elems]
        cases hs : scope i with
        | none =>
          simp only [hs] at hi
          simp only
          match t with
          | .atom none => exact absurd rfl hne
          | .atom (some c) =>
            rw [misFill_some N _ 0 pv mv env (by simp [ProbeType.resultAtom]), hmv]
            change _ ≤ app (proj c) _
            rw [encoded_reject (enc i) _ rank w pending.length
              (by have := frame.width; have := frame.envArity i; omega)
              (by simpa only [List.length_map] using
                hx.trans (show fuel ≤ p.width by have := frame.width; omega))
              (Or.inl hi), proj_top]
          | .arrow a b =>
            obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
            change _ ≤ rProbe p rank _ _
            by_cases hr : (ProbeType.arrow a b).resultAtom = none
            · rw [misFill_bot N _ 0 pv mv env hpv hr (by
                have := (domains_length_le (.arrow a b)).trans ht; omega)]
              exact _root_.bot_le
            · rw [misFill_some N _ 0 pv mv env hr, hmv]
              obtain ⟨cb, hcb⟩ := Option.ne_none_iff_exists'.mp hr
              rw [probe_head_reject (enc i) _ rank w (.arrow a b) cb hcb
                ((frame.envArity i).trans hlimit)
                (by rw [List.length_map]; change xs.length + (domains (.arrow a b)).length ≤ p.width
                    have := (domains_length_le (.arrow a b)).trans ht; omega)
                (Or.inl hi)]
        | some j =>
          simp only [hs] at hi
          obtain ⟨ca, hca, hi⟩ := hi
          obtain ⟨hsize, hneg⟩ := hΓ i j hs
          let a := Γ j
          let l := (domains a).length
          let rest := BohmArgs.ofList (xs.drop l)
          have hi' : (enc i).arity = l := by rw [hi]; rfl
          simp only
          match t with
          | .atom none => exact absurd rfl hne
          | .arrow d t' =>
            obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
            simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte]
            change (match crepairArgs child a (.var j) xs with
              | none => misFill N (.arrow d t') (xs.length - l) pv mv
              | some (b, u) => crepairUse N b (.arrow d t') pv mv u).denote env ≤
              rProbe p rank _ _
            have hl := crepairArgs_length child a (.var j) xs
            cases ho : crepairArgs child a (.var j) xs with
            | none =>
              rw [ho] at hl
              change l < xs.length at hl
              simp only
              by_cases hr : (ProbeType.arrow d t').resultAtom = none
              · rw [misFill_bot N _ _ pv mv env hpv hr (by
                  have := (domains_length_le (.arrow d t')).trans ht; omega)]
                exact _root_.bot_le
              · rw [misFill_some N _ _ pv mv env hr, hmv]
                obtain ⟨cb, hcb⟩ := Option.ne_none_iff_exists'.mp hr
                have hlen : (xs.map (Bohm.denote src)).length + (domains (.arrow d t')).length ≤
                    p.width := by
                  rw [List.length_map]
                  have := (domains_length_le (.arrow d t')).trans ht
                  omega
                have hne' : (xs.map (Bohm.denote src)).length + (domains (.arrow d t')).length ≠
                    (enc i).arity := by
                  rw [List.length_map, hi']
                  omega
                rw [probe_head_reject (enc i) _ rank w (.arrow d t') cb hcb
                  ((frame.envArity i).trans hlimit) hlen (Or.inr hne')]
            | some result =>
              obtain ⟨b', u⟩ := result
              simp only
              obtain ⟨hsz, hnb⟩ := crepairArgs_residual child xs ho
              have hsec := crepairArgs_section rank child src env xs hc hsize hneg ho
              refine (crepairUse_le hworld rank w N limit hlimit (by omega) b' (.arrow d t')
                (hsz.trans hsize) ht (hnb hneg) htp pv mv u env hpv hmv).trans ?_
              change rProbe p rank (.arrow d t') (sProbe p rank b' (u.denote env)) ≤
                rProbe p rank (.arrow d t') (applyList (enc i).value (xs.map (Bohm.denote src)))
              rw [hi]
              exact rProbe_mono p rank _ hsec
          | .atom (some c) =>
            change _ ≤ app (proj c) _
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
              obtain ⟨fields, hf, hev⟩ := (enc i).aligned (xs.map (Bohm.denote src)) rank w none
                pending.length hk holen
              rw [hev, proj_sup]
              have hrest : rest.elems.length = pending.length := by
                change (BohmArgs.ofList (xs.drop l)).elems.length = _
                rw [elems_ofList, List.length_drop]
                omega
              have hfields : (List.ofFn fields).reverse =
                  rest.values src ++ (markers rank w).drop pending.length := by
                simpa only [hi', rest, Polynomial.args_values_ofList, ← List.map_drop] using hf
              cases htest : rest.test (fun b v => etaCompare fuel b v []) pending with
              | false =>
                have herr : guardValue (guards p (rank + 1)) w fields = TOP := by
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
                rw [hi, show (typedEntry p rank a ca hca (env j)).rank = rank + 1 from rfl, herr,
                  proj_top, sup_top_eq]
                exact _root_.le_top
              | true =>
                have htake : (if pending.isEmpty = true then xs else xs.take l) = xs.take l := by
                  cases pending with
                  | nil => exact (List.take_of_length_le (by simpa using hlen.le)).symm
                  | cons v vs => rfl
                change (if (pending.isEmpty || true) = true then
                  match crepairArgs child a (.var j) (if pending.isEmpty = true then xs else xs.take l) with
                  | none => misFill N (.atom (some c))
                      ((if pending.isEmpty = true then xs else xs.take l).length - l) pv mv
                  | some (b, u) => crepairUse N b (.atom (some c)) pv mv u
                  else misFill N (.atom (some c)) 0 pv mv).denote env ≤ _
                rw [Bool.or_true, ite_eq_left rfl, htake]
                have hlen' : (xs.take l).length = l := by rw [List.length_take]; omega
                have hh := crepairArgs_length child a (.var j) (xs.take l)
                cases ho : crepairArgs child a (.var j) (xs.take l) with
                | none => rw [ho, hlen'] at hh; exact False.elim (Nat.lt_irrefl _ hh)
                | some result =>
                  obtain ⟨b', u⟩ := result
                  rw [ho, hlen'] at hh
                  simp only
                  have hb0 : (domains b').length = 0 := by change _ + l = l at hh; omega
                  obtain ⟨_, hnb⟩ := crepairArgs_residual child (xs.take l) ho
                  obtain ⟨cb, hcb⟩ := resultAtom_of_neg (hnb hneg)
                  have hatom : b' = .atom (some cb) := by
                    cases b' with
                    | atom o => cases o with
                      | none => cases hcb
                      | some d => cases hcb; rfl
                    | arrow c d => simp [domains] at hb0
                  subst hatom
                  have hpay := crepairArgs_payload rank child src env (xs.take l)
                    (fun x h a ha hpa => hc x (List.mem_of_mem_take h) a ha hpa) hsize hneg ho
                  rw [List.map_take] at hpay
                  rw [hi]
                  change (crepairUse N (.atom (some cb)) (.atom (some c)) pv mv u).denote env ≤
                    app (proj c) (answer none none (inj ca (applyList (env j)
                      (List.zipWith (rProbe p rank) (domains a)
                        ((xs.map (Bohm.denote src)).take l))))) ⊔ _
                  have hres : ∀ (ys : List (Bohm m)) (a0 b0 : Code n) (e0 u0 : LambdaKappa k),
                      crepairArgs child a0 e0 ys = some (b0, u0) →
                        b0.resultAtom = a0.resultAtom := by
                    intro ys
                    induction ys with
                    | nil => intro a0 b0 e0 u0 h; rw [crepairArgs] at h; cases h; rfl
                    | cons y ys ihy =>
                      intro a0 b0 e0 u0 h
                      cases a0 with
                      | atom o => cases h
                      | arrow a1 a2 => exact ihy a2 b0 _ u0 h
                  have hca' : ca = cb := by
                    have h3 : some cb = some ca := (hres _ _ _ _ _ ho).trans hca
                    exact (Option.some.inj h3).symm
                  subst hca'
                  simp only [answer, ↓reduceIte, proj_inj]
                  rw [crepairUse]
                  split
                  · exact hpay.trans le_sup_left
                  · change env mv ≤ _
                    rw [hmv]
                    exact le_sup_left
            · have hbad : (xs.map (Bohm.denote src)).length ≠ pending.length + (enc i).arity := by
                simpa only [List.length_map, hi'] using hlen
              rw [encoded_reject (enc i) _ rank w pending.length hk hxs (Or.inr hbad), proj_top]
              exact _root_.le_top

end Hstar.Hereditary.CodeMisuse
