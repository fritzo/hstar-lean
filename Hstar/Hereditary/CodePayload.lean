module

public import Hstar.Hereditary.CodeMisuse
import Hstar.ExactArityClashes

/-!
# The payload lower bound for code repairs

Every bound atom receives one exact pair `q` composed with `N` TOP
feedings: the retraction applies its argument to `N` TOPs before `q.1`,
and the section is `q.2` followed by `N` constant binders. The pair at
`any` stays the identity. Misuse is lowered to BOT here and the payload
variable is `q.2`. Then the code repair lies below the cast's instance:

* forwarding-only binders at bound atoms receive TOP;
* surplus and eta-forwarded arguments are absorbed by the `N` constant
  binders of the section;
* a payload variable of arity `k` lies above `fun z1 ... z(k+N) => q.2 BOT`.

Exact-section density then raises the payload variable to TOP.
-/

@[expose] public section

namespace Hstar.Hereditary.CodePayload

open Observation (Behavior)
open Observation.Behavior
open Tagged (domains typeSize domains_length_le domain_size_lt)
open CodeRepair
open CodeMisuse (resultAtom_of_neg domains_pos_of_neg TypesOk crepairArgs_length crepairArgs_residual
  misFill_some)

local notation "TOP" => (Top.top : Behavior)

private theorem bcomp_apply (f g x : Behavior) : app (Algebra.comp f g) x = app f (app g x) :=
  Observation.Behavior.comp_apply f g x

private theorem bid_apply (x : Behavior) : app (Algebra.denote .identity) x = x :=
  Observation.Behavior.identity_apply x

variable {n : Nat}

/-! ## TOP-feeding probes -/

def qpair (q : PairData) (N : Nat) : PairData := composePair q (lowerRaiseIter N)

def qassign (q : PairData) (N : Nat) : Option (Fin n) → PairData :=
  extendAssign (fun _ => qpair q N)

def rQ (q : PairData) (N : Nat) (t : Code n) (x : Behavior) : Behavior :=
  app (probePair (qassign q N) t).1 x

def sQ (q : PairData) (N : Nat) (t : Code n) (x : Behavior) : Behavior :=
  app (probePair (qassign q N) t).2 x

theorem qpair_retract (q : PairData) (N : Nat) (x : Behavior) :
    app (qpair q N).1 x = app q.1 (applyList x (List.replicate N TOP)) := by
  change app (Algebra.comp q.1 (lowerRaiseIter N).1) x = _
  rw [bcomp_apply, lowerRaiseIter_apply]

theorem qpair_section (q : PairData) (N : Nat) (x : Behavior) :
    app (qpair q N).2 x = (app raise)^[N] (app q.2 x) := by
  change app (Algebra.comp (lowerRaiseIter N).2 q.2) x = _
  rw [bcomp_apply, lowerRaiseIter_section]

theorem exact_apply {q : PairData} (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity)
    (x : Behavior) : app q.1 (app q.2 x) = x := by
  rw [← bcomp_apply, hq, bid_apply]

theorem exact_top {q : PairData} (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity) :
    app q.1 TOP = TOP :=
  _root_.le_top.antisymm ((exact_apply hq TOP).ge.trans (app_mono le_rfl _root_.le_top))

theorem rQ_arrow (q : PairData) (N : Nat) (a b : Code n) (f x : Behavior) :
    app (rQ q N (.arrow a b) f) x = rQ q N b (app f (sQ q N a x)) :=
  probe_retract_at _ a b f x

theorem sQ_arrow (q : PairData) (N : Nat) (a b : Code n) (f x : Behavior) :
    app (sQ q N (.arrow a b) f) x = sQ q N b (app f (rQ q N a x)) :=
  probe_section_at _ a b f x

theorem rQ_mono (q : PairData) (N : Nat) (t : Code n) {x y : Behavior} (h : x ≤ y) :
    rQ q N t x ≤ rQ q N t y := app_mono le_rfl h

theorem rQ_top {q : PairData} (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity) (N : Nat)
    (t : Code n) : rQ q N t TOP = TOP := by
  induction t with
  | atom o =>
    cases o with
    | none => exact bid_apply TOP
    | some c =>
      change app (qpair q N).1 TOP = TOP
      rw [qpair_retract, applyList_top, exact_top hq]
  | arrow a b _ ih =>
    apply ext
    intro x
    rw [rQ_arrow, top_apply, top_apply]
    exact ih

/-- A section at a type ending in a bound atom, applied to its arity plus
`N` arguments. -/
theorem sQ_full (q : PairData) (N : Nat) (t : Code n) (c : Fin n) (hc : t.resultAtom = some c)
    (y : Behavior) (zs : List Behavior) (hz : zs.length = (domains t).length + N) :
    applyList (sQ q N t y) zs =
      app q.2 (applyList y (List.zipWith (rQ q N) (domains t) (zs.take (domains t).length))) := by
  conv_lhs => rw [← List.take_append_drop (domains t).length zs, applyList_append]
  rw [sQ, Tagged.probe_section_args _ t y _ (by rw [List.length_take]; omega), hc]
  change applyList (app (qpair q N).2 _) _ = _
  rw [qpair_section, raise_iterate_applyList N _ _ (by rw [List.length_drop]; omega)]
  rfl

theorem rQ_none_args (q : PairData) (N : Nat) (t : Code n) (ht : t.resultAtom = none)
    (F : Behavior) (ys : List Behavior) (hy : ys.length = (domains t).length) :
    applyList (rQ q N t F) ys = applyList F (List.zipWith (sQ q N) (domains t) ys) := by
  rw [rQ, Tagged.probe_retract_args _ t F ys hy, ht]
  exact bid_apply _

/-- `fun z1 ... z(k+N) => q.2 BOT` lies below each section of arity `k`. -/
theorem padConst_le_sQ (q : PairData) (N : Nat) (t : Code n) (hneg : Code.AnyAt false t)
    {l : Nat} (pv : Fin l) (env : Fin l → Behavior) (hp : env pv = q.2) (y : Behavior) :
    (padConst ((domains t).length + N) pv).denote env ≤ sQ q N t y := by
  obtain ⟨c, hc⟩ := resultAtom_of_neg hneg
  apply padConst_le
  intro xs hx
  rw [sQ_full q N t c hc y xs hx, hp]
  exact app_mono le_rfl _root_.bot_le

/-- A fill of arity `J` at a type ending in `any` lies below a probe of a
section applied to `e` surplus arguments, when the arities fit. -/
theorem padConst_le_rQ_none (q : PairData) (N : Nat) (t : Code n) (ht : t.resultAtom = none)
    (a : Code n) (c : Fin n) (hc : a.resultAtom = some c) (y : Behavior) (xs : List Behavior)
    (e : Nat) (hxs : xs.length = (domains a).length + e) (hJ : (domains t).length ≤ N - e)
    (he : e ≤ N) {l : Nat} (pv : Fin l) (env : Fin l → Behavior) (hp : env pv = q.2) :
    (padConst (N - e) pv).denote env ≤ rQ q N t (applyList (sQ q N a y) xs) := by
  apply padConst_le
  intro zs hz
  rw [← List.take_append_drop (domains t).length zs, applyList_append,
    rQ_none_args q N t ht _ _ (by rw [List.length_take]; omega), ← applyList_append,
    ← applyList_append, sQ_full q N a c hc y _ (by simp; omega), hp]
  exact app_mono le_rfl _root_.bot_le

/-! ## Comparing a head conversion with the probe -/

theorem crepairUse_le {q : PairData} (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity)
    (N L : Nat) (hLN : L ≤ N) (a b : Code n)
    (ha : typeSize a ≤ L) (hb : typeSize b ≤ L)
    (hna : Code.AnyAt false a) (hpb : Code.AnyAt true b)
    {k : Nat} (pv mv : Fin k) (e : LambdaKappa k) (env : Fin k → Behavior)
    (hp : env pv = q.2) (hm : env mv = ⊥) :
    (crepairUse N a b pv mv e).denote env ≤ rQ q N b (sQ q N a (e.denote env)) := by
  match a, b with
  | .atom (some i), .atom (some j) =>
    rw [crepairUse]
    split
    · rename_i h
      subst h
      change _ ≤ app (qpair q N).1 (app (qpair q N).2 _)
      rw [qpair_retract, qpair_section, raise_iterate_applyList N _ _ (by simp), exact_apply hq]
    · change env mv ≤ _
      rw [hm]
      exact _root_.bot_le
  | .atom none, _ => exact absurd hna (by simp [Code.AnyAt])
  | .atom (some c), .atom none =>
    rw [crepairUse]
    have h := padConst_le_sQ q N (.atom (some c)) trivial pv env hp (e.denote env)
    rw [show (domains (ProbeType.atom (some c) : Code n)).length + N = N by simp [domains]] at h
    exact h.trans (bid_apply _).ge
  | .atom (some c), .arrow b₁ b₂ =>
    rw [crepairUse]
    unfold misFill
    split
    · rename_i hcond
      have h := padConst_le_rQ_none q N (.arrow b₁ b₂) hcond.1 (.atom (some c)) c rfl
        (e.denote env) [] 0 (by simp [domains]) (by simpa using hcond.2) (Nat.zero_le _) pv env hp
      simpa [applyList] using h
    · change env mv ≤ _
      rw [hm]
      exact _root_.bot_le
  | .arrow a₁ a₂, .atom none =>
    rw [crepairUse]
    exact (padConst_le_sQ q N (.arrow a₁ a₂) hna pv env hp (e.denote env)).trans
      (bid_apply _).ge
  | .arrow a₁ a₂, .atom (some j) =>
    rw [crepairUse]
    change env mv ≤ _
    rw [hm]
    exact _root_.bot_le
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    rw [crepairUse]
    apply le_of_app_le
    intro x
    rw [LambdaKappa.denote_lam_apply, rQ_arrow, sQ_arrow]
    let env' : Fin (k + 1) → Behavior := Fin.cases x env
    have hx := crepairUse_le hq N L hLN b₁ a₁
      (by simp only [typeSize] at hb; omega) (by simp only [typeSize] at ha; omega)
      hpb.1 hna.1 pv.succ mv.succ (.var 0) env' hp hm
    have hy := crepairUse_le hq N L hLN a₂ b₂
      (by simp only [typeSize] at ha; omega) (by simp only [typeSize] at hb; omega)
      hna.2 hpb.2 pv.succ mv.succ
      (.app (e.rename Fin.succ) (crepairUse N b₁ a₁ pv.succ mv.succ (.var 0))) env' hp hm
    change _ ≤ rQ q N b₂ (sQ q N a₂
      (app ((e.rename Fin.succ).denote env')
        ((crepairUse N b₁ a₁ pv.succ mv.succ (.var 0)).denote env'))) at hy
    rw [LambdaKappa.denote_rename] at hy
    exact hy.trans (rQ_mono q N b₂ (app_mono le_rfl (app_mono le_rfl hx)))
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

theorem crepairArgs_payload {q : PairData} {N : Nat} {m k limit : Nat}
    (child : Code n → Bohm m → LambdaKappa k) (src : Fin m → Behavior) (env : Fin k → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit → Code.AnyAt true a →
      (child a x).denote env ≤ rQ q N a (x.denote src))
    {a b : Code n} (ha : typeSize a ≤ limit) (hna : Code.AnyAt false a)
    {e u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    u.denote env ≤ applyList (e.denote env)
      (List.zipWith (rQ q N) (domains a) (xs.map (Bohm.denote src))) := by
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

theorem crepairArgs_section {q : PairData} {N : Nat} {m k limit : Nat}
    (child : Code n → Bohm m → LambdaKappa k) (src : Fin m → Behavior) (env : Fin k → Behavior)
    (xs : List (Bohm m))
    (hc : ∀ x ∈ xs, ∀ a, typeSize a ≤ limit → Code.AnyAt true a →
      (child a x).denote env ≤ rQ q N a (x.denote src))
    {a b : Code n} (ha : typeSize a ≤ limit) (hna : Code.AnyAt false a)
    {e u : LambdaKappa k} (hout : crepairArgs child a e xs = some (b, u)) :
    sQ q N b (u.denote env) ≤ applyList (sQ q N a (e.denote env)) (xs.map (Bohm.denote src)) := by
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
      change _ ≤ applyList (app (sQ q N (.arrow a b) (e.denote env)) (x.denote src)) _
      rw [sQ_arrow]
      exact hh.trans (applyList_mono (app_mono le_rfl (app_mono le_rfl hchild)) _)

theorem crepairArgs_resultAtom {m k : Nat} (child : Code n → Bohm m → LambdaKappa k)
    (xs : List (Bohm m)) {a b : Code n} {e u : LambdaKappa k}
    (hout : crepairArgs child a e xs = some (b, u)) : b.resultAtom = a.resultAtom := by
  induction xs generalizing a e with
  | nil => rw [crepairArgs] at hout; cases hout; rfl
  | cons x xs ih =>
    cases a with
    | atom o => cases hout
    | arrow a1 a2 =>
      rw [crepairArgs] at hout
      have h := ih hout
      exact h

/-! ## The lower bound -/

def PayLower (q : PairData) (N : Nat) (k : Nat) (t : Code n) (source target : Behavior) : Prop :=
  match t with
  | .atom none => target ≤ source
  | .atom (some _) => target ≤ app q.1 (applyList source (List.replicate (N - k) TOP))
  | .arrow _ _ => target ≤ rQ q N t source

theorem PayLower.toProbe {q : PairData} {N : Nat} {t : Code n} {source target : Behavior}
    (h : PayLower q N 0 t source target) : target ≤ rQ q N t source := by
  match t with
  | .atom none => exact h.trans (bid_apply _).ge
  | .atom (some c) =>
    change target ≤ app (qpair q N).1 source
    rw [qpair_retract]
    exact h
  | .arrow a b => exact h

def PayEnv {m k : Nat} (q : PairData) (N : Nat) (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (src : Fin m → Behavior) (env : Fin k → Behavior) : Prop :=
  ∀ i, match scope i with
  | none => src i = TOP
  | some j => src i = sQ q N (Γ j) (env j)

private theorem misFill_le {N : Nat} (t : Code n) (extra : Nat) {l : Nat}
    (pv mv : Fin l) (env : Fin l → Behavior) (hm : env mv = ⊥) (z : Behavior)
    (h : t.resultAtom = none → (domains t).length ≤ N - extra →
      (padConst (N - extra) pv).denote env ≤ z) :
    (misFill N t extra pv mv).denote env ≤ z := by
  unfold misFill
  split
  · rename_i hc
    exact h hc.1 hc.2
  · change env mv ≤ z
    rw [hm]
    exact _root_.bot_le

set_option maxHeartbeats 800000 in
-- This proof follows `CodeMisuse.crepair_lower`; profile before raising further.
theorem crepair_payload_lower {q : PairData} (hq : Algebra.comp q.1 q.2 = Algebra.denote .identity)
    (N fuel : Nat) {m k : Nat} (Γ : Fin k → Code n)
    (scope : Fin m → Option (Fin k)) (pv mv : Fin k) (pending : List (Fin m)) (t : Code n)
    (b : Bohm m) (src : Fin m → Behavior) (env : Fin k → Behavior) (limit : Nat)
    (he : PayEnv q N Γ scope src env) (hΓ : TypesOk Γ scope limit)
    (ht : typeSize t ≤ limit) (htp : Code.AnyAt true t)
    (hpv : env pv = q.2) (hmv : env mv = ⊥) (hN : pending.length + fuel + limit ≤ N)
    (hp : PendingOk pending t) (hw : b.weight ≤ fuel) :
    PayLower q N pending.length t (b.denote src)
      ((crepair N fuel Γ scope pv mv pending t b).denote env) := by
  induction fuel generalizing m k t with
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
      have hi := he i
      unfold paySub
      split
      · rename_i j hj
        simp only [hj] at hi
        rw [hi]
        exact padConst_le_sQ q N (Γ j) (hΓ i j hj).2 pv env hpv (env j)
      · rename_i hj
        simp only [hj] at hi
        rw [hi]
        exact _root_.le_top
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
          change _ ≤ app q.1 (applyList TOP _)
          rw [applyList_top, exact_top hq]; exact _root_.le_top
        | .arrow a b =>
          change _ ≤ rQ q N _ TOP
          rw [rQ_top hq]; exact _root_.le_top
      | join x y =>
        simp only
        rw [Bohm.denote_join, LambdaKappa.denote_join]
        change x.weight + y.weight + 1 ≤ fuel + 1 at hw
        have hx := ih Γ scope pv mv pending t x src env he hΓ ht htp hpv hmv (by omega) hp
          (by omega)
        have hy := ih Γ scope pv mv pending t y src env he hΓ ht htp hpv hmv (by omega) hp
          (by omega)
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          exact sup_le (hx.trans (app_mono le_rfl (applyList_mono le_sup_left _)))
            (hy.trans (app_mono le_rfl (applyList_mono le_sup_right _)))
        | .arrow a b =>
          exact sup_le (hx.trans (rQ_mono q N _ le_sup_left))
            (hy.trans (rQ_mono q N _ le_sup_right))
      | lam body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          simp only
          change _ ≤ app q.1 _
          have hNk : N - pending.length = (N - (pending.length + 1)) + 1 := by omega
          rw [hNk, List.replicate_succ, applyList, Bohm.denote_lam_apply]
          have h := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0])
            (.atom (some c)) body (Fin.cases TOP src) env
            (fun i => Fin.cases rfl (fun j => he j) i) hΓ.bindMarker ht htp hpv hmv
            (by simp; omega) (Or.inr ⟨c, rfl⟩) hb
          have hl : (pending.map Fin.succ ++ [0]).length = pending.length + 1 := by simp
          rw [hl] at h
          exact h
        | .arrow a b =>
          obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
          simp only
          change _ ≤ rQ q N (.arrow a b) _
          apply le_of_app_le
          intro x
          rw [LambdaKappa.denote_lam_apply, rQ_arrow, Bohm.denote_lam_apply]
          have ha : typeSize a ≤ limit := by simp only [typeSize] at ht; omega
          exact (ih (Fin.cases a Γ) (Fin.cases (some 0) (fun i => (scope i).map Fin.succ))
            pv.succ mv.succ [] b body (Fin.cases (sQ q N a x) src) (Fin.cases x env)
            (by
              intro i
              refine Fin.cases rfl (fun j => ?_) i
              have hj := he j
              cases hs : scope j <;>
                simpa only [Fin.cases_succ, hs, Option.map_none, Option.map_some] using hj)
            (hΓ.bindTyped a ha htp.1) (by simp only [typeSize] at ht; omega) htp.2
            (by simpa using hpv) (by simpa using hmv) (by simp at hN ⊢; omega) (Or.inl rfl)
            hb).toProbe
      | kon body =>
        have hb : body.weight ≤ fuel := by change body.weight + 1 ≤ fuel + 1 at hw; omega
        match t with
        | .atom none => exact absurd rfl hne
        | .atom (some c) =>
          simp only
          change _ ≤ app q.1 _
          have hNk : N - pending.length = (N - (pending.length + 1)) + 1 := by omega
          rw [hNk, List.replicate_succ, applyList, Bohm.denote_kon_apply]
          have h := ih Γ (Fin.cases none scope) pv mv (pending.map Fin.succ ++ [0])
            (.atom (some c)) (body.rename Fin.succ) (Fin.cases TOP src) env
            (fun i => Fin.cases rfl (fun j => he j) i) hΓ.bindMarker ht htp hpv hmv
            (by simp; omega) (Or.inr ⟨c, rfl⟩) (by rwa [Bohm.weight_rename])
          have hl : (pending.map Fin.succ ++ [0]).length = pending.length + 1 := by simp
          rw [hl, Bohm.denote_rename] at h
          exact h
        | .arrow a b =>
          obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
          simp only
          change _ ≤ rQ q N (.arrow a b) _
          apply le_of_app_le
          intro x
          rw [LambdaKappa.denote_kon_apply, rQ_arrow, Bohm.denote_kon_apply]
          exact (ih Γ scope pv mv [] b body src env he hΓ
            (by simp only [typeSize] at ht; omega) htp.2 hpv hmv (by simp at hN ⊢; omega)
            (Or.inl rfl) hb).toProbe
      | head i args =>
        let child := fun a x => crepair N fuel Γ scope pv mv [] a x
        let xs := args.elems
        have harg : args.weight ≤ fuel := by change args.weight + 1 ≤ fuel + 1 at hw; omega
        have hx : xs.length ≤ fuel := args.length_le_weight.trans harg
        have hc (x : Bohm m) (hx : x ∈ xs) (a : Code n) (ha : typeSize a ≤ limit)
            (hpa : Code.AnyAt true a) :
            (child a x).denote env ≤ rQ q N a (x.denote src) := by
          have hb := (args.weight_le_of_mem x hx).trans harg
          exact (ih Γ scope pv mv [] a x src env he hΓ ha hpa hpv hmv (by simp; omega)
            (Or.inl rfl) hb).toProbe
        have hi := he i
        simp only
        rw [Bohm.denote_head_values, BohmArgs.values_elems]
        cases hs : scope i with
        | none =>
          simp only [hs] at hi
          rw [hi, applyList_top]
          match t with
          | .atom none => exact absurd rfl hne
          | .atom (some c) =>
            change _ ≤ app q.1 (applyList TOP _)
            rw [applyList_top, exact_top hq]; exact _root_.le_top
          | .arrow a b =>
            change _ ≤ rQ q N _ TOP
            rw [rQ_top hq]; exact _root_.le_top
        | some j =>
          simp only [hs] at hi
          obtain ⟨hsize, hneg⟩ := hΓ i j hs
          obtain ⟨ca, hca⟩ := resultAtom_of_neg hneg
          let a := Γ j
          let l := (domains a).length
          simp only
          rw [hi]
          match t with
          | .atom none => exact absurd rfl hne
          | .arrow d t' =>
            obtain rfl : pending = [] := hpend.resolve_right (by rintro ⟨c, hc⟩; cases hc)
            simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte]
            change (match crepairArgs child a (.var j) xs with
              | none => misFill N (.arrow d t') (xs.length - l) pv mv
              | some (b, u) => crepairUse N b (.arrow d t') pv mv u).denote env ≤
              rQ q N _ _
            have hl := crepairArgs_length child a (.var j) xs
            cases ho : crepairArgs child a (.var j) xs with
            | none =>
              rw [ho] at hl
              change l < xs.length at hl
              simp only
              apply misFill_le _ _ pv mv env hmv
              intro hr hJ
              exact padConst_le_rQ_none q N (.arrow d t') hr a ca hca (env j)
                (xs.map (Bohm.denote src)) (xs.length - l)
                (by rw [List.length_map]; omega) hJ (by have := hJ; omega) pv env hpv
            | some result =>
              obtain ⟨b', u⟩ := result
              simp only
              obtain ⟨hsz, hnb⟩ := crepairArgs_residual child xs ho
              have hsec := crepairArgs_section (q := q) (N := N) child src env xs hc hsize hneg ho
              exact (crepairUse_le hq N limit (by omega) b' (.arrow d t') (hsz.trans hsize) ht
                (hnb hneg) htp pv mv u env hpv hmv).trans (rQ_mono q N _ hsec)
          | .atom (some c) =>
            change _ ≤ app q.1 _
            split
            · rename_i htest
              cases ho : crepairArgs child a (.var j)
                  (if pending.isEmpty then xs else xs.take l) with
              | none =>
                simp only
                rw [misFill_some N _ _ pv mv env (by simp [ProbeType.resultAtom]), hmv]
                exact _root_.bot_le
              | some result =>
                obtain ⟨b', u⟩ := result
                simp only
                have hh := crepairArgs_length child a (.var j)
                  (if pending.isEmpty then xs else xs.take l)
                rw [ho] at hh
                change (domains b').length + _ = l at hh
                have hres := crepairArgs_resultAtom child _ ho
                cases b' with
                | arrow b₁ b₂ =>
                  rw [crepairUse]
                  change env mv ≤ _
                  rw [hmv]
                  exact _root_.bot_le
                | atom o =>
                  cases o with
                  | none =>
                    rw [hca] at hres
                    exact absurd hres (by simp [ProbeType.resultAtom])
                  | some cb =>
                    rw [crepairUse]
                    split
                    · rename_i hcc
                      subst hcc
                      have hact : (if pending.isEmpty then xs else xs.take l).length = l := by
                        simpa [domains] using hh
                      have hxs : xs.length = l + pending.length := by
                        cases hpe : pending with
                        | nil =>
                          rw [hpe] at hact
                          simpa using hact
                        | cons v vs =>
                          rw [hpe] at htest hact
                          simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true,
                            ↓reduceIte] at htest hact
                          have htl := (BohmArgs.ofList (args.elems.drop
                            (domains (Γ j)).length)).test_length _ _ htest
                          have hel : (BohmArgs.ofList (args.elems.drop
                              (domains (Γ j)).length)).elems = xs.drop l := by
                            change (BohmArgs.ofList (xs.drop l)).elems = _
                            clear * -
                            induction xs.drop l with
                            | nil => rfl
                            | cons y ys ih => exact congrArg (List.cons y) ih
                          rw [hel, List.length_drop] at htl
                          rw [List.length_take] at hact
                          simp only [List.length_cons] at htl ⊢
                          omega
                      have hpay := crepairArgs_payload (q := q) (N := N) child src env
                        (if pending.isEmpty then xs else xs.take l)
                        (fun x h a ha hpa => hc x (by
                          split at h
                          · exact h
                          · exact List.mem_of_mem_take h) a ha hpa) hsize hneg ho
                      have htake : (if pending.isEmpty then xs else xs.take l) = xs.take l := by
                        split
                        · exact (List.take_of_length_le (by
                            rename_i hpe
                            rw [List.isEmpty_iff.mp hpe] at hxs
                            simp at hxs
                            omega)).symm
                        · rfl
                      rw [htake, List.map_take] at hpay
                      have hxs' : args.elems.length = l + pending.length := hxs
                      rw [← applyList_append, sQ_full q N a ca hca (env j) _ (by
                        simp only [List.length_append, List.length_map, List.length_replicate]
                        omega), exact_apply hq]
                      have htk : (List.map (Bohm.denote src) xs ++
                          List.replicate (N - pending.length) TOP).take l =
                          (List.map (Bohm.denote src) xs).take l := by
                        rw [List.take_append_of_le_length (by simp; omega)]
                      rw [htk]
                      exact hpay
                    · change env mv ≤ _
                      rw [hmv]
                      exact _root_.bot_le
            · rw [misFill_some N _ _ pv mv env (by simp [ProbeType.resultAtom]), hmv]
              exact _root_.bot_le

end Hstar.Hereditary.CodePayload
