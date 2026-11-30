module

public import Hstar.Hereditary.TypedSpines

/-! Typed repair of an occurrence used at a different type. The ranked
probes realize the repair uniformly in the variable's value. -/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open Forwarding

mutual

/-- Typed eta-long forms, with constants and joins permitted at every type. -/
inductive LongForm : {n : Nat} → (Fin n → TypeCode) → LambdaKappa n → TypeCode → Prop where
  | head {n : Nat} {Γ : Fin n → TypeCode} {e : LambdaKappa n} :
      LongHead Γ e (.atom ()) → LongForm Γ e (.atom ())
  | bot {n : Nat} (Γ : Fin n → TypeCode) (a : TypeCode) : LongForm Γ .bot a
  | top {n : Nat} (Γ : Fin n → TypeCode) (a : TypeCode) : LongForm Γ .top a
  | join {n : Nat} {Γ : Fin n → TypeCode} {x y : LambdaKappa n} {a : TypeCode} :
      LongForm Γ x a → LongForm Γ y a → LongForm Γ (.join x y) a
  | lam {n : Nat} {Γ : Fin n → TypeCode} {e : LambdaKappa (n + 1)} {a b : TypeCode} :
      LongForm (Fin.cases a Γ) e b → LongForm Γ (.lam e) (.arrow a b)
  | kon {n : Nat} {Γ : Fin n → TypeCode} {e : LambdaKappa n} {a b : TypeCode} :
      LongForm Γ e b → LongForm Γ (.kon e) (.arrow a b)

/-- A variable spine whose arguments are all long forms. It may be
partially applied while the spine is being built. -/
inductive LongHead : {n : Nat} → (Fin n → TypeCode) → LambdaKappa n → TypeCode → Prop where
  | var {n : Nat} (Γ : Fin n → TypeCode) (i : Fin n) : LongHead Γ (.var i) (Γ i)
  | app {n : Nat} {Γ : Fin n → TypeCode} {f x : LambdaKappa n} {a b : TypeCode} :
      LongHead Γ f (.arrow a b) → LongForm Γ x a → LongHead Γ (.app f x) b

end

mutual

theorem LongForm.typed {n : Nat} {Γ : Fin n → TypeCode} {e : LambdaKappa n} {a : TypeCode}
    (h : LongForm Γ e a) : e.HasType Γ a :=
  match h with
  | .head h => h.typed
  | .bot Γ a => .bot Γ a
  | .top Γ a => .top Γ a
  | .join hx hy => .join hx.typed hy.typed
  | .lam hb => .lam hb.typed
  | .kon hb => .kon hb.typed

theorem LongHead.typed {n : Nat} {Γ : Fin n → TypeCode} {e : LambdaKappa n} {a : TypeCode}
    (h : LongHead Γ e a) : e.HasType Γ a :=
  match h with
  | .var Γ i => .var Γ i
  | .app hf hx => .app hf.typed hx.typed

end

mutual

private theorem LongForm.rename {m : Nat} {Γ : Fin m → TypeCode} {e : LambdaKappa m} {a : TypeCode}
    (h : LongForm Γ e a) {n : Nat} {Δ : Fin n → TypeCode}
    (ρ : Fin m → Fin n) (hr : ∀ i, Δ (ρ i) = Γ i) : LongForm Δ (e.rename ρ) a :=
  match h with
  | .head h => .head (h.rename ρ hr)
  | .bot _ a => .bot Δ a
  | .top _ a => .top Δ a
  | .join hx hy => .join (hx.rename ρ hr) (hy.rename ρ hr)
  | .lam hb => .lam (hb.rename (LambdaKappa.liftRen ρ) (fun i => Fin.cases rfl hr i))
  | .kon hb => .kon (hb.rename ρ hr)

private theorem LongHead.rename {m : Nat} {Γ : Fin m → TypeCode} {e : LambdaKappa m} {a : TypeCode}
    (h : LongHead Γ e a) {n : Nat} {Δ : Fin n → TypeCode}
    (ρ : Fin m → Fin n) (hr : ∀ i, Δ (ρ i) = Γ i) : LongHead Δ (e.rename ρ) a :=
  match h with
  | .var _ i => hr i ▸ .var Δ (ρ i)
  | .app hf hx => .app (hf.rename ρ hr) (hx.rename ρ hr)

end

/-- A head used at a different type eta-expands along the common arrow
spine. Its arguments are repaired with the domain types reversed. -/
def repairUse (a b : TypeCode) {n : Nat} (e : LambdaKappa n) : LambdaKappa n :=
  match a, b with
  | .atom _, .atom _ => e
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
    .lam (repairUse a₂ b₂ (.app (e.rename Fin.succ) (repairUse b₁ a₁ (.var 0))))
  | .atom _, .arrow _ _ => .top
  | .arrow _ _, .atom _ => .top
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

theorem repairUse_longForm (a b : TypeCode) {n : Nat} {Γ : Fin n → TypeCode}
    {e : LambdaKappa n} (ht : LongHead Γ e a) : LongForm Γ (repairUse a b e) b := by
  cases a with
  | atom i =>
    cases b with
    | atom j =>
      cases i
      cases j
      rw [repairUse]
      exact .head ht
    | arrow u v => rw [repairUse]; exact .top _ _
  | arrow a₁ a₂ =>
    cases b with
    | atom j => rw [repairUse]; exact .top _ _
    | arrow b₁ b₂ =>
      rw [repairUse]
      apply LongForm.lam
      exact repairUse_longForm a₂ b₂ (.app (ht.rename Fin.succ (fun _ => rfl))
        (repairUse_longForm b₁ a₁ (.var (Fin.cases b₁ Γ) 0)))
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

private theorem repairUse_apply_arrow (a₁ a₂ b₁ b₂ : TypeCode) {n : Nat}
    (e : LambdaKappa n) (env : Fin n → Behavior) (x : Behavior) :
    app ((repairUse (.arrow a₁ a₂) (.arrow b₁ b₂) e).denote env) x =
      (repairUse a₂ b₂ (.app (e.rename Fin.succ) (repairUse b₁ a₁ (.var 0)))).denote
        (Fin.cases x env) := by
  rw [repairUse, LambdaKappa.denote_lam_apply]

theorem repairUse_upper {r s : Behavior} (h : Algebra.Admissible r s) (a b : TypeCode)
    {n : Nat} (e : LambdaKappa n) (env : Fin n → Behavior) :
    rMap r s b (sMap r s a (e.denote env)) ≤ (repairUse a b e).denote env := by
  cases a with
  | atom i =>
    cases b with
    | atom j =>
      rw [repairUse]
      exact (Algebra.admissible_iff r s).mp h _
    | arrow u v => rw [repairUse, show (.top : LambdaKappa n).denote env = ⊤ from denote_top]; exact _root_.le_top
  | arrow a₁ a₂ =>
    cases b with
    | atom j => rw [repairUse, show (.top : LambdaKappa n).denote env = ⊤ from denote_top]; exact _root_.le_top
    | arrow b₁ b₂ =>
      apply le_of_app_le
      intro x
      rw [repairUse_apply_arrow]
      change app (app (action (.arrow b₁ b₂) r s).1
        (app (action (.arrow a₁ a₂) r s).2 (e.denote env))) x ≤ _
      rw [action_retract_apply, action_section_apply]
      let env' : Fin (n + 1) → Behavior := Fin.cases x env
      have hx := repairUse_upper h b₁ a₁ (.var 0) env'
      have hy := repairUse_upper h a₂ b₂ (.app (e.rename Fin.succ) (repairUse b₁ a₁ (.var 0))) env'
      change rMap r s b₂ (sMap r s a₂ (app (e.denote env) (rMap r s a₁ (sMap r s b₁ x)))) ≤ _
      change rMap r s b₂ (sMap r s a₂
        (app ((e.rename Fin.succ).denote env') ((repairUse b₁ a₁ (.var 0)).denote env'))) ≤ _ at hy
      rw [LambdaKappa.denote_rename] at hy
      exact (app_mono le_rfl (app_mono le_rfl (app_mono le_rfl hx))).trans hy
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

theorem repairUse_inflates (a b : TypeCode) {n : Nat} (e : LambdaKappa n)
    (env : Fin n → Behavior) : e.denote env ≤ (repairUse a b e).denote env := by
  have h := repairUse_upper Algebra.admissible_identity a b e env
  simpa only [rMap, sMap, action_identity, Behavior.identity_apply] using h

private theorem probeUse_arity_mismatch {p : Layout} (rank : Nat) (w : Fin p.worlds)
    (a b : TypeCode) (ha : typeSize a ≤ p.width) (hb : typeSize b ≤ p.width)
    (hne : (domains b).length ≠ (domains a).length) (y : Behavior) :
    rProbe (p := p) rank b (sProbe (p := p) rank a y) = ⊤ := by
  apply _root_.le_top.antisymm
  apply le_of_applyList_fin (domains b).length
  intro env
  let xs := (List.ofFn env).reverse
  have hl : xs.length = (domains b).length := by simp [xs]
  change applyList ⊤ xs ≤ applyList (rProbe rank b (sProbe rank a y)) xs
  rw [applyList_top, rProbe_args _ _ _ _ hl]
  let e := typedEntry p rank a y
  let zs := List.zipWith (sProbe (p := p) rank) (domains b) xs
  have hz : zs.length = (domains b).length := by simp [zs, hl]
  have he := e.unaligned zs rank w none 0
    (by simpa only [e, typedEntry, Nat.zero_add] using (domains_length_le a).trans ha)
    (hz.le.trans ((domains_length_le b).trans hb))
    (by simpa only [hz, e, typedEntry, Nat.zero_add] using hne)
  simp only [List.drop_zero] at he
  exact he.ge.trans (observe_lower rank none _ w)

theorem repairUse_eq_probe {p : Layout} (rank : Nat) (w : Fin p.worlds) (a b : TypeCode)
    (ha : typeSize a ≤ p.width) (hb : typeSize b ≤ p.width)
    {n : Nat} (e : LambdaKappa n) (env : Fin n → Behavior) :
    rProbe (p := p) rank b (sProbe (p := p) rank a (e.denote env)) = (repairUse a b e).denote env := by
  cases a with
  | atom i =>
    cases b with
    | atom j =>
      rw [repairUse]
      exact cancel (Nat.zero_lt_of_lt w.isLt) rank _
    | arrow b₁ b₂ =>
      rw [probeUse_arity_mismatch rank w _ _ ha hb (by simp [domains]), repairUse]
      exact denote_top.symm
  | arrow a₁ a₂ =>
    cases b with
    | atom j =>
      rw [probeUse_arity_mismatch rank w _ _ ha hb (by simp [domains]), repairUse]
      exact denote_top.symm
    | arrow b₁ b₂ =>
      apply ext
      intro x
      rw [repairUse_apply_arrow]
      let r := retract (p := p) rank
      let s := sectionMap (p := p) rank
      change app (app (action (.arrow b₁ b₂) r s).1
        (app (action (.arrow a₁ a₂) r s).2 (e.denote env))) x = _
      rw [action_retract_apply, action_section_apply]
      let env' : Fin (n + 1) → Behavior := Fin.cases x env
      have hx := repairUse_eq_probe rank w b₁ a₁
        (by simp only [typeSize] at hb; omega) (by simp only [typeSize] at ha; omega) (.var 0) env'
      have hy := repairUse_eq_probe rank w a₂ b₂
        (by simp only [typeSize] at ha; omega) (by simp only [typeSize] at hb; omega)
        (.app (e.rename Fin.succ) (repairUse b₁ a₁ (.var 0))) env'
      change rProbe rank b₂ (sProbe rank a₂
        (app (e.denote env) (rProbe rank a₁ (sProbe rank b₁ x)))) = _
      change rProbe rank a₁ (sProbe rank b₁ x) = _ at hx
      rw [hx]
      change rProbe rank b₂ (sProbe rank a₂
        (app ((e.rename Fin.succ).denote env') ((repairUse b₁ a₁ (.var 0)).denote env'))) = _ at hy
      rw [LambdaKappa.denote_rename] at hy
      exact hy
termination_by typeSize a + typeSize b
decreasing_by all_goals simp_all only [typeSize]; omega

end Hstar.Hereditary
