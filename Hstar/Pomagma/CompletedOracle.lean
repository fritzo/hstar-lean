module

public import Hstar.A.CompletedPairs
public import Hstar.Oracle.Subtest
public import Hstar.Pomagma.Completed
import Hstar.Oracle.CompletedLimits

/-! # Completed semiset oracles QLESS and OLESS

`qless` decides pure H* order directly on semiset codes:
`app (app qless (quote a)) (quote b) = verdict (a ≤ b)` for `SKJDefinable a, b`.

`oless` is the stratified recursive comparison oracle on semiset codes:
`app (app oless (quote a)) (quote m) = verdict (a ≤ app m oless)` for `SKJDefinable a, m`.

Both wrap their inputs in `code` (`Semiset.checked`) and their output in `SEMI`
(`rawSemi`), so strictness, `SEMI`-typing, `CODE`-invariance, and pair clashes hold
uniformly over `Completion`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation ClosedLambda
open Completion (embed app)

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

/-! ## Directed-supremum helpers -/

private theorem iSup_prod_eq {ι κ : Type*} (f : ι → κ → Completion) :
    (⨆ i, ⨆ j, f i j) = ⨆ p : ι × κ, f p.1 p.2 :=
  le_antisymm
    (iSup_le fun i => iSup_le fun j => le_iSup (fun p : ι × κ => f p.1 p.2) (i, j))
    (iSup_le fun p => le_iSup_of_le p.1 (le_iSup_of_le p.2 le_rfl))

private theorem directed_app_prod {ι κ : Type*} {F : ι → Behavior} {X : κ → Behavior}
    (hF : Directed (· ≤ ·) F) (hX : Directed (· ≤ ·) X) :
    Directed (· ≤ ·) (fun p : ι × κ => Behavior.app (F p.1) (X p.2)) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩
  obtain ⟨i, hi1, hi2⟩ := hF i1 i2
  obtain ⟨j, hj1, hj2⟩ := hX j1 j2
  exact ⟨⟨i, j⟩, Behavior.app_mono hi1 hj1, Behavior.app_mono hi2 hj2⟩

private theorem app_iSup_embed_prod {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    (F : ι → Behavior) (X : κ → Behavior)
    (hF : Directed (· ≤ ·) F) (hX : Directed (· ≤ ·) X) :
    app (⨆ i, embed (F i)) (⨆ j, embed (X j)) =
      ⨆ p : ι × κ, embed (Behavior.app (F p.1) (X p.2)) :=
  (Completion.app_iSup_embed F X hF hX).trans (iSup_prod_eq _)

private theorem app_embed_iSup {κ : Type*} [Nonempty κ] (f : Behavior) (X : κ → Behavior)
    (hX : Directed (· ≤ ·) X) :
    app (embed f) (⨆ j, embed (X j)) = ⨆ j, embed (Behavior.app f (X j)) := by
  have hconst : Directed (· ≤ ·) (fun _ : Unit => f) := fun _ _ => ⟨(), le_rfl, le_rfl⟩
  have h := Completion.app_iSup_embed (fun _ : Unit => f) X hconst hX
  simpa only [iSup_const] using h

private theorem app_sem_eq (t : OTerm) (x : Completion) :
    app (Semiset.sem t) x =
      ⨆ p : QLess.Sub QLess.qlessTable × Completion.Below x,
        embed (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable p.1) t) p.2.val) := by
  conv_lhs => rw [← Completion.iSup_embed_below x]
  exact app_iSup_embed_prod _ _ (OTerm.directed_interp (QLess.directed_approx _) t)
    (Completion.below_directed x)

/-! ## Shared semiset oracle wrapper -/

/-- Wrap a binary free-code operation for semisets: apply `CODE` to both inputs,
consume one tree from each, and cast the result to `SEMI`. -/
def wrapBody : Behavior :=
  lam4 (cst Behavior.rawSemi ⋆ (cst binaryBody ⋆ v3 ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0)))

theorem wrapBody_apply (op chk x y : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Behavior.app wrapBody op) chk) x) y =
      Behavior.app Behavior.rawSemi
        (Behavior.app (Behavior.app (Behavior.app binaryBody op) (Behavior.app chk x))
          (Behavior.app chk y)) := by
  unfold wrapBody
  beta

def wrapOracle (op : OTerm) : OTerm := .app (.app (.const wrapBody) op) Semiset.checked

theorem code_idem (x : Completion) : app code (app code x) = app code x := by
  have hd := QLess.directed_approx QLess.qlessTable
  have hidem (F : QLess.Sub QLess.qlessTable) (b : Behavior) :
      Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked)
        (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) b) =
        Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) b := by
    rw [Semiset.checked, OTerm.closureTerm, OTerm.interp, OTerm.interp]
    exact (TypeConstruction.isClosure_closure _).idempotent b
  apply le_antisymm _ (le_code _)
  rw [code, app_sem_eq Semiset.checked x]
  have hdir := directed_app_prod (OTerm.directed_interp hd Semiset.checked) (Completion.below_directed x)
  change app (⨆ F, embed (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked)) _ ≤ _
  rw [Completion.app_iSup_embed _ _ (OTerm.directed_interp hd Semiset.checked) hdir]
  refine iSup_le fun F1 => iSup_le fun ⟨F2, y⟩ => ?_
  obtain ⟨F, hF1, hF2⟩ := hd F1 F2
  have hle : Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F1) Semiset.checked)
      (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F2) Semiset.checked) y.val) ≤
      Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) y.val := by
    calc _ ≤ Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked)
          (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) y.val) :=
          Behavior.app_mono (OTerm.interp_mono hF1 _) (Behavior.app_mono (OTerm.interp_mono hF2 _) le_rfl)
      _ = _ := hidem F y.val
  exact ((Completion.embed_le_iff _ _).mpr hle).trans
    (le_iSup (fun p : QLess.Sub QLess.qlessTable × Completion.Below x =>
      embed (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable p.1) Semiset.checked) p.2.val)) (F, y))

theorem wrapOracle_apply (op : OTerm) (x y : Completion) :
    app (app (Semiset.sem (wrapOracle op)) x) y =
      app (embed Behavior.rawSemi) (app (app (binary op) (app code x)) (app code y)) := by
  have hd := QLess.directed_approx QLess.qlessTable
  have hw (F : QLess.Sub QLess.qlessTable) (a b : Behavior) :
      Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (wrapOracle op)) a) b =
        Behavior.app Behavior.rawSemi
          (Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op))
            (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) a))
            (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) Semiset.checked) b)) := by
    simp only [wrapOracle, OTerm.interp, wrapBody_apply]
  have hdir1 := directed_app_prod (OTerm.directed_interp hd (wrapOracle op)) (Completion.below_directed x)
  have hlhs : app (app (Semiset.sem (wrapOracle op)) x) y =
      ⨆ p : QLess.Sub QLess.qlessTable × Completion.Below x, ⨆ b : Completion.Below y,
        embed (Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable p.1) (wrapOracle op)) p.2.val) b.val) := by
    rw [app_sem_eq (wrapOracle op) x]
    conv_lhs => rw [← Completion.iSup_embed_below y]
    exact Completion.app_iSup_embed _ _ hdir1 (Completion.below_directed y)
  rw [hlhs]
  apply le_antisymm
  · refine iSup_le fun ⟨F, a⟩ => iSup_le fun b => ?_
    rw [hw]
    refine Completion.embed_app_le le_rfl ?_
    exact Completion.embed_app_le
      (Completion.embed_app_le (OTerm.embed_le_osem _ _ F)
        (Completion.embed_app_le (OTerm.embed_le_osem _ Semiset.checked F) a.property))
      (Completion.embed_app_le (OTerm.embed_le_osem _ Semiset.checked F) b.property)
  · have hd_cx := directed_app_prod (OTerm.directed_interp hd Semiset.checked) (Completion.below_directed x)
    have hd_cy := directed_app_prod (OTerm.directed_interp hd Semiset.checked) (Completion.below_directed y)
    have hd_b1 := directed_app_prod (OTerm.directed_interp hd (.app (.const binaryBody) op)) hd_cx
    have hd_b2 := directed_app_prod hd_b1 hd_cy
    rw [code, app_sem_eq Semiset.checked x, app_sem_eq Semiset.checked y, binary]
    change app (embed Behavior.rawSemi)
      (app (app (⨆ F, embed (OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op))) _) _) ≤ _
    rw [app_iSup_embed_prod _ _ (OTerm.directed_interp hd (.app (.const binaryBody) op)) hd_cx,
      app_iSup_embed_prod _ _ hd_b1 hd_cy,
      app_embed_iSup Behavior.rawSemi _ hd_b2]
    refine iSup_le fun ⟨⟨F1, F2, a⟩, ⟨F3, b⟩⟩ => ?_
    obtain ⟨F12, h1, h2⟩ := hd F1 F2
    obtain ⟨F, h12, h3⟩ := hd F12 F3
    have hle : Behavior.app Behavior.rawSemi
        (Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F1) (.app (.const binaryBody) op))
          (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F2) Semiset.checked) a.val))
          (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F3) Semiset.checked) b.val)) ≤
        Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (wrapOracle op)) a.val) b.val := by
      rw [hw]
      exact Behavior.app_mono le_rfl (Behavior.app_mono
        (Behavior.app_mono (OTerm.interp_mono (h1.trans h12) _)
          (Behavior.app_mono (OTerm.interp_mono (h2.trans h12) _) le_rfl))
        (Behavior.app_mono (OTerm.interp_mono h3 _) le_rfl))
    exact ((Completion.embed_le_iff _ _).mpr hle).trans
      (le_iSup_of_le (F, a) (le_iSup_of_le b le_rfl))

theorem wrapOracle_semi (op : OTerm) (x y : Completion) :
    app (embed Behavior.rawSemi) (app (app (Semiset.sem (wrapOracle op)) x) y) =
      app (app (Semiset.sem (wrapOracle op)) x) y := by
  rw [wrapOracle_apply]
  set z := app (app (binary op) (app code x)) (app code y)
  have hd := Completion.below_directed z
  have h1 : app (embed Behavior.rawSemi) z = ⨆ b : Completion.Below z, embed (Behavior.app Behavior.rawSemi b.val) := by
    conv_lhs => rw [← Completion.iSup_embed_below z]
    exact app_embed_iSup Behavior.rawSemi _ hd
  rw [h1]
  have hdir : Directed (· ≤ ·) (fun b : Completion.Below z => Behavior.app Behavior.rawSemi b.val) :=
    Directed.mono_comp (· ≤ ·) (fun _ _ h => Behavior.app_mono le_rfl h) hd
  rw [app_embed_iSup Behavior.rawSemi _ hdir]
  exact iSup_congr fun b => congrArg embed ((TestingLogic.rawSemi_fixed_iff _).mpr (TestingLogic.isSemi_rawSemi b.val))

theorem wrapOracle_code (op : OTerm) (x y : Completion) :
    app (app (Semiset.sem (wrapOracle op)) (app code x)) (app code y) =
      app (app (Semiset.sem (wrapOracle op)) x) y := by
  rw [wrapOracle_apply, wrapOracle_apply, code_idem, code_idem]

private theorem embed_bot_app (y : Completion) : app BOT y = BOT := by
  apply le_antisymm _ (Completion.embed_bot_le _)
  conv_lhs => rw [← Completion.iSup_embed_below y]
  rw [app_embed_iSup _ _ (Completion.below_directed y)]
  exact iSup_le fun z => by rw [Behavior.bot_apply]

private theorem embed_top_app (y : Completion) : app TOP y = TOP := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun _ => (Completion.embed_le_iff _ _).mpr le_top
  · exact (by rw [Behavior.top_apply] : (Top.top : Behavior) ≤ Behavior.app Top.top ⊥) |>
      fun h => ((Completion.embed_le_iff _ _).mpr h).trans
        (Completion.embed_app_le le_rfl (Completion.embed_bot_le _))

private theorem binaryBody_apply (f x y : Behavior) :
    Behavior.app (Behavior.app (Behavior.app binaryBody f) x) y =
      Behavior.app x (Behavior.app (Behavior.app (Algebra.denote .b) y) f) := by
  unfold binaryBody
  beta

theorem wrapOracle_bot_left (op : OTerm) :
    app (Semiset.sem (wrapOracle op)) BOT = BOT := by
  apply Completion.ext_app
  intro y
  rw [wrapOracle_apply, code_bot]
  have h0 : app (app (binary op) BOT) (app code y) = BOT := by
    rw [binary]
    have hconst : Directed (· ≤ ·) (fun _ : Unit => (Bot.bot : Behavior)) := fun _ _ => ⟨(), le_rfl, le_rfl⟩
    have hb : app (Semiset.sem (.app (.const binaryBody) op)) BOT =
        ⨆ F : QLess.Sub QLess.qlessTable,
          embed (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op)) ⊥) := by
      have := Completion.app_iSup_embed
        (fun F : QLess.Sub QLess.qlessTable => OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op))
        (fun _ : Unit => (Bot.bot : Behavior))
        (OTerm.directed_interp (QLess.directed_approx QLess.qlessTable) (.app (.const binaryBody) op)) hconst
      simp only [iSup_const] at this
      exact this
    have hbb (F : QLess.Sub QLess.qlessTable) (z : Behavior) :
        Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op)) ⊥) z = ⊥ := by
      simp only [OTerm.interp, binaryBody_apply, Behavior.bot_apply]
    rw [hb]
    have hdir : Directed (· ≤ ·) (fun F : QLess.Sub QLess.qlessTable =>
        Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F) (.app (.const binaryBody) op)) ⊥) :=
      Directed.mono_comp (· ≤ ·) (fun _ _ h => Behavior.app_mono h le_rfl)
        (OTerm.directed_interp (QLess.directed_approx _) _)
    conv_lhs => rw [← Completion.iSup_embed_below (app code y)]
    rw [Completion.app_iSup_embed _ _ hdir (Completion.below_directed _)]
    apply le_antisymm _ (Completion.embed_bot_le _)
    exact iSup_le fun F => iSup_le fun z => by rw [hbb F z.val]
  rw [h0, Completion.app_embed, QLess.rawSemi_bot, embed_bot_app]

theorem wrapOracle_top_left (op : OTerm) :
    app (Semiset.sem (wrapOracle op)) TOP = TOP := by
  apply Completion.ext_app
  intro y
  rw [wrapOracle_apply, code_top]
  have h0 : app (app (binary op) TOP) (app code y) = TOP := by
    apply le_antisymm
    · exact iSup_le fun _ => iSup_le fun _ => (Completion.embed_le_iff _ _).mpr le_top
    · let F0 : QLess.Sub QLess.qlessTable := ⟨∅, by simp⟩
      have ht : Behavior.app (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F0) (.app (.const binaryBody) op)) Top.top) ⊥ = Top.top := by
        simp only [OTerm.interp, binaryBody_apply, Behavior.top_apply]
      have h1 : embed (Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F0) (.app (.const binaryBody) op)) Top.top) ≤
          app (binary op) TOP :=
        Completion.embed_app_le (OTerm.embed_le_osem _ (.app (.const binaryBody) op) F0) le_rfl
      have h2 := Completion.embed_app_le h1 (Completion.embed_bot_le (app code y))
      rwa [ht] at h2
  rw [h0, Completion.app_embed, QLess.rawSemi_top, embed_top_app]

theorem wrapOracle_quote_bot (op : OTerm) {a : Completion} (ha : SKJDefinable a) :
    app (app (Semiset.sem (wrapOracle op)) (quote a)) BOT = BOT := by
  obtain ⟨b, rfl⟩ := ha
  rw [wrapOracle_apply, code_quote (skjDefinable_embed b), code_bot, quote_embed]
  have hseed : Semiset.sem (Semiset.seed (ClosedLambda.termOf b)) = Semiset.name b := by
    rw [Semiset.seed_spec, ClosedLambda.denote_termOf]
  have hb : app (app (binary op) (Semiset.name b)) BOT = BOT := by
    rw [← hseed, ← show Semiset.sem (.const (Bot.bot : Behavior)) = BOT from OTerm.osem_const _,
      binary_apply]
    have h0 : Semiset.sem (Semiset.binary op (Semiset.seed (ClosedLambda.termOf b)) (.const ⊥)) =
        ⨆ t ∈ {t | Algebra.denote t = b}, Semiset.sem (.app (OTerm.compTerm (.const ⊥) op) (.const (PlotkinFlat.quote t))) :=
      Semiset.consume_term hseed _
    rw [h0, show Semiset.sem (.const (Bot.bot : Behavior)) = BOT from OTerm.osem_const _]
    apply le_antisymm _ (Completion.embed_bot_le _)
    refine iSup_le fun t => iSup_le fun _ => iSup_le fun F => (Completion.embed_le_iff _ _).mpr ?_
    simp only [OTerm.compTerm, OTerm.interp]
    exact (Algebra.b_apply (D := Behavior) _ _ _).trans_le (Behavior.bot_apply _).le
  rw [hb, Completion.app_embed, QLess.rawSemi_bot]

theorem wrapOracle_quote_top (op : OTerm) {a : Completion} (ha : SKJDefinable a) :
    app (app (Semiset.sem (wrapOracle op)) (quote a)) TOP = TOP := by
  obtain ⟨b, rfl⟩ := ha
  rw [wrapOracle_apply, code_quote (skjDefinable_embed b), code_top, quote_embed]
  have hseed : Semiset.sem (Semiset.seed (ClosedLambda.termOf b)) = Semiset.name b := by
    rw [Semiset.seed_spec, ClosedLambda.denote_termOf]
  have ht : app (app (binary op) (Semiset.name b)) TOP = TOP := by
    rw [← hseed, ← show Semiset.sem (.const (Top.top : Behavior)) = TOP from OTerm.osem_const _,
      binary_apply]
    have h0 : Semiset.sem (Semiset.binary op (Semiset.seed (ClosedLambda.termOf b)) (.const Top.top)) =
        ⨆ t ∈ {t | Algebra.denote t = b}, Semiset.sem (.app (OTerm.compTerm (.const Top.top) op) (.const (PlotkinFlat.quote t))) :=
      Semiset.consume_term hseed _
    rw [h0, show Semiset.sem (.const (Top.top : Behavior)) = TOP from OTerm.osem_const _]
    apply le_antisymm
    · exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => (Completion.embed_le_iff _ _).mpr le_top
    · refine le_iSup_of_le (ClosedLambda.termOf b) (le_iSup_of_le (ClosedLambda.denote_termOf b) ?_)
      let F0 : QLess.Sub QLess.qlessTable := ⟨∅, by simp⟩
      have he : OTerm.interp (QLess.approx QLess.qlessTable F0)
          (.app (OTerm.compTerm (.const Top.top) op) (.const (PlotkinFlat.quote (ClosedLambda.termOf b)))) = Top.top := by
        simp only [OTerm.compTerm, OTerm.interp]
        exact (Algebra.b_apply (D := Behavior) _ _ _).trans (Behavior.top_apply _)
      have hle := OTerm.embed_le_osem (QLess.approx QLess.qlessTable)
        (.app (OTerm.compTerm (.const Top.top) op) (.const (PlotkinFlat.quote (ClosedLambda.termOf b)))) F0
      rwa [he] at hle
  rw [ht, Completion.app_embed, QLess.rawSemi_top]

theorem wrapOracle_pair_left (op : OTerm) {a b : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (h : ¬ a ≤ b) :
    app (Semiset.sem (wrapOracle op)) (quote a ⊔ quote b) = TOP := by
  apply Completion.ext_app
  intro y
  rw [← wrapOracle_code, code_sup_quote ha hb h, wrapOracle_top_left, embed_top_app, embed_top_app]

/-! ## Flat pure-order oracle QLESS -/

def qlessRowBody : Behavior :=
  lam3 (v2 ⋆ v1 ⋆ (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote .k) ⋆ v0))

def qlessRow : OTerm := .app (.const qlessRowBody) .oracle

def qlessTerm : OTerm := wrapOracle qlessRow

def qless : Completion := Semiset.sem qlessTerm

theorem closed_qless : Closed qless := ⟨qlessTerm, rfl⟩

theorem qless_semi (x y : Completion) :
    app (embed Behavior.rawSemi) (app (app qless x) y) = app (app qless x) y :=
  wrapOracle_semi qlessRow x y

theorem qless_code (x y : Completion) :
    app (app qless (app code x)) (app code y) = app (app qless x) y :=
  wrapOracle_code qlessRow x y

theorem qless_bot_left : app qless BOT = BOT := wrapOracle_bot_left qlessRow

theorem qless_top_left : app qless TOP = TOP := wrapOracle_top_left qlessRow

theorem qless_quote_bot {a : Completion} (ha : SKJDefinable a) :
    app (app qless (quote a)) BOT = BOT :=
  wrapOracle_quote_bot qlessRow ha

theorem qless_quote_top {a : Completion} (ha : SKJDefinable a) :
    app (app qless (quote a)) TOP = TOP :=
  wrapOracle_quote_top qlessRow ha

theorem qless_pair_left {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b)
    (h : ¬ a ≤ b) : app qless (quote a ⊔ quote b) = TOP :=
  wrapOracle_pair_left qlessRow ha hb h

private theorem rawSemi_verdict (P : Prop) :
    app (embed Behavior.rawSemi) (QLess.verdict P) = QLess.verdict P := by
  classical
  unfold QLess.verdict
  rw [Completion.app_embed]
  split_ifs
  · exact congrArg embed QLess.rawSemi_idB
  · exact congrArg embed QLess.rawSemi_bot

theorem qless_quote_embed (a b : Behavior) :
    app (app qless (quote (embed a))) (quote (embed b)) = QLess.verdict (a ≤ b) := by
  rw [qless, qlessTerm, wrapOracle_apply, code_quote (skjDefinable_embed a),
    code_quote (skjDefinable_embed b), quote_embed, quote_embed]
  have hseed (x : Behavior) : Semiset.sem (Semiset.seed (ClosedLambda.termOf x)) = Semiset.name x := by
    rw [Semiset.seed_spec, ClosedLambda.denote_termOf]
  rw [← hseed a, ← hseed b, binary_apply]
  have hbin : Semiset.sem (Semiset.binary qlessRow (Semiset.seed (ClosedLambda.termOf a))
      (Semiset.seed (ClosedLambda.termOf b))) = QLess.verdict (a ≤ b) := by
    refine Semiset.binary_spec (hseed a) (hseed b) fun t u ht hu => ?_
    have he : Semiset.sem (.app (.app qlessRow (.const (PlotkinFlat.quote t))) (.const (PlotkinFlat.quote u))) =
        QLess.QLESS (PlotkinFlat.quote t) (PlotkinFlat.quote (.app .k u)) := by
      apply OTerm.osem_eq_of_forall_interp
      intro o
      simp only [qlessRow, qlessRowBody, QLess.ask, OTerm.interp]
      have hbeta : Behavior.app (Behavior.app (Behavior.app (lam3 (v2 ⋆ v1 ⋆ (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote .k) ⋆ v0))) o)
          (PlotkinFlat.quote t)) (PlotkinFlat.quote u) =
          Behavior.app (Behavior.app o (PlotkinFlat.quote t))
            (Behavior.app (Behavior.app Quoting.QAPP (PlotkinFlat.quote .k)) (PlotkinFlat.quote u)) := by
        beta
      rw [hbeta, Quoting.QAPP_quote]
    rw [he, QLess.QLESS_const, ht, hu]
  rw [hbin, rawSemi_verdict]

theorem qless_pass {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b) (h : a ≤ b) :
    app (app qless (quote a)) (quote b) = I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [qless_quote_embed, QLess.verdict, ite_eq_left ((Completion.embed_le_iff x y).mp h)]

theorem qless_fail {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b) (h : ¬ a ≤ b) :
    app (app qless (quote a)) (quote b) = BOT := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [qless_quote_embed, QLess.verdict, ite_eq_right (fun hxy => h ((Completion.embed_le_iff x y).mpr hxy))]

theorem qless_le_id {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b) :
    app (app qless (quote a)) (quote b) ≤ I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [qless_quote_embed]
  exact QLess.verdict_le_embed_idB _

theorem qless_skjDefinable {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b) :
    SKJDefinable (app (app qless (quote a)) (quote b)) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [qless_quote_embed]
  exact ⟨_, rfl⟩

theorem qless_refl {a : Completion} (ha : SKJDefinable a) :
    app (app qless (quote a)) (quote a) = I :=
  qless_pass ha ha le_rfl

theorem qless_bot_left_quote {b : Completion} (hb : SKJDefinable b) :
    app (app qless (quote BOT)) (quote b) = I :=
  qless_pass (skjDefinable_embed _) hb (Completion.embed_bot_le _)

theorem qless_top_right_quote {a : Completion} (ha : SKJDefinable a) :
    app (app qless (quote a)) (quote TOP) = I := by
  obtain ⟨x, rfl⟩ := ha
  exact qless_pass (skjDefinable_embed x) (skjDefinable_embed Top.top)
    ((Completion.embed_le_iff _ _).mpr le_top)

/-! ## Recursive stratified oracle OLESS -/

/-- Adapt a free-code oracle `o` and a self-code `q` so right programs `m`
receive `toSem o` instead of `o`. -/
def adaptOpBody : Behavior :=
  lam4 (v2 ⋆ v1 ⋆ (cst Quoting.QAPP ⋆ (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote .b) ⋆ v0) ⋆ v3))

theorem adaptOpBody_apply (q o qa qm : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Behavior.app adaptOpBody q) o) qa) qm =
      Behavior.app (Behavior.app o qa)
        (Behavior.app (Behavior.app Quoting.QAPP
          (Behavior.app (Behavior.app Quoting.QAPP (PlotkinFlat.quote .b)) qm)) q) := by
  unfold adaptOpBody
  beta

def olessFixBody : Behavior :=
  lam2 (cst wrapBody ⋆ (cst adaptOpBody ⋆ v1 ⋆ v0) ⋆ (cst (Algebra.denote Semiset.checked.abs) ⋆ v0))

def olessTermCode : Term := Quoting.fixTerm olessFixBody

def toSem : Behavior := Algebra.denote olessTermCode

def olessRow : OTerm := .app (.app (.const adaptOpBody) (.const (PlotkinFlat.quote olessTermCode))) .oracle

def olessTerm : OTerm := wrapOracle olessRow

def oless : Completion := Semiset.sem olessTerm

theorem closed_oless : Closed oless := ⟨olessTerm, rfl⟩

theorem oless_eq_toSem : oless = Semiset.sem (.app (.const toSem) .oracle) := by
  apply OTerm.osem_eq_of_forall_interp
  intro o
  simp only [olessTerm, wrapOracle, olessRow, OTerm.interp]
  have hfix : toSem = Behavior.app olessFixBody (PlotkinFlat.quote olessTermCode) :=
    Quoting.denote_fixTerm olessFixBody
  rw [hfix]
  have hbeta : Behavior.app (Behavior.app olessFixBody (PlotkinFlat.quote olessTermCode)) o =
      Behavior.app (Behavior.app wrapBody
        (Behavior.app (Behavior.app adaptOpBody (PlotkinFlat.quote olessTermCode)) o))
        (Behavior.app (Algebra.denote Semiset.checked.abs) o) := by
    unfold olessFixBody
    beta
  rw [hbeta, QLess.denote_abs_apply]

theorem oless_semi (x y : Completion) :
    app (embed Behavior.rawSemi) (app (app oless x) y) = app (app oless x) y :=
  wrapOracle_semi olessRow x y

theorem oless_code (x y : Completion) :
    app (app oless (app code x)) (app code y) = app (app oless x) y :=
  wrapOracle_code olessRow x y

theorem oless_bot_left : app oless BOT = BOT := wrapOracle_bot_left olessRow

theorem oless_top_left : app oless TOP = TOP := wrapOracle_top_left olessRow

theorem oless_quote_bot {a : Completion} (ha : SKJDefinable a) :
    app (app oless (quote a)) BOT = BOT :=
  wrapOracle_quote_bot olessRow ha

theorem oless_quote_top {a : Completion} (ha : SKJDefinable a) :
    app (app oless (quote a)) TOP = TOP :=
  wrapOracle_quote_top olessRow ha

theorem oless_pair_left {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b)
    (h : ¬ a ≤ b) : app oless (quote a ⊔ quote b) = TOP :=
  wrapOracle_pair_left olessRow ha hb h

theorem oless_quote_embed (a m : Behavior) :
    app (app oless (quote (embed a))) (quote (embed m)) =
      QLess.verdict (embed a ≤ app (embed m) oless) := by
  have hseed (x : Behavior) : Semiset.sem (Semiset.seed (ClosedLambda.termOf x)) = Semiset.name x := by
    rw [Semiset.seed_spec, ClosedLambda.denote_termOf]
  have hbin : Semiset.sem (Semiset.binary olessRow (Semiset.seed (ClosedLambda.termOf a))
      (Semiset.seed (ClosedLambda.termOf m))) =
      QLess.verdict (embed a ≤ app (embed m) oless) := by
    refine Semiset.binary_spec (hseed a) (hseed m) fun t u ht hu => ?_
    have he : Semiset.sem (.app (.app olessRow (.const (PlotkinFlat.quote t))) (.const (PlotkinFlat.quote u))) =
        QLess.QLESS (PlotkinFlat.quote t) (PlotkinFlat.quote (.app (.app .b u) olessTermCode)) := by
      apply OTerm.osem_eq_of_forall_interp
      intro o
      simp only [olessRow, QLess.ask, OTerm.interp, adaptOpBody_apply, Quoting.QAPP_quote]
    have hprog : QLess.sem QLess.qlessTable (.app (.app .b u) olessTermCode) =
        app (embed m) oless := by
      rw [oless_eq_toSem, ← show Semiset.sem (.const m) = embed m from OTerm.osem_const m,
        ← Semiset.sem_app]
      apply OTerm.osem_eq_of_forall_interp
      intro o
      simp only [OTerm.interp]
      change Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote u)) toSem) o =
        Behavior.app m (Behavior.app toSem o)
      rw [hu]
      exact Algebra.b_apply (D := Behavior) _ _ _
    rw [he, QLess.QLESS_eq, ht, hprog]
  calc app (app oless (quote (embed a))) (quote (embed m))
      = app (embed Behavior.rawSemi)
          (app (app (binary olessRow) (app code (quote (embed a)))) (app code (quote (embed m)))) :=
        wrapOracle_apply olessRow _ _
    _ = app (embed Behavior.rawSemi)
          (Semiset.sem (Semiset.binary olessRow (Semiset.seed (ClosedLambda.termOf a))
            (Semiset.seed (ClosedLambda.termOf m)))) := by
        rw [code_quote (skjDefinable_embed a), code_quote (skjDefinable_embed m),
          quote_embed, quote_embed, ← hseed a, ← hseed m, binary_apply]
    _ = QLess.verdict (embed a ≤ app (embed m) oless) := by
        rw [hbin, rawSemi_verdict]

theorem oless_pass {a m : Completion} (ha : SKJDefinable a) (hm : SKJDefinable m)
    (h : a ≤ app m oless) : app (app oless (quote a)) (quote m) = I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hm
  rw [oless_quote_embed, QLess.verdict, ite_eq_left h]

theorem oless_fail {a m : Completion} (ha : SKJDefinable a) (hm : SKJDefinable m)
    (h : ¬ a ≤ app m oless) : app (app oless (quote a)) (quote m) = BOT := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hm
  rw [oless_quote_embed, QLess.verdict, ite_eq_right h]

theorem oless_le_id {a m : Completion} (ha : SKJDefinable a) (hm : SKJDefinable m) :
    app (app oless (quote a)) (quote m) ≤ I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hm
  rw [oless_quote_embed]
  exact QLess.verdict_le_embed_idB _

theorem oless_skjDefinable {a m : Completion} (ha : SKJDefinable a) (hm : SKJDefinable m) :
    SKJDefinable (app (app oless (quote a)) (quote m)) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hm
  rw [oless_quote_embed]
  exact ⟨_, rfl⟩

theorem oless_bot_left_quote {m : Completion} (hm : SKJDefinable m) :
    app (app oless (quote BOT)) (quote m) = I :=
  oless_pass (skjDefinable_embed _) hm (Completion.embed_bot_le _)

theorem qless_eq_oless_k {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b) :
    app (app qless (quote a)) (quote b) =
      app (app oless (quote a)) (quote (app (embed (Algebra.denote .k)) b)) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [Completion.app_embed, qless_quote_embed, oless_quote_embed]
  have hk : app (embed (Behavior.app (Algebra.denote .k) y)) oless = embed y := by
    apply le_antisymm
    · refine iSup_le fun f => iSup_le fun z => (Completion.embed_le_iff _ _).mpr ?_
      have hf := (Completion.embed_le_iff _ _).mp f.property
      exact (Behavior.app_mono hf le_rfl).trans (by rw [Behavior.k_apply])
    · exact (by rw [Behavior.k_apply] : y ≤ Behavior.app (Behavior.app (Algebra.denote .k) y) ⊥) |>
        fun h => ((Completion.embed_le_iff _ _).mpr h).trans
          (Completion.embed_app_le le_rfl (Completion.embed_bot_le _))
  rw [hk, Completion.embed_le_iff]

/-! ## Non-SKJ-definability via diagonalization -/

private theorem code_singleton (t : Term) :
    app code (embed (Behavior.box (PlotkinFlat.quote t))) = Semiset.name (Algebra.denote t) := by
  have ht : Semiset.sem (.const (Behavior.box (PlotkinFlat.quote t))) = Semiset.pack {t} :=
    (OTerm.osem_const _).trans (Semiset.pack_singleton t).symm
  have hm : ¬ Semiset.mixed {t} := by
    rintro ⟨u, hu, v, hv, hne⟩
    rw [Set.mem_singleton_iff] at hu hv
    exact hne (by rw [hu, hv])
  rw [code, ← show Semiset.sem (.const (Behavior.box (PlotkinFlat.quote t))) = _ from OTerm.osem_const _,
    ← Semiset.sem_app, Semiset.checked_nonempty ht (Set.mem_singleton t) hm]

private theorem wrapOracle_singleton (op : OTerm) (t u : Term) :
    app (app (Semiset.sem (wrapOracle op)) (embed (Behavior.box (PlotkinFlat.quote t))))
      (embed (Behavior.box (PlotkinFlat.quote u))) =
      app (app (Semiset.sem (wrapOracle op)) (quote (embed (Algebra.denote t))))
        (quote (embed (Algebra.denote u))) := by
  rw [wrapOracle_apply, wrapOracle_apply, code_singleton, code_singleton,
    code_quote (skjDefinable_embed _), code_quote (skjDefinable_embed _),
    quote_embed, quote_embed]

private theorem not_skjDefinable_wrapOracle {op : OTerm} {u : Term}
    (h : ∀ x : Behavior, app (app (Semiset.sem (wrapOracle op)) (quote (embed x)))
      (quote (embed (Algebra.denote u))) = QLess.verdict (x ≤ ⊥)) :
    ¬ SKJDefinable (Semiset.sem (wrapOracle op)) := by
  rintro ⟨b, hb⟩
  let qu : Behavior := Behavior.box (PlotkinFlat.quote u)
  let g : Behavior := lam1 (cst b ⋆ (cst (Algebra.denote .box) ⋆ v0) ⋆ cst qu)
  let d : Term := Quoting.fixTerm g
  have hd : Algebra.denote d = Behavior.app (Behavior.app b (Behavior.box (PlotkinFlat.quote d))) qu := by
    have h1 := Quoting.denote_fixTerm g
    have h2 (x : Behavior) : Behavior.app g x = Behavior.app (Behavior.app b (Behavior.box x)) qu := by
      unfold g
      beta
    exact h1.trans (h2 _)
  have heq : embed (Algebra.denote d) = QLess.verdict ((Algebra.denote d : Behavior) ≤ ⊥) := by
    calc embed (Algebra.denote d)
        = embed (Behavior.app (Behavior.app b (Behavior.box (PlotkinFlat.quote d))) qu) :=
          congrArg embed hd
      _ = app (app (embed b) (embed (Behavior.box (PlotkinFlat.quote d)))) (embed qu) := by
          rw [Completion.app_embed, Completion.app_embed]
      _ = app (app (Semiset.sem (wrapOracle op)) (quote (embed (Algebra.denote d))))
            (quote (embed (Algebra.denote u))) := by
          rw [hb, wrapOracle_singleton]
      _ = QLess.verdict ((Algebra.denote d : Behavior) ≤ ⊥) := h (Algebra.denote d)
  by_cases hbot : (Algebra.denote d : Behavior) ≤ ⊥
  · rw [QLess.verdict, ite_eq_left hbot] at heq
    have hid : Plotkin.idB = Algebra.denote d := Completion.embedding.injective heq.symm
    exact Plotkin.idB_ne_bot (le_bot_iff.mp (hid ▸ hbot))
  · rw [QLess.verdict, ite_eq_right hbot] at heq
    exact hbot (Completion.embedding.injective heq).le

theorem not_skjDefinable_qless : ¬ SKJDefinable qless :=
  not_skjDefinable_wrapOracle (op := qlessRow) (u := ClosedLambda.termOf (Bot.bot : Behavior)) fun x => by
    rw [ClosedLambda.denote_termOf]
    exact qless_quote_embed x ⊥

theorem not_skjDefinable_oless : ¬ SKJDefinable oless :=
  not_skjDefinable_wrapOracle (op := olessRow)
    (u := ClosedLambda.termOf (Behavior.app (Algebra.denote .k) (Bot.bot : Behavior))) fun x => by
    rw [ClosedLambda.denote_termOf]
    change app (app oless (quote (embed x))) (quote (embed (Behavior.app (Algebra.denote .k) ⊥))) = _
    rw [← Completion.app_embed, ← qless_eq_oless_k (skjDefinable_embed x) (skjDefinable_embed _)]
    exact qless_quote_embed x ⊥

/-! ## Fusion and order-monotonicity laws for QLESS and OLESS -/

private theorem verdict_and (P Q : Prop) :
    QLess.verdict (P ∧ Q) = app (QLess.verdict P) (QLess.verdict Q) := by
  classical
  unfold QLess.verdict
  rw [Completion.app_embed]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, Plotkin.id_app, Behavior.bot_apply]

theorem qless_join_left {a b c : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (hc : SKJDefinable c) :
    app (app qless (quote (a ⊔ b))) (quote c) =
      app (app (app qless (quote a)) (quote c)) (app (app qless (quote b)) (quote c)) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨z, rfl⟩ := hc
  rw [← Completion.embed_sup, qless_quote_embed, qless_quote_embed, qless_quote_embed,
    sup_le_iff, verdict_and]

theorem oless_join_left {a b m : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (hm : SKJDefinable m) :
    app (app oless (quote (a ⊔ b))) (quote m) =
      app (app (app oless (quote a)) (quote m)) (app (app oless (quote b)) (quote m)) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨z, rfl⟩ := hm
  rw [← Completion.embed_sup, oless_quote_embed, oless_quote_embed, oless_quote_embed,
    Completion.embed_sup, sup_le_iff, verdict_and]

theorem qless_recheck {m : Completion} (hm : SKJDefinable m)
    (hs : app (embed Behavior.rawSemi) m = m) (hle : m ≤ I) :
    app (app qless (quote I)) (quote m) = m := by
  obtain ⟨x, rfl⟩ := hm
  rw [Completion.app_embed] at hs
  have hsemi : TestingLogic.IsSemi x :=
    (TestingLogic.rawSemi_fixed_iff x).mp (Completion.embedding.injective hs)
  rw [qless_quote_embed]
  rcases hsemi with rfl | rfl | rfl
  · rw [QLess.verdict, ite_eq_right (fun h => Plotkin.idB_ne_bot (le_bot_iff.mp h))]
  · rw [QLess.verdict, ite_eq_left le_rfl]
  · exact (TestingLogic.Verdict.identity_ne_top (top_le_iff.mp ((Completion.embed_le_iff _ _).mp hle))).elim

theorem qless_anti_left {a b c : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (hc : SKJDefinable c)
    (hab : a ≤ b) (hbc : app (app qless (quote b)) (quote c) = I) :
    app (app qless (quote a)) (quote c) = I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨z, rfl⟩ := hc
  rw [qless_quote_embed] at hbc ⊢
  have hyz : y ≤ z := by
    by_contra hn
    rw [QLess.verdict, ite_eq_right hn] at hbc
    exact Plotkin.idB_ne_bot (Completion.embedding.injective hbc).symm
  rw [QLess.verdict, ite_eq_left (((Completion.embed_le_iff x y).mp hab).trans hyz)]

theorem oless_anti_left {a b m : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (hm : SKJDefinable m)
    (hab : a ≤ b) (hbm : app (app oless (quote b)) (quote m) = I) :
    app (app oless (quote a)) (quote m) = I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨z, rfl⟩ := hm
  rw [oless_quote_embed] at hbm ⊢
  have hym : embed y ≤ app (embed z) oless := by
    by_contra hn
    rw [QLess.verdict, ite_eq_right hn] at hbm
    exact Plotkin.idB_ne_bot (Completion.embedding.injective hbm).symm
  rw [QLess.verdict, ite_eq_left (hab.trans hym)]

theorem qless_mono_right {a b c : Completion}
    (ha : SKJDefinable a) (hb : SKJDefinable b) (hc : SKJDefinable c)
    (hbc : b ≤ c) (hab : app (app qless (quote a)) (quote b) = I) :
    app (app qless (quote a)) (quote c) = I := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨z, rfl⟩ := hc
  rw [qless_quote_embed] at hab ⊢
  have hxy : x ≤ y := by
    by_contra hn
    rw [QLess.verdict, ite_eq_right hn] at hab
    exact Plotkin.idB_ne_bot (Completion.embedding.injective hab).symm
  rw [QLess.verdict, ite_eq_left (hxy.trans ((Completion.embed_le_iff y z).mp hbc))]

/-! ## Guarded equality -/

theorem guarded_eq {t f g x : Completion}
    (heq : app (app (embed (Algebra.denote .s)) t) f = app (app (embed (Algebra.denote .s)) t) g)
    (ht : app t x = I) : app f x = app g x := by
  have hS (u v : Completion) : app (app (app (embed (Algebra.denote .s)) u) v) x =
      app (app u x) (app v x) := by
    have hdu : Directed (· ≤ ·) (fun a : Completion.Below u => Behavior.app (Algebra.denote .s) a.val) :=
      Directed.mono_comp (· ≤ ·) (fun _ _ h => Behavior.app_mono le_rfl h) (Completion.below_directed u)
    have hd1 := directed_app_prod hdu (Completion.below_directed v)
    have hdir_u := directed_app_prod (Completion.below_directed u) (Completion.below_directed x)
    have hdir_v := directed_app_prod (Completion.below_directed v) (Completion.below_directed x)
    have hlhs : app (app (app (embed (Algebra.denote .s)) u) v) x =
        ⨆ p : Completion.Below u × Completion.Below v, ⨆ c : Completion.Below x,
          embed (Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) p.1.val) p.2.val) c.val) := by
      conv_lhs => rw [← Completion.iSup_embed_below u, ← Completion.iSup_embed_below v,
        ← Completion.iSup_embed_below x]
      rw [app_embed_iSup _ _ (Completion.below_directed u),
        app_iSup_embed_prod _ _ hdu (Completion.below_directed v),
        Completion.app_iSup_embed _ _ hd1 (Completion.below_directed x)]
    have hrhs : app (app u x) (app v x) =
        ⨆ p : Completion.Below u × Completion.Below x, ⨆ q : Completion.Below v × Completion.Below x,
          embed (Behavior.app (Behavior.app p.1.val p.2.val) (Behavior.app q.1.val q.2.val)) := by
      conv_lhs => rw [← Completion.iSup_embed_below u, ← Completion.iSup_embed_below v,
        ← Completion.iSup_embed_below x]
      rw [app_iSup_embed_prod _ _ (Completion.below_directed u) (Completion.below_directed x),
        app_iSup_embed_prod _ _ (Completion.below_directed v) (Completion.below_directed x),
        Completion.app_iSup_embed _ _ hdir_u hdir_v]
    rw [hlhs, hrhs]
    apply le_antisymm
    · refine iSup_le fun ⟨a, b⟩ => iSup_le fun c => ?_
      have hs_eq : Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a.val) b.val) c.val =
          Behavior.app (Behavior.app a.val c.val) (Behavior.app b.val c.val) :=
        Algebra.s_apply (D := Behavior) _ _ _
      rw [hs_eq]
      exact le_iSup_of_le (a, c) (le_iSup_of_le (b, c) le_rfl)
    · refine iSup_le fun ⟨a, c1⟩ => iSup_le fun ⟨b, c2⟩ => ?_
      obtain ⟨c, hc1, hc2⟩ := Completion.below_directed x c1 c2
      have hs_eq : Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a.val) b.val) c.val =
          Behavior.app (Behavior.app a.val c.val) (Behavior.app b.val c.val) :=
        Algebra.s_apply (D := Behavior) _ _ _
      have hle : Behavior.app (Behavior.app a.val c1.val) (Behavior.app b.val c2.val) ≤
          Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a.val) b.val) c.val := by
        rw [hs_eq]
        exact Behavior.app_mono (Behavior.app_mono le_rfl hc1) (Behavior.app_mono le_rfl hc2)
      exact ((Completion.embed_le_iff _ _).mpr hle).trans
        (le_iSup_of_le (a, b) (le_iSup_of_le c le_rfl))
  have hI (v : Completion) : app I v = v := by
    conv_lhs => rw [← Completion.iSup_embed_below v]
    rw [app_embed_iSup _ _ (Completion.below_directed v)]
    simpa only [Behavior.identity_apply] using Completion.iSup_embed_below v
  calc app f x = app I (app f x) := (hI _).symm
    _ = app (app t x) (app f x) := by rw [ht]
    _ = app (app (app (embed (Algebra.denote .s)) t) f) x := (hS t f).symm
    _ = app (app (app (embed (Algebra.denote .s)) t) g) x := by rw [heq]
    _ = app (app t x) (app g x) := hS t g
    _ = app I (app g x) := by rw [ht]
    _ = app g x := hI _

/-! ## Subtest oracle SUBTEST -/

def subtestTerm : OTerm := wrapOracle Subtesting.subtestOperator

def subtest : Completion := Semiset.sem subtestTerm

theorem closed_subtest : Closed subtest := ⟨subtestTerm, rfl⟩

theorem subtest_semi (x y : Completion) :
    app (embed Behavior.rawSemi) (app (app subtest x) y) = app (app subtest x) y :=
  wrapOracle_semi Subtesting.subtestOperator x y

theorem subtest_code (x y : Completion) :
    app (app subtest (app code x)) (app code y) = app (app subtest x) y :=
  wrapOracle_code Subtesting.subtestOperator x y

theorem subtest_bot_left : app subtest BOT = BOT := wrapOracle_bot_left Subtesting.subtestOperator

theorem subtest_top_left : app subtest TOP = TOP := wrapOracle_top_left Subtesting.subtestOperator

theorem subtest_quote_bot {a : Completion} (ha : SKJDefinable a) :
    app (app subtest (quote a)) BOT = BOT :=
  wrapOracle_quote_bot Subtesting.subtestOperator ha

theorem subtest_quote_top {a : Completion} (ha : SKJDefinable a) :
    app (app subtest (quote a)) TOP = TOP :=
  wrapOracle_quote_top Subtesting.subtestOperator ha

theorem subtest_pair_left {a b : Completion} (ha : SKJDefinable a) (hb : SKJDefinable b)
    (h : ¬ a ≤ b) : app subtest (quote a ⊔ quote b) = TOP :=
  wrapOracle_pair_left Subtesting.subtestOperator ha hb h

private theorem isTest_of_comp_semi {s : Behavior}
    (h : Completion.comp (embed Behavior.rawSemi) (embed s) = embed s) :
    TestingLogic.IsTest s := by
  rw [TestingLogic.isTest_iff]
  intro x
  have hc : Algebra.comp Behavior.rawSemi s = s := by
    simp only [Completion.comp, Completion.app_embed] at h
    exact Completion.embedding.injective h
  have hx : Behavior.app Behavior.rawSemi (Behavior.app s x) = Behavior.app s x := by
    have := congrArg (fun f => Behavior.app f x) hc
    simpa only [Behavior.comp_apply] using this
  exact (TestingLogic.rawSemi_fixed_iff _).mp hx

open Classical in
theorem subtest_quote_embed {s t : Behavior}
    (hs : TestingLogic.IsTest s) (ht : TestingLogic.IsTest t) :
    app (app subtest (quote (embed s))) (quote (embed t)) =
      embed (if Subtesting.SubtestError s t then Top.top else
        if Subtesting.SubtestFailure s t then ⊥ else Algebra.denote Term.identity) := by
  have hseed (x : Behavior) : Semiset.sem (Semiset.seed (ClosedLambda.termOf x)) = Semiset.name x := by
    rw [Semiset.seed_spec, ClosedLambda.denote_termOf]
  have hbin : Semiset.sem (Semiset.binary Subtesting.subtestOperator
      (Semiset.seed (ClosedLambda.termOf s)) (Semiset.seed (ClosedLambda.termOf t))) =
      embed (if Subtesting.SubtestError s t then Top.top else
        if Subtesting.SubtestFailure s t then ⊥ else Algebra.denote Term.identity) := by
    refine Semiset.binary_spec (hseed s) (hseed t) fun a b ha hb => ?_
    have := Subtesting.subtest_spelling (a := a) (t := b) (ha ▸ hs) (hb ▸ ht)
    rwa [ha, hb] at this
  calc app (app subtest (quote (embed s))) (quote (embed t))
      = app (embed Behavior.rawSemi)
          (app (app (binary Subtesting.subtestOperator) (app code (quote (embed s))))
            (app code (quote (embed t)))) :=
        wrapOracle_apply Subtesting.subtestOperator _ _
    _ = app (embed Behavior.rawSemi)
          (Semiset.sem (Semiset.binary Subtesting.subtestOperator
            (Semiset.seed (ClosedLambda.termOf s)) (Semiset.seed (ClosedLambda.termOf t)))) := by
        rw [code_quote (skjDefinable_embed s), code_quote (skjDefinable_embed t),
          quote_embed, quote_embed, ← hseed s, ← hseed t, binary_apply]
    _ = embed (if Subtesting.SubtestError s t then Top.top else
          if Subtesting.SubtestFailure s t then ⊥ else Algebra.denote Term.identity) := by
        rw [hbin, Completion.app_embed]
        split_ifs
        · exact congrArg embed QLess.rawSemi_top
        · exact congrArg embed QLess.rawSemi_bot
        · exact congrArg embed QLess.rawSemi_idB

theorem subtest_pass {s t : Completion}
    (hs_def : SKJDefinable s) (ht_def : SKJDefinable t)
    (hs : Completion.comp (embed Behavior.rawSemi) s = s)
    (ht : Completion.comp (embed Behavior.rawSemi) t = t)
    (heq : s = app (app (embed (Algebra.denote .s)) s) t) :
    app (app subtest (quote s)) (quote t) = I := by
  obtain ⟨a, rfl⟩ := hs_def
  obtain ⟨b, rfl⟩ := ht_def
  have ha := isTest_of_comp_semi hs
  have hb := isTest_of_comp_semi ht
  have htested : a = TestingLogic.tested a b := by
    rw [Completion.app_embed, Completion.app_embed] at heq
    exact Completion.embedding.injective heq
  have hne : ¬ Subtesting.SubtestError a b :=
    (Subtesting.tested_le_left_iff ha hb).mp htested.ge
  have hnf : ¬ Subtesting.SubtestFailure a b :=
    (Subtesting.left_le_tested_iff ha hb).mp htested.le
  rw [subtest_quote_embed ha hb, ite_eq_right hne, ite_eq_right hnf]

theorem subtest_fail {s t : Completion}
    (hs_def : SKJDefinable s) (ht_def : SKJDefinable t)
    (hs : Completion.comp (embed Behavior.rawSemi) s = s)
    (ht : Completion.comp (embed Behavior.rawSemi) t = t)
    (hnoerr : app (app (embed (Algebra.denote .s)) s) t ≤ s)
    (hfail : ¬ s ≤ app (app (embed (Algebra.denote .s)) s) t) :
    app (app subtest (quote s)) (quote t) = BOT := by
  obtain ⟨a, rfl⟩ := hs_def
  obtain ⟨b, rfl⟩ := ht_def
  have ha := isTest_of_comp_semi hs
  have hb := isTest_of_comp_semi ht
  rw [Completion.app_embed, Completion.app_embed, Completion.embed_le_iff] at hnoerr hfail
  have hne : ¬ Subtesting.SubtestError a b := (Subtesting.tested_le_left_iff ha hb).mp hnoerr
  have hf : Subtesting.SubtestFailure a b := by
    by_contra hnf
    exact hfail ((Subtesting.left_le_tested_iff ha hb).mpr hnf)
  rw [subtest_quote_embed ha hb, ite_eq_right hne, ite_eq_left hf]

theorem subtest_error {s t : Completion}
    (hs_def : SKJDefinable s) (ht_def : SKJDefinable t)
    (hs : Completion.comp (embed Behavior.rawSemi) s = s)
    (ht : Completion.comp (embed Behavior.rawSemi) t = t)
    (herr : ¬ app (app (embed (Algebra.denote .s)) s) t ≤ s) :
    app (app subtest (quote s)) (quote t) = TOP := by
  obtain ⟨a, rfl⟩ := hs_def
  obtain ⟨b, rfl⟩ := ht_def
  have ha := isTest_of_comp_semi hs
  have hb := isTest_of_comp_semi ht
  rw [Completion.app_embed, Completion.app_embed, Completion.embed_le_iff] at herr
  have he : Subtesting.SubtestError a b := by
    by_contra hne
    exact herr ((Subtesting.tested_le_left_iff ha hb).mpr hne)
  rw [subtest_quote_embed ha hb, ite_eq_left he]

theorem subtest_refl {s : Completion} (hs_def : SKJDefinable s)
    (hs : Completion.comp (embed Behavior.rawSemi) s = s) :
    app (app subtest (quote s)) (quote s) = I := by
  obtain ⟨a, rfl⟩ := hs_def
  have ha := isTest_of_comp_semi hs
  refine subtest_pass (skjDefinable_embed a) (skjDefinable_embed a) hs hs ?_
  rw [Completion.app_embed, Completion.app_embed]
  apply congrArg embed
  apply Behavior.ext
  intro x
  change Behavior.app a x = Behavior.app (TestingLogic.tested a a) x
  rw [TestingLogic.tested_apply]
  rcases ha.isSemi x with h | h | h <;> rw [h]
  · exact (Behavior.bot_apply _).symm
  · exact (Behavior.identity_apply _).symm
  · exact (Behavior.top_apply _).symm

theorem subtest_skjDefinable {s t : Completion}
    (hs_def : SKJDefinable s) (ht_def : SKJDefinable t)
    (hs : Completion.comp (embed Behavior.rawSemi) s = s)
    (ht : Completion.comp (embed Behavior.rawSemi) t = t) :
    SKJDefinable (app (app subtest (quote s)) (quote t)) := by
  obtain ⟨a, rfl⟩ := hs_def
  obtain ⟨b, rfl⟩ := ht_def
  rw [subtest_quote_embed (isTest_of_comp_semi hs) (isTest_of_comp_semi ht)]
  exact ⟨_, rfl⟩

theorem not_skjDefinable_subtest : ¬ SKJDefinable subtest := by
  classical
  rintro ⟨b, hb⟩
  let u : Term := ClosedLambda.termOf (Behavior.app (Algebra.denote .k) (Bot.bot : Behavior))
  let qu : Behavior := Behavior.box (PlotkinFlat.quote u)
  let g : Behavior := lam1 (cst b ⋆
    (cst (Algebra.denote .box) ⋆ (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote .k) ⋆ v0)) ⋆ cst qu)
  let d : Term := Quoting.fixTerm g
  have hd : Algebra.denote d = Behavior.app (Behavior.app b
      (Behavior.box (PlotkinFlat.quote (.app .k d)))) qu := by
    have h1 := Quoting.denote_fixTerm g
    have h2 (x : Behavior) : Behavior.app g x =
        Behavior.app (Behavior.app b (Behavior.box (Behavior.app (Behavior.app Quoting.QAPP (PlotkinFlat.quote .k)) x))) qu := by
      unfold g
      beta
    rw [h1, h2, Quoting.QAPP_quote]
  have hd_semi : TestingLogic.IsSemi (Algebra.denote d) := by
    have h1 : app (embed Behavior.rawSemi) (embed (Algebra.denote d)) = embed (Algebra.denote d) := by
      calc app (embed Behavior.rawSemi) (embed (Algebra.denote d))
          = app (embed Behavior.rawSemi)
              (app (app subtest (embed (Behavior.box (PlotkinFlat.quote (.app .k d))))) (embed qu)) := by
            rw [hd, ← Completion.app_embed, ← Completion.app_embed, hb]
        _ = app (app subtest (embed (Behavior.box (PlotkinFlat.quote (.app .k d))))) (embed qu) :=
            subtest_semi _ _
        _ = embed (Algebra.denote d) := by
            rw [hd, ← Completion.app_embed, ← Completion.app_embed, hb]
    rw [Completion.app_embed] at h1
    exact (TestingLogic.rawSemi_fixed_iff _).mp (Completion.embedding.injective h1)
  have htest_k (v : Behavior) (hv : TestingLogic.IsSemi v) :
      TestingLogic.IsTest (Behavior.app (Algebra.denote .k) v) := by
    rw [TestingLogic.isTest_iff]
    intro _
    rwa [Behavior.k_apply]
  have hkd : TestingLogic.IsTest (Algebra.denote (.app .k d)) := htest_k _ hd_semi
  have hku : TestingLogic.IsTest (Algebra.denote u) := by
    rw [ClosedLambda.denote_termOf]
    exact htest_k _ (Or.inl rfl)
  have heq : embed (Algebra.denote d) =
      embed (if Subtesting.SubtestError (Algebra.denote (.app .k d)) (Algebra.denote u) then Top.top else
        if Subtesting.SubtestFailure (Algebra.denote (.app .k d)) (Algebra.denote u) then ⊥ else
          Algebra.denote Term.identity) := by
    calc embed (Algebra.denote d)
        = app (app subtest (embed (Behavior.box (PlotkinFlat.quote (.app .k d))))) (embed qu) := by
          rw [hd, ← Completion.app_embed, ← Completion.app_embed, hb]
      _ = app (app subtest (quote (embed (Algebra.denote (.app .k d)))))
            (quote (embed (Algebra.denote u))) :=
          wrapOracle_singleton Subtesting.subtestOperator (.app .k d) u
      _ = _ := subtest_quote_embed hkd hku
  have hnoerr : ¬ Subtesting.SubtestError (Algebra.denote (.app .k d)) (Algebra.denote u) := by
    rintro ⟨x, _, htop⟩
    rw [ClosedLambda.denote_termOf, Behavior.k_apply] at htop
    exact Behavior.bot_ne_top htop
  rw [ite_eq_right hnoerr] at heq
  have hval := Completion.embedding.injective heq
  rcases hd_semi with hbot | hid | htop
  · have hnf : ¬ Subtesting.SubtestFailure (Algebra.denote (.app .k d)) (Algebra.denote u) := by
      rintro ⟨x, hx, _⟩
      change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote d)) x = _ at hx
      rw [Behavior.k_apply, hbot] at hx
      exact Plotkin.idB_ne_bot hx.symm
    rw [ite_eq_right hnf, hbot] at hval
    exact Plotkin.idB_ne_bot hval.symm
  · have hf : Subtesting.SubtestFailure (Algebra.denote (.app .k d)) (Algebra.denote u) := by
      refine ⟨⊥, ?_, ?_⟩
      · change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote d)) ⊥ = _
        rw [Behavior.k_apply, hid]
      · rw [ClosedLambda.denote_termOf, Behavior.k_apply]
    rw [ite_eq_left hf, hid] at hval
    exact Plotkin.idB_ne_bot hval
  · have hnf : ¬ Subtesting.SubtestFailure (Algebra.denote (.app .k d)) (Algebra.denote u) := by
      rintro ⟨x, hx, _⟩
      change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote d)) x = _ at hx
      rw [Behavior.k_apply, htop] at hx
      exact TestingLogic.Verdict.identity_ne_top hx.symm
    rw [ite_eq_right hnf, htop] at hval
    exact TestingLogic.Verdict.identity_ne_top hval.symm

end Hstar.Pomagma.Completed
