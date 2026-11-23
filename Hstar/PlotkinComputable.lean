module

public import Hstar.PlotkinCoded
public import Hstar.PlotkinAlgebraic

/-!
# SKJ defines exactly the computable elements

An element of Plotkin's model is computable when SKJ semidecides the codes of the
finite elements below it. Joining the decoded realizers with `each` realizes any
such element. Conversely, a realizer `x` yields the semidecider
`\c. valid c (test c x) BOT`. This is the analogue of Plotkin's Theorem 5.1, with
`J` and `Y` in place of his parallel conditional and existential.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior OmegaCompletePartialOrder Ty
open Hstar.Plotkin (idB id_app)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-! ## Boolean programs -/

/-- `P` computes the binary boolean function `f` on codes. -/
def IsB2 (P : Behavior) (f : Term → Term → Bool) : Prop :=
  ∀ x y, app (app P (quote x)) (quote y) = boolB (f x y)

theorem and_boolB (u v : Bool) :
    app (app (boolB u) (boolB v)) falseSelector = boolB (u && v) := by
  cases u
  · rw [boolB_false]; rfl
  · rw [boolB_true]; rfl

theorem imp_boolB (u v : Bool) : app (app (boolB u) (boolB v)) kB = boolB (!u || v) := by
  cases u
  · rw [boolB_false]; rfl
  · rw [boolB_true]; rfl

def consOC : Behavior := lam2 (v1 ⋆ cst kB
  ⋆ (cst isJ ⋆ v0 ⋆ cst falseSelector ⋆ cst kB)
  ⋆ (cst isK ⋆ v0 ⋆ cst falseSelector ⋆ cst kB)
  ⋆ (cst kB ⋆ (cst kB ⋆ cst kB)))

theorem consOC_spec : IsB2 consOC consBool := by
  intro c c'
  have h : app (app consOC (quote c)) (quote c') = caseOf (quote c) kB
      (app (app (app isJ (quote c')) falseSelector) kB)
      (app (app (app isK (quote c')) falseSelector) kB) (app kB (app kB kB)) := by
    unfold consOC caseOf; beta
  rw [h, isJ_apply, isK_apply]
  cases c <;> cases c' <;>
    simp [consBool, boolB, kB_apply, falseSelector_apply]

def consIK : Behavior := lam2 (cst matchK ⋆ v1 ⋆ (cst beqC ⋆ v0) ⋆ cst kB)
def consIC : Behavior := lam2 (cst matchK ⋆ v1 ⋆ (cst consIK ⋆ v0) ⋆ cst kB)

theorem consIC_spec : IsB2 consIC consCode := by
  intro c c'
  have h : app (app consIC (quote c)) (quote c') =
      app (app (app matchK (quote c)) (app consIK (quote c'))) kB := by
    unfold consIC; beta
  have hk (t : Term) : app (app consIK (quote c')) (quote t) =
      app (app (app matchK (quote c')) (app beqC (quote t))) kB := by
    unfold consIK; beta
  rw [h, matchK_quote, consCode]
  cases hc : someOf c with
  | none => rfl
  | some t =>
      change app (app consIK (quote c')) (quote t) = _
      rw [hk, matchK_quote]
      cases hc' : someOf c' with
      | none => rfl
      | some t' => exact beq_quote t t'

/-- `\ca cb p q p' q'. ca p p' (cb q q') K`. -/
def svSt : Behavior := lam6 (v5 ⋆ v3 ⋆ v1 ⋆ (v4 ⋆ v2 ⋆ v0) ⋆ cst kB)
/-- `\r x y. r x (r y) F`. -/
def svJn : Behavior := lam3 (v2 ⋆ v1 ⋆ (v2 ⋆ v0) ⋆ cst falseSelector)
def svStep : Behavior := lam6
  (cst shape ⋆ v0 ⋆ (cst svSt ⋆ v5 ⋆ v4 ⋆ v3 ⋆ v2) ⋆ (cst svJn ⋆ v1) ⋆ cst falseSelector)

/-- The check of a step against a tree. -/
def svF (ca cb p q : Behavior) : Behavior := fixed (app (app (app (app svStep ca) cb) p) q)

/-- `\ca cb p q. Y (svStep ca cb p q)`. -/
def svC : Behavior := lam4
  (cst (Algebra.denote .leastFixedPoint) ⋆ (cst svStep ⋆ v3 ⋆ v2 ⋆ v1 ⋆ v0))

theorem svC_apply (ca cb p q : Behavior) :
    app (app (app (app svC ca) cb) p) q = svF ca cb p q := by
  unfold svC
  simp only [lam4_apply, Algebra.eval, eval_cst]
  change app (Algebra.denote .leastFixedPoint) (app (app (app (app svStep ca) cb) p) q) = _
  rw [leastFixedPoint_apply]
  rfl

theorem sv_unfold (ca cb p q h : Behavior) :
    app (svF ca cb p q) h =
      app (app (app (app shape h) (app (app (app (app svSt ca) cb) p) q))
        (app svJn (svF ca cb p q))) falseSelector := by
  rw [svF, fixed_app]
  unfold svStep; beta

theorem svJn_apply (r x y : Behavior) :
    app (app (app svJn r) x) y = app (app (app r x) (app r y)) falseSelector := by
  unfold svJn; beta

theorem sv_spec {ca cb : Behavior} {fa fb : Term → Term → Bool} (ha : IsB2 ca fa)
    (hb : IsB2 cb fb) (p q : Term) : ∀ h,
    app (svF ca cb (quote p) (quote q)) (quote h) = boolB (stepVs fa fb p q h)
  | .app (.app .k p') q' => by
      rw [sv_unfold]
      refine (shape_step p' q' _ _ _).trans ?_
      have hs : app (app (app (app (app (app svSt ca) cb) (quote p)) (quote q)) (quote p'))
          (quote q') = app (app (app (app ca (quote p)) (quote p'))
            (app (app cb (quote q)) (quote q'))) kB := by
        unfold svSt; beta
      rw [hs, ha, hb, imp_boolB]
      simp only [stepVs]
  | .app (.app .j f) g => by
      rw [sv_unfold]
      refine (shape_join f g _ _ _).trans ?_
      rw [svJn_apply, sv_spec ha hb p q f, sv_spec ha hb p q g, and_boolB]
      simp only [stepVs]
  | .s => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .k => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .j => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .app .s _ => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .app .k _ => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .app .j _ => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .app (.app .s _) _ => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]
  | .app (.app (.app _ _) _) _ => by
      rw [sv_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_; simp [stepVs, boolB]

/-- `\ca cb h p q. svC ca cb p q h`. -/
def consSt : Behavior := lam5 (cst svC ⋆ v4 ⋆ v3 ⋆ v1 ⋆ v0 ⋆ v2)
/-- `\r h x y. r x h (r y h) F`. -/
def consJn : Behavior := lam4 (v3 ⋆ v1 ⋆ v2 ⋆ (v3 ⋆ v0 ⋆ v2) ⋆ cst falseSelector)
def consStep : Behavior := lam5
  (cst shape ⋆ v1 ⋆ (cst consSt ⋆ v4 ⋆ v3 ⋆ v0) ⋆ (cst consJn ⋆ v2 ⋆ v0) ⋆ cst falseSelector)

/-- Consistency of two trees at an arrow type. -/
def consF (ca cb : Behavior) : Behavior := fixed (app (app consStep ca) cb)

theorem cons_unfold (ca cb f h : Behavior) :
    app (app (consF ca cb) f) h =
      app (app (app (app shape f) (app (app (app consSt ca) cb) h))
        (app (app consJn (consF ca cb)) h)) falseSelector := by
  rw [consF, fixed_app]
  unfold consStep; beta

theorem consF_spec {ca cb : Behavior} {fa fb : Term → Term → Bool} (ha : IsB2 ca fa)
    (hb : IsB2 cb fb) (y : Term) : ∀ x,
    app (app (consF ca cb) (quote x)) (quote y) = boolB (consArr fa fb x y)
  | .app (.app .k p) q => by
      rw [cons_unfold]
      refine (shape_step p q _ _ _).trans ?_
      have hs : app (app (app (app (app consSt ca) cb) (quote y)) (quote p)) (quote q) =
          app (app (app (app (app svC ca) cb) (quote p)) (quote q)) (quote y) := by
        unfold consSt; beta
      rw [hs, svC_apply, sv_spec ha hb]
      simp only [consArr]
  | .app (.app .j f) g => by
      rw [cons_unfold]
      refine (shape_join f g _ _ _).trans ?_
      have hs : app (app (app (app consJn (consF ca cb)) (quote y)) (quote f)) (quote g) =
          app (app (app (app (consF ca cb) (quote f)) (quote y))
            (app (app (consF ca cb) (quote g)) (quote y))) falseSelector := by
        unfold consJn; beta
      rw [hs, consF_spec ha hb y f, consF_spec ha hb y g, and_boolB]
      simp only [consArr]
  | .s => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .k => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .j => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .app .s _ => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .app .k _ => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .app .j _ => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .app (.app .s _) _ => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]
  | .app (.app (.app _ _) _) _ => by
      rw [cons_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [consArr, boolB]

/-- The consistency check at each type. -/
def consP : Ty → Behavior
  | .o => consOC
  | .iota => consIC
  | .arr a b => consF (consP a) (consP b)

theorem consP_spec : ∀ σ, IsB2 (consP σ) (cons σ)
  | .o => consOC_spec
  | .iota => consIC_spec
  | .arr a b => fun x y => consF_spec (consP_spec a) (consP_spec b) y x

/-- `\va vb p q. va p (vb q) F`. -/
def vSt : Behavior := lam4 (v3 ⋆ v1 ⋆ (v2 ⋆ v0) ⋆ cst falseSelector)
/-- `\c r f g. r f (r g (c f g) F) F`. -/
def vJn : Behavior := lam4
  (v2 ⋆ v1 ⋆ (v2 ⋆ v0 ⋆ (v3 ⋆ v1 ⋆ v0) ⋆ cst falseSelector) ⋆ cst falseSelector)
def vStep : Behavior := lam5
  (cst shape ⋆ v0 ⋆ (cst vSt ⋆ v4 ⋆ v3) ⋆ (cst vJn ⋆ v2 ⋆ v1) ⋆ cst falseSelector)

/-- Validity of a tree at an arrow type. -/
def vF (va vb c : Behavior) : Behavior := fixed (app (app (app vStep va) vb) c)

theorem v_unfold (va vb c x : Behavior) :
    app (vF va vb c) x =
      app (app (app (app shape x) (app (app vSt va) vb))
        (app (app vJn c) (vF va vb c))) falseSelector := by
  rw [vF, fixed_app]
  unfold vStep; beta

theorem vF_spec {va vb c : Behavior} {fa fb : Term → Bool} {fc : Term → Term → Bool}
    (ha : ∀ x, app va (quote x) = boolB (fa x)) (hb : ∀ x, app vb (quote x) = boolB (fb x))
    (hc : IsB2 c fc) : ∀ x, app (vF va vb c) (quote x) = boolB (validArr fa fb fc x)
  | .app (.app .k p) q => by
      rw [v_unfold]
      refine (shape_step p q _ _ _).trans ?_
      have hs : app (app (app (app vSt va) vb) (quote p)) (quote q) =
          app (app (app va (quote p)) (app vb (quote q))) falseSelector := by
        unfold vSt; beta
      rw [hs, ha, hb, and_boolB]
      simp only [validArr]
  | .app (.app .j f) g => by
      rw [v_unfold]
      refine (shape_join f g _ _ _).trans ?_
      have hs : app (app (app (app vJn c) (vF va vb c)) (quote f)) (quote g) =
          app (app (app (vF va vb c) (quote f))
            (app (app (app (vF va vb c) (quote g)) (app (app c (quote f)) (quote g)))
              falseSelector)) falseSelector := by
        unfold vJn; beta
      rw [hs, vF_spec ha hb hc f, vF_spec ha hb hc g, hc, and_boolB, and_boolB]
      simp only [validArr, Bool.and_assoc]
  | .s => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .k => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .j => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .app .s _ => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .app .k _ => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .app .j _ => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .app (.app .s _) _ => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]
  | .app (.app (.app _ _) _) _ => by
      rw [v_unfold]; refine (shape_other (by simp) (by simp) _ _ _).trans ?_
      simp [validArr, boolB]

/-- The validity check at each type. -/
def validP : Ty → Behavior
  | .o => app kB kB
  | .iota => app kB kB
  | .arr a b => vF (validP a) (validP b) (consF (consP a) (consP b))

theorem validP_spec : ∀ (σ : Ty) (c : Term), app (validP σ) (quote c) = boolB (valid σ c)
  | .o, _ => kB_apply _ _
  | .iota, _ => kB_apply _ _
  | .arr a b, c =>
      vF_spec (validP_spec a) (validP_spec b)
        (fun x y => consF_spec (consP_spec a) (consP_spec b) y x) c

/-! ## Computable elements -/

/-- `w` semidecides the set `W` of codes. -/
def Semidecides (w : Behavior) (W : Term → Prop) : Prop :=
  ∀ c, (W c → app w (quote c) = idB) ∧ (¬ W c → app w (quote c) = ⊥)

/-- The codes of finite elements below `d`. -/
def CodesBelow (σ : Ty) (d : σ.dom) (c : Term) : Prop := ∃ e, Coded σ c e ∧ e ≤ d

/-- Plotkin's computable elements, with semidecidability taken inside SKJ. -/
def IsComputable (σ : Ty) (d : σ.dom) : Prop := ∃ w, Semidecides w (CodesBelow σ d)

/-- `W` is a set of codes below `d` that reaches every compact element below `d`. -/
def Generates (σ : Ty) (d : σ.dom) (W : Term → Prop) : Prop :=
  (∀ c, W c → CodesBelow σ d c) ∧
    ∀ q : σ.dom, Compact q → q ≤ d → ∃ c, W c ∧ ∃ e, Coded σ c e ∧ q ≤ e

/-! ## Realizing a limit -/

theorem ground_limit {α : Type} (C : GroundCode α) {d : Part α} {T : Behavior}
    {J : ℕ → Behavior}
    (hfam : ∀ t, ∃ c : Part α, c ≤ d ∧ J t = C.val c)
    (hdense : ∀ q : Part α, q ≤ d → ∃ t, ∃ c : Part α, q ≤ c ∧ J t = C.val c)
    (hT : ∀ G z, app G T ≤ z ↔ ∀ t, app G (J t) ≤ z) : T = C.val d := by
  have hI (x : Behavior) : app idB x = x := id_app x
  apply le_antisymm
  · rw [← hI T]
    refine (hT idB _).mpr fun t => ?_
    obtain ⟨c, hc, hJ⟩ := hfam t
    rw [hI, hJ]
    exact C.val_mono hc
  · obtain ⟨t, c, hc, hJ⟩ := hdense d le_rfl
    have hle : J t ≤ T := by
      have := (hT idB T).mp (by rw [hI]) t
      rwa [hI] at this
    exact (C.val_mono hc).trans (hJ ▸ hle)

/-- A behavior that is the contextual limit of finite realizers realizes `d`. -/
theorem realizes_limit : ∀ (σ : Ty) {d : σ.dom} {T : Behavior} {J : ℕ → Behavior},
    (∀ t, ∃ c, c ≤ d ∧ Realizes σ c (J t)) →
    (∀ q : σ.dom, Compact q → q ≤ d → ∃ t c, q ≤ c ∧ Realizes σ c (J t)) →
    (∀ G z, app G T ≤ z ↔ ∀ t, app G (J t) ≤ z) → Realizes σ d T
  | .o, d, T, J, hfam, hdense, hT =>
      ground_limit boolCode (d := d) hfam (fun q hq => hdense q (compact_part q) hq) hT
  | .iota, d, T, J, hfam, hdense, hT =>
      ground_limit termCode (d := d) hfam (fun q hq => hdense q (compact_part q) hq) hT
  | .arr a b, d, T, J, hfam, hdense, hT => by
      intro x u hu
      refine realizes_limit b (J := fun t => app (J t) u) ?_ ?_ ?_
      · intro t
        obtain ⟨c, hc, hr⟩ := hfam t
        exact ⟨ap c x, le_arr.mp hc x, hr x u hu⟩
      · intro q hq hqd
        -- a compact part of the output comes from a compact part of the input
        let F : a.dom →𝒄 b.dom := d
        have hx : F x ≤ F (ωSup (approx a x)) := F.monotone (le_ωSup_approx a x)
        rw [show F (ωSup (approx a x)) = _ from F.map_ωSup' (approx a x)] at hx
        obtain ⟨k, hk⟩ := hq _ (hqd.trans hx)
        have hk' : q ≤ ap d (proj k a x) := hk
        have hp : Compact (proj k a x) := compact_proj k a x
        classical
        have hstep : stepEl (b := b) (proj k a x) q hp ≤ d := by
          refine le_arr.mpr fun z => ?_
          by_cases hz : proj k a x ≤ z
          · rw [stepEl_of_le q hp hz]
            exact hk'.trans (ap_mono d hz)
          · rw [stepEl_of_not_le q hp hz]
            exact dbot_le b _
        have hfin : FiniteEl (.arr a b) (stepEl (b := b) (proj k a x) q hp) :=
          finiteEl_step hp (finiteEl_iff_compact.mpr hp) (finiteEl_iff_compact.mpr hq)
        obtain ⟨t, c, hc, hr⟩ := hdense _ hfin.compact hstep
        refine ⟨t, ap c x, ?_, hr x u hu⟩
        have h1 := le_arr.mp hc (proj k a x)
        rw [stepEl_of_le q hp le_rfl] at h1
        exact h1.trans (ap_mono c (proj_le k a x))
      · intro G z
        have hbox (w : Behavior) : app (Algebra.comp G (box u)) w = app G (app w u) := by
          rw [Observation.Behavior.comp_apply, box_apply]
        have := hT (Algebra.comp G (box u)) z
        simpa only [hbox] using this

/-! ## Definability -/

/-- `\w R c. w c (R c)`. -/
def guardC : Behavior := lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ v0))

theorem guardC_apply (w R c : Behavior) :
    app (app (app guardC w) R) c = app (app w c) (app R c) := by
  unfold guardC; beta

/-- A semidecided generating set of codes is realized by one recursive join. -/
theorem generated_definable {σ : Ty} {d : σ.dom} {w : Behavior} {W : Term → Prop}
    (hw : Semidecides w W) (hgen : Generates σ d W) :
    Realizes σ d (app each (app (app guardC w) (decode σ).1)) := by
  set f := app (app guardC w) (decode σ).1 with hf
  have hval_pos {c : Term} (h : W c) : app f (quote c) = app (decode σ).1 (quote c) := by
    rw [hf, guardC_apply, (hw c).1 h, id_app]
  have hval_neg {c : Term} (h : ¬ W c) : app f (quote c) = ⊥ := by
    rw [hf, guardC_apply, (hw c).2 h, bot_apply]
  have hsum (l : List Term) : ∃ e : σ.dom, e ≤ d ∧ Realizes σ e (joinOver l f) ∧
      ∀ c q, c ∈ l → W c → Coded σ c q → q ≤ e := by
    induction l with
    | nil => exact ⟨dbot σ, dbot_le σ d, realizes_bot σ (dbot_le σ), by simp⟩
    | cons c l ih =>
        obtain ⟨e', he', hr', hup'⟩ := ih
        change ∃ e : σ.dom, e ≤ d ∧ Realizes σ e (app f (quote c) ⊔ joinOver l f) ∧ _
        by_cases hc : W c
        · obtain ⟨e0, hc0, hle0⟩ := hgen.1 c hc
          obtain ⟨j, hl⟩ := exists_plub σ hle0 he'
          have hle := (plub_le σ (e := d) hl).mpr ⟨hle0, he'⟩
          have hup := (plub_le σ (e := j) hl).mp le_rfl
          refine ⟨j, hle, ?_, fun i q hi hWi hq => ?_⟩
          · rw [hval_pos hc]
            exact realizes_plub σ hl (decode_spec hc0).1 hr'
          · rcases List.mem_cons.mp hi with rfl | hi
            · rw [hq.unique hc0]
              exact hup.1
            · exact (hup' i q hi hWi hq).trans hup.2
        · refine ⟨e', he', ?_, fun i q hi hWi hq => ?_⟩
          · rw [hval_neg hc, bot_sup_eq]
            exact hr'
          · rcases List.mem_cons.mp hi with rfl | hi
            · exact absurd hWi hc
            · exact hup' i q hi hWi hq
  refine realizes_limit σ (J := fun t => joinOver (termsBelow t) f) ?_ ?_ ?_
  · intro t
    obtain ⟨e, he, hr, _⟩ := hsum (termsBelow t)
    exact ⟨e, he, hr⟩
  · intro q hq hqd
    obtain ⟨c, hWc, e0, hc0, hqe⟩ := hgen.2 q hq hqd
    obtain ⟨e, _, hr, hup⟩ := hsum (termsBelow (depth c + 1))
    exact ⟨depth c + 1, e,
      hqe.trans (hup c e0 (mem_termsBelow.mpr (Nat.lt_succ_self _)) hWc hc0), hr⟩
  · intro G z
    have hbox (r : Behavior) : app (Algebra.comp G (box f)) r = app G (app r f) := by
      rw [Observation.Behavior.comp_apply, box_apply]
    have := app_fixed_le_iff (Algebra.comp G (box f)) eachStep z
    simpa only [hbox, unfold_each, each] using this

/-- `\v T x c. v c (T c x) BOT`. -/
def checkC : Behavior := lam4 (v3 ⋆ v0 ⋆ (v2 ⋆ v0 ⋆ v1) ⋆ cst ⊥)

/-- A realizer semidecides the valid codes below it. -/
theorem semidecides_below {σ : Ty} {d : σ.dom} {x : Behavior} (hx : Realizes σ d x) :
    Semidecides (app (app (app checkC (validP σ)) (decode σ).2) x) (CodesBelow σ d) := by
  intro c
  have h : app (app (app (app checkC (validP σ)) (decode σ).2) x) (quote c) =
      app (app (app (validP σ) (quote c)) (app (app (decode σ).2 (quote c)) x)) ⊥ := by
    unfold checkC; beta
  rw [h, validP_spec]
  by_cases hv : valid σ c = true
  · obtain ⟨e, he⟩ := (valid_iff σ c).mp hv
    rw [hv, boolB_true]
    have ht := (decode_spec he).2 d x hx
    refine ⟨fun ⟨e', he', hle⟩ => ht.1 (he.unique he' ▸ hle),
      fun hn => ht.2 fun hle => hn ⟨e, he, hle⟩⟩
  · have hf : valid σ c = false := by simpa using hv
    rw [hf, boolB_false]
    refine ⟨fun ⟨e, he, _⟩ => absurd ((valid_iff σ c).mpr ⟨e, he⟩) hv, fun _ => rfl⟩

/-- PL6: an element of Plotkin's model has a closed SKJ realizer exactly when SKJ
semidecides the finite elements below it. -/
theorem definable_iff_computable {σ : Ty} {d : σ.dom} :
    (∃ t : Term, Realizes σ d (Algebra.denote t)) ↔ IsComputable σ d := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, semidecides_below ht⟩
  · rintro ⟨w, hw⟩
    have hgen : Generates σ d (CodesBelow σ d) := by
      refine ⟨fun _ h => h, fun q hq hqd => ?_⟩
      obtain ⟨c, hc⟩ := exists_coded (finiteEl_iff_compact.mpr hq)
      exact ⟨c, ⟨q, hc, hqd⟩, q, hc, le_rfl⟩
    obtain ⟨t, ht⟩ := exists_term (app each (app (app guardC w) (decode σ).1))
    exact ⟨t, ht ▸ generated_definable hw hgen⟩

end Hstar.PlotkinFlat
