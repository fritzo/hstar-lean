module

public import Hstar.PlotkinFlat
import Hstar.PlotkinAlgebraic

/-!
# Finite elements as flat codes

A finite element of Plotkin's model is a closed term read as a tree of steps and
joins. One program per type decodes a code into a realizer, and another into a
test. Every type is coherent, so consistency of two trees is a pairwise check on
their steps, and `validP` decides whether a code denotes an element.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior OmegaCompletePartialOrder Ty
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-! ## Codes of finite elements -/

/-- The code of the step `p => q`. -/
abbrev stepCode (p q : Term) : Term := .app (.app .k p) q

/-- The code of the join of `f` and `g`. -/
abbrev joinCode (f g : Term) : Term := .app (.app .j f) g

def boolOf : Term → Part Bool
  | .k => Part.some true
  | .j => Part.some false
  | _ => Part.none

/-- The value of a code at the flat type: `K t` is `t`, and anything else is BOT. -/
def someOf : Term → Option Term
  | .app .k t => some t
  | _ => none

def codeOf (c : Term) : Part Term := Part.ofOption (someOf c)

/-- `Coded σ c d`: the tree `c` denotes the finite element `d`. -/
inductive Coded : (σ : Ty) → Term → σ.dom → Prop
  | bool (c : Term) : Coded .o c (boolOf c)
  | code (c : Term) : Coded .iota c (codeOf c)
  | step {a b : Ty} {x y : Term} {p : a.dom} {q : b.dom} {h : (Ty.arr a b).dom} :
      Coded a x p → Coded b y q → (∀ z, p ≤ z → ap h z = q) →
      (∀ z, ¬ p ≤ z → ∀ w, ap h z ≤ w) → Coded (.arr a b) (stepCode x y) h
  | join {a b : Ty} {x y : Term} {f g h : (Ty.arr a b).dom} :
      Coded (.arr a b) x f → Coded (.arr a b) y g → PLub (.arr a b) f g h →
      Coded (.arr a b) (joinCode x y) h

theorem exists_boolOf (d : Part Bool) : ∃ c, boolOf c = d := by
  rcases part_cases d with rfl | ⟨v, rfl⟩
  · exact ⟨.s, rfl⟩
  · cases v
    · exact ⟨.j, rfl⟩
    · exact ⟨.k, rfl⟩

theorem exists_codeOf (d : Part Term) : ∃ c, codeOf c = d := by
  rcases part_cases d with rfl | ⟨t, rfl⟩
  · exact ⟨.s, rfl⟩
  · exact ⟨.app .k t, rfl⟩

/-- Every finite element has a code. -/
theorem exists_coded {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) : ∃ c, Coded σ c d := by
  induction hd with
  | bool d =>
      obtain ⟨c, rfl⟩ := exists_boolOf d
      exact ⟨c, .bool c⟩
  | code d =>
      obtain ⟨c, rfl⟩ := exists_codeOf d
      exact ⟨c, .code c⟩
  | step _ _ hup hlow ihp ihq =>
      obtain ⟨x, hx⟩ := ihp
      obtain ⟨y, hy⟩ := ihq
      exact ⟨_, .step hx hy hup hlow⟩
  | join _ _ hl ihf ihg =>
      obtain ⟨x, hx⟩ := ihf
      obtain ⟨y, hy⟩ := ihg
      exact ⟨_, .join hx hy hl⟩

/-- Every coded element is finite. -/
theorem Coded.finite {σ : Ty} {c : Term} {d : σ.dom} (hd : Coded σ c d) : FiniteEl σ d := by
  induction hd with
  | bool c => exact .bool _
  | code c => exact .code _
  | step _ _ hup hlow ihp ihq => exact .step ihp ihq hup hlow
  | join _ _ hl ihf ihg => exact .join ihf ihg hl

/-! ## Reading the shape of a code -/

/-- `\st jn o y t x. t o (st x y) (jn x y) (K (K o))`. -/
def shapeB : Behavior := lam6
  (v1 ⋆ v3 ⋆ (v5 ⋆ v0 ⋆ v2) ⋆ (v4 ⋆ v0 ⋆ v2) ⋆ (cst kB ⋆ (cst kB ⋆ v3)))

/-- `\st jn o h y. h o o o (shapeB st jn o y)`. -/
def shapeA : Behavior := lam5 (v1 ⋆ v2 ⋆ v2 ⋆ v2 ⋆ (cst shapeB ⋆ v4 ⋆ v3 ⋆ v2 ⋆ v0))

/-- `\c st jn o. c o o o (shapeA st jn o)`, dispatching on step, join or other. -/
def shape : Behavior := lam4 (v3 ⋆ v0 ⋆ v0 ⋆ v0 ⋆ (cst shapeA ⋆ v2 ⋆ v1 ⋆ v0))

theorem shape_apply (c st jn o : Behavior) :
    app (app (app (app shape c) st) jn) o = caseOf c o o o (app (app (app shapeA st) jn) o) := by
  unfold shape caseOf; beta

theorem shapeA_apply (st jn o h y : Behavior) :
    app (app (app (app (app shapeA st) jn) o) h) y =
      caseOf h o o o (app (app (app (app shapeB st) jn) o) y) := by
  unfold shapeA caseOf; beta

theorem shapeB_apply (st jn o y t x : Behavior) :
    app (app (app (app (app (app shapeB st) jn) o) y) t) x =
      caseOf t o (app (app st x) y) (app (app jn x) y) (app kB (app kB o)) := by
  unfold shapeB caseOf; beta

theorem shape_step (p q : Term) (st jn o : Behavior) :
    app (app (app (app shape (quote (stepCode p q))) st) jn) o =
      app (app st (quote p)) (quote q) := by
  rw [shape_apply, case_app, shapeA_apply, case_app, shapeB_apply, case_k]

theorem shape_join (f g : Term) (st jn o : Behavior) :
    app (app (app (app shape (quote (joinCode f g))) st) jn) o =
      app (app jn (quote f)) (quote g) := by
  rw [shape_apply, case_app, shapeA_apply, case_app, shapeB_apply, case_j]

theorem shape_other {c : Term} (h1 : ∀ p q, c ≠ stepCode p q) (h2 : ∀ p q, c ≠ joinCode p q)
    (st jn o : Behavior) : app (app (app (app shape (quote c)) st) jn) o = o := by
  rw [shape_apply]
  cases c with
  | s => simp
  | k => simp
  | j => simp
  | app h y =>
      rw [case_app, shapeA_apply]
      cases h with
      | s => simp
      | k => simp
      | j => simp
      | app t x =>
          rw [case_app, shapeB_apply]
          cases t with
          | s => simp
          | k => exact absurd rfl (h1 x y)
          | j => exact absurd rfl (h2 x y)
          | app u v => rw [case_app, kkB_apply]

/-- The result of matching `K t`. -/
def matchKA : Behavior := lam4 (v1 ⋆ v2 ⋆ (v3 ⋆ v0) ⋆ v2 ⋆ (cst kB ⋆ (cst kB ⋆ v2)))

/-- `\c f n. f t` if `c = K t`, and `n` otherwise. -/
def matchK : Behavior := lam3 (v2 ⋆ v0 ⋆ v0 ⋆ v0 ⋆ (cst matchKA ⋆ v1 ⋆ v0))

theorem matchK_quote (c : Term) (f n : Behavior) :
    app (app (app matchK (quote c)) f) n =
      match someOf c with
      | some t => app f (quote t)
      | none => n := by
  have h : app (app (app matchK (quote c)) f) n =
      caseOf (quote c) n n n (app (app matchKA f) n) := by
    unfold matchK caseOf; beta
  have hA (u y : Behavior) : app (app (app (app matchKA f) n) u) y =
      caseOf u n (app f y) n (app kB (app kB n)) := by
    unfold matchKA caseOf; beta
  rw [h]
  cases c with
  | s => simp [someOf]
  | k => simp [someOf]
  | j => simp [someOf]
  | app u y =>
      rw [case_app, hA]
      cases u with
      | s => simp [someOf]
      | k => simp [someOf]
      | j => simp [someOf]
      | app v w => rw [case_app, kkB_apply]; simp [someOf]

/-! ## Decoders -/

theorem partTest_none {α : Type} (C : GroundCode α) :
    C.partTest Part.none = app (Algebra.denote .k) idB := by
  rw [GroundCode.partTest, dite_eq_right (by simp)]

theorem partTest_some {α : Type} (C : GroundCode α) (v : α) :
    C.partTest (Part.some v) = C.test v := by
  rw [GroundCode.partTest, dite_eq_left (by simp)]
  rfl

def boolR : Behavior := lam1
  (v0 ⋆ cst ⊥ ⋆ cst (boolCode.code true) ⋆ cst (boolCode.code false) ⋆ (cst kB ⋆ (cst kB ⋆ cst ⊥)))

def boolT : Behavior := lam1
  (v0 ⋆ (cst kB ⋆ cst idB) ⋆ cst (boolCode.test true) ⋆ cst (boolCode.test false)
    ⋆ (cst kB ⋆ (cst kB ⋆ (cst kB ⋆ cst idB))))

theorem boolR_quote (c : Term) : app boolR (quote c) = boolCode.val (boolOf c) := by
  have h : app boolR (quote c) = caseOf (quote c) ⊥ (boolCode.code true) (boolCode.code false)
      (app kB (app kB ⊥)) := by
    unfold boolR caseOf; beta
  rw [h]
  cases c with
  | s => rw [case_s]; exact (boolCode.val_of_not_dom (by simp [boolOf])).symm
  | k => rw [case_k]; exact (boolCode.val_of_mem (Part.mem_some true)).symm
  | j => rw [case_j]; exact (boolCode.val_of_mem (Part.mem_some false)).symm
  | app x y =>
      rw [case_app, kkB_apply]
      exact (boolCode.val_of_not_dom (by simp [boolOf])).symm

theorem boolT_quote (c : Term) : app boolT (quote c) = boolCode.partTest (boolOf c) := by
  have h : app boolT (quote c) = caseOf (quote c) (app kB idB) (boolCode.test true)
      (boolCode.test false) (app kB (app kB (app kB idB))) := by
    unfold boolT caseOf; beta
  rw [h]
  cases c with
  | s => rw [case_s]; exact (partTest_none boolCode).symm
  | k => rw [case_k]; exact (partTest_some boolCode true).symm
  | j => rw [case_j]; exact (partTest_some boolCode false).symm
  | app x y => rw [case_app, kkB_apply]; exact (partTest_none boolCode).symm

def codeR : Behavior := lam1 (cst matchK ⋆ v0 ⋆ cst idB ⋆ cst ⊥)
def codeT : Behavior := lam1 (cst matchK ⋆ v0 ⋆ cst eqC ⋆ (cst kB ⋆ cst idB))

theorem codeR_quote (c : Term) : app codeR (quote c) = termCode.val (codeOf c) := by
  have h : app codeR (quote c) = app (app (app matchK (quote c)) idB) ⊥ := by
    unfold codeR; beta
  rw [h, matchK_quote, codeOf]
  cases someOf c with
  | none => exact termCode_none.symm
  | some t =>
      change app idB (quote t) = _
      rw [id_app]
      exact (termCode_some t).symm

theorem codeT_quote (c : Term) : app codeT (quote c) = termCode.partTest (codeOf c) := by
  have h : app codeT (quote c) = app (app (app matchK (quote c)) eqC) (app kB idB) := by
    unfold codeT; beta
  rw [h, matchK_quote, codeOf]
  cases someOf c with
  | none => exact (partTest_none termCode).symm
  | some t => exact (partTest_some termCode t).symm

/-- `\c t x. c x t`. -/
def stepC : Behavior := lam3 (v2 ⋆ v0 ⋆ v1)
/-- `\u c h. c (h u)`. -/
def atC : Behavior := lam3 (v1 ⋆ (v0 ⋆ v2))
/-- `\c d h. c h (d h)`. -/
def andC : Behavior := lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ v0))

theorem stepC_apply (c t x : Behavior) : app (app (app stepC c) t) x = app (app c x) t := by
  unfold stepC; beta

theorem atC_apply (u c h : Behavior) : app (app (app atC u) c) h = app c (app h u) := by
  unfold atC; beta

theorem andC_apply (c d h : Behavior) :
    app (app (app andC c) d) h = app (app c h) (app d h) := by
  unfold andC; beta

def rSt : Behavior := lam4 (cst stepC ⋆ (v3 ⋆ v1) ⋆ (v2 ⋆ v0))
def rJn : Behavior := lam3 (.const .j ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))
def rBody : Behavior := lam4 (cst shape ⋆ v0 ⋆ (cst rSt ⋆ v3 ⋆ v2) ⋆ (cst rJn ⋆ v1) ⋆ cst ⊥)

def tSt : Behavior := lam4 (cst atC ⋆ (v3 ⋆ v1) ⋆ (v2 ⋆ v0))
def tJn : Behavior := lam3 (cst andC ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))
def tBody : Behavior := lam4 (cst shape ⋆ v0 ⋆ (cst tSt ⋆ v3 ⋆ v2) ⋆ (cst tJn ⋆ v1) ⋆ cst ⊥)

/-- The realizer and test decoders at each type. -/
def decode : Ty → Behavior × Behavior
  | .o => (boolR, boolT)
  | .iota => (codeR, codeT)
  | .arr a b =>
      (fixed (app (app rBody (decode a).2) (decode b).1),
        fixed (app (app tBody (decode a).1) (decode b).2))

theorem fixed_app (f x : Behavior) : app (fixed f) x = app (app f (fixed f)) x :=
  congrArg (fun y => app y x) (fixed_unfold f)

section Unfold

variable (a b : Ty) (x y : Term)

theorem decodeR_arr (c : Term) : app (decode (.arr a b)).1 (quote c) =
    app (app (app (app shape (quote c)) (app (app rSt (decode a).2) (decode b).1))
      (app rJn (decode (.arr a b)).1)) ⊥ := by
  change app (fixed _) _ = _
  rw [fixed_app]
  unfold rBody; beta

theorem decodeT_arr (c : Term) : app (decode (.arr a b)).2 (quote c) =
    app (app (app (app shape (quote c)) (app (app tSt (decode a).1) (decode b).2))
      (app tJn (decode (.arr a b)).2)) ⊥ := by
  change app (fixed _) _ = _
  rw [fixed_app]
  unfold tBody; beta

theorem decodeR_step : app (decode (.arr a b)).1 (quote (stepCode x y)) =
    app (app stepC (app (decode a).2 (quote x))) (app (decode b).1 (quote y)) := by
  rw [decodeR_arr, shape_step]
  unfold rSt; beta

theorem decodeR_join : app (decode (.arr a b)).1 (quote (joinCode x y)) =
    app (decode (.arr a b)).1 (quote x) ⊔ app (decode (.arr a b)).1 (quote y) := by
  rw [decodeR_arr, shape_join]
  unfold rJn
  simp only [lam3_apply, Algebra.eval]
  change app (app (Algebra.denote .j) _) _ = _
  rw [j_apply]
  rfl

theorem decodeT_step : app (decode (.arr a b)).2 (quote (stepCode x y)) =
    app (app atC (app (decode a).1 (quote x))) (app (decode b).2 (quote y)) := by
  rw [decodeT_arr, shape_step]
  unfold tSt; beta

theorem decodeT_join : app (decode (.arr a b)).2 (quote (joinCode x y)) =
    app (app andC (app (decode (.arr a b)).2 (quote x))) (app (decode (.arr a b)).2 (quote y)) := by
  rw [decodeT_arr, shape_join]
  unfold tJn; beta

end Unfold

/-- `c` tests whether a realized element lies above `d`. -/
def TestsAbove (σ : Ty) (d : σ.dom) (c : Behavior) : Prop :=
  ∀ (e : σ.dom) (x : Behavior), Realizes σ e x →
    (d ≤ e → app c x = idB) ∧ (¬ d ≤ e → app c x = ⊥)

/-- One program per type decodes each code into a realizer and a test. -/
theorem decode_spec {σ : Ty} {c : Term} {d : σ.dom} (hd : Coded σ c d) :
    Realizes σ d (app (decode σ).1 (quote c)) ∧ TestsAbove σ d (app (decode σ).2 (quote c)) := by
  induction hd with
  | bool c =>
      refine ⟨boolR_quote c, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      change (_ → app (app boolT (quote c)) _ = _) ∧ (_ → app (app boolT (quote c)) _ = _)
      rw [boolT_quote]
      exact boolCode.partTest_spec _ e
  | code c =>
      refine ⟨codeR_quote c, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      change (_ → app (app codeT (quote c)) _ = _) ∧ (_ → app (app codeT (quote c)) _ = _)
      rw [codeT_quote]
      exact termCode.partTest_spec _ e
  | @step a b x y p q h _ _ hup hlow ihp ihq =>
      obtain ⟨htp, hcp⟩ := ihp
      obtain ⟨htq, hcq⟩ := ihq
      rw [decodeR_step, decodeT_step]
      refine ⟨?_, ?_⟩
      · intro e u hu
        rw [stepC_apply]
        by_cases hpe : p ≤ e
        · rw [(hcp e u hu).1 hpe, id_app, hup e hpe]
          exact htq
        · rw [(hcp e u hu).2 hpe, bot_apply]
          exact realizes_bot b (hlow e hpe)
      · intro g k hk
        have hiff : h ≤ g ↔ q ≤ ap g p := by
          constructor
          · intro hle
            have := le_arr.mp hle p
            rwa [hup p le_rfl] at this
          · intro hle
            refine le_arr.mpr fun z => ?_
            by_cases hpz : p ≤ z
            · rw [hup z hpz]
              exact hle.trans (ap_mono g hpz)
            · exact hlow z hpz _
        have hv := hcq (ap g p) (app k _) (hk p _ htp)
        rw [atC_apply]
        exact ⟨fun hle => hv.1 (hiff.mp hle), fun hle => hv.2 fun hq => hle (hiff.mpr hq)⟩
  | @join a b x y f g h _ _ hl ihf ihg =>
      obtain ⟨htf, hcf⟩ := ihf
      obtain ⟨htg, hcg⟩ := ihg
      rw [decodeR_join, decodeT_join]
      refine ⟨realizes_plub (.arr a b) hl htf htg, fun e z hz => ?_⟩
      have hiff := plub_le (.arr a b) (e := e) hl
      rw [andC_apply]
      constructor
      · intro hle
        obtain ⟨h1, h2⟩ := hiff.mp hle
        rw [(hcf e z hz).1 h1, (hcg e z hz).1 h2, id_app]
      · intro hle
        by_cases h1 : f ≤ e
        · have h2 : ¬ g ≤ e := fun h2 => hle (hiff.mpr ⟨h1, h2⟩)
          rw [(hcf e z hz).1 h1, (hcg e z hz).2 h2, id_app]
        · rw [(hcf e z hz).2 h1, bot_apply]

/-- A code denotes at most one element. -/
theorem Coded.unique {σ : Ty} {c : Term} {d e : σ.dom} (hd : Coded σ c d) (he : Coded σ c e) :
    d = e := by
  obtain ⟨rd, td⟩ := decode_spec hd
  obtain ⟨re, te⟩ := decode_spec he
  have hself := (td d _ rd).1 le_rfl
  have hselfe := (te e _ re).1 le_rfl
  apply le_antisymm
  · by_contra hne
    rw [(td e _ re).2 hne] at hself
    exact idB_ne_bot hself.symm
  · by_contra hne
    rw [(te d _ rd).2 hne] at hselfe
    exact idB_ne_bot hselfe.symm

/-! ## Coherence -/

/-- Two elements have an upper bound. -/
def Compat {σ : Ty} (x y : σ.dom) : Prop := ∃ k, x ≤ k ∧ y ≤ k

theorem Compat.symm {σ : Ty} {x y : σ.dom} (h : Compat x y) : Compat y x :=
  let ⟨k, h1, h2⟩ := h
  ⟨k, h2, h1⟩

theorem part_compat {α : Type} {d e : Part α} :
    (∃ k, d ≤ k ∧ e ≤ k) ↔ ∀ v ∈ d, ∀ w ∈ e, v = w := by
  constructor
  · rintro ⟨k, h1, h2⟩ v hv w hw
    exact Part.mem_unique (h1 _ hv) (h2 _ hw)
  · intro h
    by_cases hd : d.Dom
    · refine ⟨d, le_rfl, fun w hw => ?_⟩
      rw [← h _ (Part.get_mem hd) w hw]
      exact Part.get_mem hd
    · exact ⟨e, fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hd, le_rfl⟩

theorem part_lub_mem {α : Type} {f g j : Part α} (hl : IsLUB ({f, g} : Set (Part α)) j)
    {v : α} (hv : v ∈ j) : v ∈ f ∨ v ∈ g := by
  by_contra hne
  push Not at hne
  have hnone (x : Part α) (hx : x ≤ j) (hn : v ∉ x) : x = Part.none := by
    apply Part.eq_none_iff.mpr
    intro w hw
    exact hn (Part.mem_unique (hx _ hw) hv ▸ hw)
  have hf := hnone f (hl.1 (by simp)) hne.1
  have hg := hnone g (hl.1 (by simp)) hne.2
  have hle : j ≤ Part.none := hl.2 (by rintro x (rfl | rfl) <;> simp [hf, hg])
  exact Part.notMem_none v (hle v hv)

/-- Pointwise compatible functions have a pointwise least upper bound. -/
theorem exists_plub_arr {a b : Ty} {f g : (arr a b).dom}
    (h : ∀ x, Compat (ap f x) (ap g x)) : ∃ j, PLub (arr a b) f g j := by
  have hex (x : a.dom) : ∃ j, PLub b (ap f x) (ap g x) j := by
    obtain ⟨k, h1, h2⟩ := h x
    exact exists_plub b h1 h2
  choose H hH using hex
  have hle (x : a.dom) : ap f x ≤ H x ∧ ap g x ≤ H x := (plub_le b (hH x)).mp le_rfl
  have hm : Monotone H := fun x y hxy => (plub_le b (hH x)).mpr
    ⟨(ap_mono f hxy).trans (hle y).1, (ap_mono g hxy).trans (hle y).2⟩
  exact ⟨mkC H hm fun c z hz => (plub_le b (hH _)).mpr
    ⟨ap_ωSup_le f c z fun i => (hle _).1.trans (hz i),
      ap_ωSup_le g c z fun i => (hle _).2.trans (hz i)⟩, fun x => hH x⟩

theorem compat_arr {a b : Ty} {f g : (arr a b).dom} :
    Compat f g ↔ ∀ x, Compat (ap f x) (ap g x) := by
  constructor
  · rintro ⟨k, h1, h2⟩ x
    exact ⟨ap k x, le_arr.mp h1 x, le_arr.mp h2 x⟩
  · intro h
    obtain ⟨j, hj⟩ := exists_plub_arr h
    obtain ⟨h1, h2⟩ := (plub_le (arr a b) hj).mp le_rfl
    exact ⟨j, h1, h2⟩

/-- Coherence: a least upper bound is compatible with whatever both parts are. -/
theorem compat_plub : ∀ (σ : Ty) {f g j h : σ.dom}, PLub σ f g j →
    Compat f h → Compat g h → Compat j h
  | .o, f, g, j, h, hl, h1, h2 => by
      refine part_compat.mpr fun v hv w hw => ?_
      rcases part_lub_mem (α := Bool) hl hv with hm | hm
      · exact part_compat.mp h1 v hm w hw
      · exact part_compat.mp h2 v hm w hw
  | .iota, f, g, j, h, hl, h1, h2 => by
      refine part_compat.mpr fun v hv w hw => ?_
      rcases part_lub_mem (α := Term) hl hv with hm | hm
      · exact part_compat.mp h1 v hm w hw
      · exact part_compat.mp h2 v hm w hw
  | .arr _ b, _, _, _, _, hl, h1, h2 => compat_arr.mpr fun x =>
      compat_plub b (hl x) (compat_arr.mp h1 x) (compat_arr.mp h2 x)

/-! ## Consistency and validity -/

def consBool : Term → Term → Bool
  | .k, .j => false
  | .j, .k => false
  | _, _ => true

def consCode (c c' : Term) : Bool :=
  match someOf c, someOf c' with
  | some t, some t' => decide (t = t')
  | _, _ => true

/-- A step is consistent with a tree. -/
def stepVs (ca cb : Term → Term → Bool) (p q : Term) : Term → Bool
  | .app (.app .k p') q' => !ca p p' || cb q q'
  | .app (.app .j f) g => stepVs ca cb p q f && stepVs ca cb p q g
  | _ => false

def consArr (ca cb : Term → Term → Bool) : Term → Term → Bool
  | .app (.app .k p) q, h => stepVs ca cb p q h
  | .app (.app .j f) g, h => consArr ca cb f h && consArr ca cb g h
  | _, _ => false

/-- Two codes of a type denote compatible elements. -/
def cons : Ty → Term → Term → Bool
  | .o => consBool
  | .iota => consCode
  | .arr a b => consArr (cons a) (cons b)

def validArr (va vb : Term → Bool) (ca : Term → Term → Bool) : Term → Bool
  | .app (.app .k p) q => va p && vb q
  | .app (.app .j f) g => validArr va vb ca f && validArr va vb ca g && ca f g
  | _ => false

/-- A code denotes an element of the type. -/
def valid : Ty → Term → Bool
  | .o, _ => true
  | .iota, _ => true
  | .arr a b, c => validArr (valid a) (valid b) (consArr (cons a) (cons b)) c

theorem consBool_iff (c c' : Term) :
    consBool c c' = true ↔ ∀ v ∈ boolOf c, ∀ w ∈ boolOf c', v = w := by
  cases c <;> cases c' <;> simp [consBool, boolOf]

theorem consCode_iff (c c' : Term) :
    consCode c c' = true ↔ ∀ v ∈ codeOf c, ∀ w ∈ codeOf c', v = w := by
  simp only [consCode, codeOf]
  cases someOf c <;> cases someOf c' <;> simp

/-- A step against a coded tree, given correct checks at the two smaller types. -/
theorem stepVs_iff {a b : Ty} {x y : Term} {p : a.dom} {q : b.dom} {s : (arr a b).dom}
    (hca : ∀ {c c' : Term} {d e : a.dom}, Coded a c d → Coded a c' e →
      (cons a c c' = true ↔ Compat d e))
    (hcb : ∀ {c c' : Term} {d e : b.dom}, Coded b c d → Coded b c' e →
      (cons b c c' = true ↔ Compat d e))
    (hx : Coded a x p) (hy : Coded b y q)
    (hup : ∀ z, p ≤ z → ap s z = q) (hlow : ∀ z, ¬ p ≤ z → ∀ w, ap s z ≤ w) :
    ∀ {t : Term} {e : (arr a b).dom}, Coded (arr a b) t e →
      (stepVs (cons a) (cons b) x y t = true ↔ Compat s e)
  | _, h', @Coded.step _ _ x' _ p' _ _ hx' hy' hup' hlow' => by
      simp only [stepVs, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro hor
        refine compat_arr.mpr fun z => ?_
        by_cases h1 : p ≤ z
        · by_cases h2 : p' ≤ z
          · rw [hup z h1, hup' z h2]
            rcases hor with hn | hc
            · have : cons a x x' = true := (hca hx hx').mpr ⟨z, h1, h2⟩
              rw [this] at hn
              cases hn
            · exact (hcb hy hy').mp hc
          · exact ⟨ap s z, le_rfl, hlow' z h2 _⟩
        · exact ⟨ap h' z, hlow z h1 _, le_rfl⟩
      · rintro ⟨k, hsk, hek⟩
        by_cases hc : cons a x x' = true
        · obtain ⟨r, h1, h2⟩ := (hca hx hx').mp hc
          refine Or.inr ((hcb hy hy').mpr ⟨ap k r, ?_, ?_⟩)
          · have := le_arr.mp hsk r
            rwa [hup r h1] at this
          · have := le_arr.mp hek r
            rwa [hup' r h2] at this
        · exact Or.inl (by simpa using hc)
  | _, _, .join hf hg hl => by
      simp only [stepVs, Bool.and_eq_true]
      rw [stepVs_iff hca hcb hx hy hup hlow hf, stepVs_iff hca hcb hx hy hup hlow hg]
      constructor
      · rintro ⟨h1, h2⟩
        exact (compat_plub (arr a b) hl h1.symm h2.symm).symm
      · rintro ⟨k, hsk, hek⟩
        obtain ⟨h1, h2⟩ := (plub_le (arr a b) hl).mp hek
        exact ⟨⟨k, hsk, h1⟩, ⟨k, hsk, h2⟩⟩

theorem consArr_iff {a b : Ty}
    (hca : ∀ {c c' : Term} {d e : a.dom}, Coded a c d → Coded a c' e →
      (cons a c c' = true ↔ Compat d e))
    (hcb : ∀ {c c' : Term} {d e : b.dom}, Coded b c d → Coded b c' e →
      (cons b c c' = true ↔ Compat d e)) {c' : Term} {e : (arr a b).dom}
    (hc' : Coded (arr a b) c' e) :
    ∀ {c : Term} {d : (arr a b).dom}, Coded (arr a b) c d →
      (consArr (cons a) (cons b) c c' = true ↔ Compat d e)
  | _, _, .step hx hy hup hlow => by
      simp only [consArr]
      exact stepVs_iff hca hcb hx hy hup hlow hc'
  | _, _, .join hf hg hl => by
      simp only [consArr, Bool.and_eq_true]
      rw [consArr_iff hca hcb hc' hf, consArr_iff hca hcb hc' hg]
      constructor
      · rintro ⟨h1, h2⟩
        exact compat_plub (arr a b) hl h1 h2
      · rintro ⟨k, hjk, hek⟩
        obtain ⟨h1, h2⟩ := (plub_le (arr a b) hl).mp hjk
        exact ⟨⟨k, h1, hek⟩, ⟨k, h2, hek⟩⟩

/-- `cons` decides compatibility of coded elements. -/
theorem cons_iff : ∀ (σ : Ty) {c c' : Term} {d e : σ.dom}, Coded σ c d → Coded σ c' e →
    (cons σ c c' = true ↔ Compat d e)
  | .o, _, _, _, _, .bool _, .bool _ => (consBool_iff _ _).trans part_compat.symm
  | .iota, _, _, _, _, .code _, .code _ => (consCode_iff _ _).trans part_compat.symm
  | .arr a b, _, _, _, _, hc, hc' => consArr_iff (cons_iff a) (cons_iff b) hc' hc

/-- A step between coded elements exists. -/
theorem exists_coded_step {a b : Ty} {x y : Term} {p : a.dom} {q : b.dom}
    (hx : Coded a x p) (hy : Coded b y q) : ∃ h, Coded (arr a b) (stepCode x y) h := by
  classical
  have hp : Compact p := hx.finite.compact
  exact ⟨stepEl p q hp, .step hx hy (fun _ h => stepEl_of_le q hp h)
    (fun _ h w => by rw [stepEl_of_not_le q hp h]; exact dbot_le b w)⟩

theorem validArr_iff {a b : Ty}
    (hva : ∀ c, valid a c = true ↔ ∃ d, Coded a c d)
    (hvb : ∀ c, valid b c = true ↔ ∃ d, Coded b c d) :
    ∀ c, validArr (valid a) (valid b) (consArr (cons a) (cons b)) c = true ↔
      ∃ d, Coded (arr a b) c d
  | .app (.app .k x) y => by
      simp only [validArr, Bool.and_eq_true, hva, hvb]
      constructor
      · rintro ⟨⟨p, hp⟩, q, hq⟩
        exact exists_coded_step hp hq
      · rintro ⟨d, hd⟩
        cases hd with
        | step hx hy _ _ => exact ⟨⟨_, hx⟩, _, hy⟩
  | .app (.app .j f) g => by
      simp only [validArr, Bool.and_eq_true, validArr_iff hva hvb f, validArr_iff hva hvb g]
      constructor
      · rintro ⟨⟨⟨d, hd⟩, e, he⟩, hc⟩
        obtain ⟨k, h1, h2⟩ := (cons_iff (arr a b) hd he).mp hc
        obtain ⟨j, hj⟩ := exists_plub (arr a b) h1 h2
        exact ⟨j, .join hd he hj⟩
      · rintro ⟨d, hd⟩
        cases hd with
        | join hf hg hl =>
            obtain ⟨h1, h2⟩ := (plub_le (arr a b) hl).mp le_rfl
            exact ⟨⟨⟨_, hf⟩, _, hg⟩, (cons_iff (arr a b) hf hg).mpr ⟨_, h1, h2⟩⟩
  | .s => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .k => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .j => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .app .s _ => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .app .k _ => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .app .j _ => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .app (.app .s _) _ => by simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
  | .app (.app (.app _ _) _) _ => by
      simp only [validArr]; exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩

/-- `valid` holds exactly on codes of elements. -/
theorem valid_iff : ∀ (σ : Ty) (c : Term), valid σ c = true ↔ ∃ d, Coded σ c d
  | .o, c => by simpa [valid] using ⟨_, Coded.bool c⟩
  | .iota, c => by simpa [valid] using ⟨_, Coded.code c⟩
  | .arr a b, c => validArr_iff (valid_iff a) (valid_iff b) c

end Hstar.PlotkinFlat
