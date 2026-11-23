module

public import Hstar.ClosedLambda
public import Hstar.Plotkin
public import Mathlib.Data.Part

/-!
# Flat SKJ codes

The datatype `mu t. 1 + 1 + 1 + t * t` reflects SKJ's own syntax, so closed terms
serve as data. `quote` is its Scott encoding. A recursive retract makes the type
flat, `eqC` tests equality, and `each` enumerates every code by a recursive join.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior
open scoped Algebra
open Hstar.Plotkin (idB id_app idB_ne_bot stepB stepB_apply)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-! ## Ground codes -/

/-- Codes and equality tests for the values of a flat ground type. -/
structure GroundCode (α : Type) where
  code : α → Behavior
  test : α → Behavior
  test_code : ∀ v w, v = w → app (test v) (code w) = idB
  test_ne : ∀ v w, v ≠ w → app (test v) (code w) = ⊥
  test_bot : ∀ v, app (test v) ⊥ = ⊥

namespace GroundCode

variable {α : Type} (C : GroundCode α)

open Classical in
/-- The code of a partial value. -/
def val (a : Part α) : Behavior :=
  if h : a.Dom then C.code (a.get h) else ⊥

theorem val_of_mem {a : Part α} {v : α} (h : v ∈ a) : C.val a = C.code v := by
  have hd : a.Dom := Part.dom_iff_mem.mpr ⟨v, h⟩
  rw [val, dite_eq_left hd, Part.get_eq_of_mem h hd]

theorem val_of_not_dom {a : Part α} (h : ¬ a.Dom) : C.val a = ⊥ := by
  rw [val, dite_eq_right h]

theorem val_mono {a b : Part α} (h : a ≤ b) : C.val a ≤ C.val b := by
  by_cases ha : a.Dom
  · have hm := Part.get_mem ha
    rw [C.val_of_mem hm, C.val_of_mem (h _ hm)]
  · rw [C.val_of_not_dom ha]
    exact _root_.bot_le

theorem val_lub {a b h : Part α} (hl : IsLUB {a, b} h) : C.val h = C.val a ⊔ C.val b := by
  have ha : a ≤ h := hl.1 (by simp)
  have hb : b ≤ h := hl.1 (by simp)
  by_cases hd : h.Dom
  · have hm := Part.get_mem hd
    by_cases had : a.Dom
    · have hma := Part.get_mem had
      have hv := Part.mem_unique (ha _ hma) hm
      rw [hv] at hma
      rw [C.val_of_mem hm, C.val_of_mem hma]
      have := C.val_mono hb
      rw [C.val_of_mem hm] at this
      exact (sup_eq_left.mpr this).symm
    · by_cases hbd : b.Dom
      · have hmb := Part.get_mem hbd
        have hv := Part.mem_unique (hb _ hmb) hm
        rw [hv] at hmb
        rw [C.val_of_mem hm, C.val_of_mem hmb, C.val_of_not_dom had, bot_sup_eq]
      · exfalso
        have hup : Part.none ∈ upperBounds ({a, b} : Set (Part α)) := by
          rintro x (rfl | rfl)
          · exact fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) had
          · exact fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hbd
        exact Part.notMem_none _ (hl.2 hup _ hm)
  · have hna : ¬ a.Dom := fun hx => hd (Part.dom_iff_mem.mpr ⟨_, ha _ (Part.get_mem hx)⟩)
    have hnb : ¬ b.Dom := fun hx => hd (Part.dom_iff_mem.mpr ⟨_, hb _ (Part.get_mem hx)⟩)
    rw [C.val_of_not_dom hd, C.val_of_not_dom hna, C.val_of_not_dom hnb, bot_sup_eq]

theorem val_le_iff {a b : Part α} : C.val a ≤ C.val b ↔ a ≤ b := by
  refine ⟨fun h => ?_, C.val_mono⟩
  intro v hv
  have hle : app (C.test v) (C.val a) ≤ app (C.test v) (C.val b) := app_mono le_rfl h
  rw [C.val_of_mem hv, C.test_code v v rfl] at hle
  by_cases hb : b.Dom
  · have hm := Part.get_mem hb
    by_cases hvw : v = b.get hb
    · exact hvw ▸ hm
    · rw [C.val_of_mem hm, C.test_ne _ _ hvw] at hle
      exact absurd (le_bot_iff.mp hle) idB_ne_bot
  · rw [C.val_of_not_dom hb, C.test_bot] at hle
    exact absurd (le_bot_iff.mp hle) idB_ne_bot

open Classical in
/-- The semiboolean test for lying above a partial value. -/
def partTest (d : Part α) : Behavior :=
  if h : d.Dom then C.test (d.get h) else app (Algebra.denote .k) idB

theorem partTest_spec (d e : Part α) :
    (d ≤ e → app (C.partTest d) (C.val e) = idB) ∧
      (¬ d ≤ e → app (C.partTest d) (C.val e) = ⊥) := by
  by_cases hd : d.Dom
  · have hm := Part.get_mem hd
    rw [partTest, dite_eq_left hd]
    constructor
    · intro h
      rw [C.val_of_mem (h _ hm)]
      exact C.test_code _ _ rfl
    · intro h
      by_cases he : e.Dom
      · have hme := Part.get_mem he
        rw [C.val_of_mem hme]
        apply C.test_ne
        intro hv
        apply h
        intro w hw
        rw [Part.mem_unique hw hm, hv]
        exact hme
      · rw [C.val_of_not_dom he, C.test_bot]
  · have hle : d ≤ e := fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hd
    rw [partTest, dite_eq_right hd]
    exact ⟨fun _ => k_apply _ _, fun h => absurd hle h⟩

end GroundCode

/-- Booleans, coded by K and F. -/
def boolCode : GroundCode Bool where
  code v := if v then Algebra.denote .k else falseSelector
  test v := if v then stepB (stepB idB idB) ⊥ else stepB (stepB idB ⊥) idB
  test_code := by
    rintro v w rfl
    cases v <;> simp [stepB_apply, id_app, k_apply, falseSelector_apply]
  test_ne := by
    intro v w h
    cases v <;> cases w <;>
      simp_all [stepB_apply, id_app, k_apply, falseSelector_apply]
  test_bot := by
    intro v
    cases v <;> simp [stepB_apply, id_app, bot_apply]

/-! ## Scott-encoded codes -/

def kB : Behavior := Algebra.denote .k

theorem kB_apply (x y : Behavior) : app (app kB x) y = x := k_apply x y

/-- `K (K x)` ignores the two fields of an application node. -/
theorem kkB_apply (x y z : Behavior) : app (app (app kB (app kB x)) y) z = x := by
  rw [kB_apply, kB_apply]

def qS : Behavior := lam4 v3
def qK : Behavior := lam4 v2
def qJ : Behavior := lam4 v1

/-- `\a b f. f a b`. -/
def tup : Behavior := lam3 (v0 ⋆ v2 ⋆ v1)

/-- `\x y s k j a. a x y`. -/
def qApp : Behavior := lam2 (cst kB ⋆ (cst kB ⋆ (cst kB ⋆ (cst tup ⋆ v1 ⋆ v0))))

/-- The Scott encoding of a closed term. -/
def quote : Term → Behavior
  | .s => qS
  | .k => qK
  | .j => qJ
  | .app x y => app (app qApp (quote x)) (quote y)

/-- Case analysis on a code. -/
def caseOf (x s k j a : Behavior) : Behavior := app (app (app (app x s) k) j) a

@[simp] theorem case_s (s k j a : Behavior) : caseOf (quote .s) s k j a = s := by
  simp only [caseOf, quote, qS]; beta

@[simp] theorem case_k (s k j a : Behavior) : caseOf (quote .k) s k j a = k := by
  simp only [caseOf, quote, qK]; beta

@[simp] theorem case_j (s k j a : Behavior) : caseOf (quote .j) s k j a = j := by
  simp only [caseOf, quote, qJ]; beta

@[simp] theorem case_app (x y : Term) (s k j a : Behavior) :
    caseOf (quote (.app x y)) s k j a = app (app a (quote x)) (quote y) := by
  have h : app (app qApp (quote x)) (quote y) =
      app kB (app kB (app kB (app (app tup (quote x)) (quote y)))) := by
    unfold qApp; beta
  have ht : app (app (app tup (quote x)) (quote y)) a = app (app a (quote x)) (quote y) := by
    unfold tup; beta
  simp only [caseOf, quote, h, kB_apply, ht]

@[simp] theorem case_bot (s k j a : Behavior) : caseOf ⊥ s k j a = ⊥ := by
  simp only [caseOf, bot_apply]

/-! ## Depth and finite levels -/

def depth : Term → ℕ
  | .app x y => max (depth x) (depth y) + 1
  | _ => 0

/-- All codes of depth below `n`. -/
def termsBelow : ℕ → List Term
  | 0 => []
  | n + 1 => [.s, .k, .j] ++
      (termsBelow n).flatMap fun x => (termsBelow n).map (Term.app x)

theorem mem_termsBelow {n : ℕ} {t : Term} : t ∈ termsBelow n ↔ depth t < n := by
  induction n generalizing t with
  | zero => simp [termsBelow]
  | succ n ih =>
      cases t with
      | s => simp [termsBelow, depth]
      | k => simp [termsBelow, depth]
      | j => simp [termsBelow, depth]
      | app x y => simp [termsBelow, depth, ih]

/-! ## Strict evaluation -/

/-- `\x c. x (c x) (c x) (c x) (K (K (c x)))` evaluates a code before passing it on. -/
def force : Behavior := lam2
  (v1 ⋆ (v0 ⋆ v1) ⋆ (v0 ⋆ v1) ⋆ (v0 ⋆ v1) ⋆ (cst kB ⋆ (cst kB ⋆ (v0 ⋆ v1))))

theorem force_apply (x c : Behavior) :
    app (app force x) c =
      caseOf x (app c x) (app c x) (app c x) (app kB (app kB (app c x))) := by
  unfold force caseOf; beta

theorem force_bot (c : Behavior) : app (app force ⊥) c = ⊥ := by
  rw [force_apply, case_bot]

theorem force_quote (t : Term) (c : Behavior) :
    app (app force (quote t)) c = app c (quote t) := by
  rw [force_apply]
  cases t with
  | s => simp
  | k => simp
  | j => simp
  | app x y => rw [case_app, kkB_apply]

/-- `\b a. force b (qApp a)`. -/
def strictK : Behavior := lam2 (cst force ⋆ v1 ⋆ (cst qApp ⋆ v0))

/-- `\a b. force a (strictK b)`, the application node, strict in both fields. -/
def strictApp : Behavior := lam2 (cst force ⋆ v1 ⋆ (cst strictK ⋆ v0))

theorem strictApp_apply (a b : Behavior) :
    app (app strictApp a) b = app (app force a) (app strictK b) := by
  unfold strictApp; beta

theorem strictK_apply (b a : Behavior) :
    app (app strictK b) a = app (app force b) (app qApp a) := by
  unfold strictK; beta

theorem strictApp_quote (x y : Term) :
    app (app strictApp (quote x)) (quote y) = quote (.app x y) := by
  rw [strictApp_apply, force_quote, strictK_apply, force_quote]
  rfl

theorem strictApp_bot_left (b : Behavior) : app (app strictApp ⊥) b = ⊥ := by
  rw [strictApp_apply, force_bot]

theorem strictApp_bot_right (x : Term) : app (app strictApp (quote x)) ⊥ = ⊥ := by
  rw [strictApp_apply, force_quote, strictK_apply, force_bot]

/-! ## Equality -/

/-- A boolean, as K or F. -/
def boolB (b : Bool) : Behavior := if b then kB else falseSelector

@[simp] theorem boolB_true (x y : Behavior) : app (app (boolB true) x) y = x := kB_apply x y

@[simp] theorem boolB_false (x y : Behavior) : app (app (boolB false) x) y = y :=
  falseSelector_apply x y

def isS : Behavior := lam1 (v0 ⋆ cst kB ⋆ cst falseSelector ⋆ cst falseSelector
  ⋆ (cst kB ⋆ (cst kB ⋆ cst falseSelector)))
def isK : Behavior := lam1 (v0 ⋆ cst falseSelector ⋆ cst kB ⋆ cst falseSelector
  ⋆ (cst kB ⋆ (cst kB ⋆ cst falseSelector)))
def isJ : Behavior := lam1 (v0 ⋆ cst falseSelector ⋆ cst falseSelector ⋆ cst kB
  ⋆ (cst kB ⋆ (cst kB ⋆ cst falseSelector)))

theorem isS_apply (b : Behavior) : app isS b =
    caseOf b kB falseSelector falseSelector (app kB (app kB falseSelector)) := by
  unfold isS caseOf; beta

theorem isK_apply (b : Behavior) : app isK b =
    caseOf b falseSelector kB falseSelector (app kB (app kB falseSelector)) := by
  unfold isK caseOf; beta

theorem isJ_apply (b : Behavior) : app isJ b =
    caseOf b falseSelector falseSelector kB (app kB (app kB falseSelector)) := by
  unfold isJ caseOf; beta

/-- `\e x y x' y'. e x x' (e y y') F`. -/
def eqNode : Behavior := lam5 (v4 ⋆ v3 ⋆ v1 ⋆ (v4 ⋆ v2 ⋆ v0) ⋆ cst falseSelector)

/-- `\e b x y. b F F F (eqNode e x y)`. -/
def eqApp : Behavior := lam4 (v2 ⋆ cst falseSelector ⋆ cst falseSelector ⋆ cst falseSelector
  ⋆ (cst eqNode ⋆ v3 ⋆ v1 ⋆ v0))

/-- `\e a b. a (isS b) (isK b) (isJ b) (eqApp e b)`. -/
def eqStep : Behavior := lam3
  (v1 ⋆ (cst isS ⋆ v0) ⋆ (cst isK ⋆ v0) ⋆ (cst isJ ⋆ v0) ⋆ (cst eqApp ⋆ v2 ⋆ v0))

/-- Boolean equality of codes. -/
def beqC : Behavior := fixed eqStep

theorem beqC_unfold (a b : Behavior) :
    app (app beqC a) b =
      caseOf a (app isS b) (app isK b) (app isJ b) (app (app eqApp beqC) b) := by
  have h : beqC = app eqStep beqC := fixed_unfold _
  conv_lhs => rw [h]
  unfold eqStep caseOf; beta

theorem eqApp_apply (e b x y : Behavior) :
    app (app (app (app eqApp e) b) x) y =
      caseOf b falseSelector falseSelector falseSelector (app (app (app eqNode e) x) y) := by
  unfold eqApp caseOf; beta

theorem eqNode_apply (e x y x' y' : Behavior) :
    app (app (app (app (app eqNode e) x) y) x') y' =
      app (app (app (app e x) x') (app (app e y) y')) falseSelector := by
  unfold eqNode; beta

theorem beq_quote (a b : Term) :
    app (app beqC (quote a)) (quote b) = boolB (decide (a = b)) := by
  induction a generalizing b with
  | s => rw [beqC_unfold, case_s, isS_apply]; cases b <;> simp [kkB_apply, boolB]
  | k => rw [beqC_unfold, case_k, isK_apply]; cases b <;> simp [kkB_apply, boolB]
  | j => rw [beqC_unfold, case_j, isJ_apply]; cases b <;> simp [kkB_apply, boolB]
  | app x y ihx ihy =>
      rw [beqC_unfold, case_app, eqApp_apply]
      cases b with
      | s => simp [boolB]
      | k => simp [boolB]
      | j => simp [boolB]
      | app x' y' =>
          rw [case_app, eqNode_apply, ihx, ihy]
          by_cases hx : x = x'
          · by_cases hy : y = y'
            · simp [hx, hy, boolB, kB_apply]
            · simp [hx, hy, boolB, kB_apply]
          · simp [hx, boolB, falseSelector_apply]

theorem beq_bot (a : Term) : app (app beqC (quote a)) ⊥ = ⊥ := by
  rw [beqC_unfold]
  cases a with
  | s => rw [case_s, isS_apply, case_bot]
  | k => rw [case_k, isK_apply, case_bot]
  | j => rw [case_j, isJ_apply, case_bot]
  | app x y => rw [case_app, eqApp_apply, case_bot]

/-- Equality of codes, as a semiboolean. -/
def eqC : Behavior := lam2 (cst beqC ⋆ v1 ⋆ v0 ⋆ cst idB ⋆ cst ⊥)

theorem eqC_apply (a b : Behavior) :
    app (app eqC a) b = app (app (app (app beqC a) b) idB) ⊥ := by
  unfold eqC; beta

theorem eq_quote (a b : Term) :
    app (app eqC (quote a)) (quote b) = if a = b then idB else ⊥ := by
  rw [eqC_apply, beq_quote]
  by_cases h : a = b <;> simp [h]

theorem eq_bot (a : Term) : app (app eqC (quote a)) ⊥ = ⊥ := by
  rw [eqC_apply, beq_bot, bot_apply, bot_apply]

/-- Closed terms as a flat ground type. -/
def termCode : GroundCode Term where
  code := quote
  test v := app eqC (quote v)
  test_code := by
    rintro v w rfl
    simp [eq_quote]
  test_ne := by
    intro v w h
    simp [eq_quote, h]
  test_bot := eq_bot

theorem termCode_none : termCode.val Part.none = ⊥ := termCode.val_of_not_dom (by simp)

theorem termCode_some (t : Term) : termCode.val (Part.some t) = quote t :=
  termCode.val_of_mem (Part.mem_some t)

/-- Reduces a statement about partial codes to BOT and codes. -/
theorem part_cases {α : Type} (d : Part α) : d = Part.none ∨ ∃ m, d = Part.some m := by
  by_cases hd : d.Dom
  · exact Or.inr ⟨d.get hd, Part.eq_some_iff.mpr (Part.get_mem hd)⟩
  · exact Or.inl (Part.eq_none_iff'.mpr hd)

/-! ## The flat retract -/

/-- `\r x y. strictApp (r x) (r y)`. -/
def flatNode : Behavior := lam3 (cst strictApp ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0))

/-- `\r c. c S K J (flatNode r)`. -/
def flatStep : Behavior := lam2 (v0 ⋆ cst qS ⋆ cst qK ⋆ cst qJ ⋆ (cst flatNode ⋆ v1))

/-- The recursive retract onto the flat codes. -/
def flatCode : Behavior := fixed flatStep

theorem flatStep_apply (r c : Behavior) :
    app (app flatStep r) c = caseOf c qS qK qJ (app flatNode r) := by
  unfold flatStep caseOf; beta

theorem flatNode_apply (r x y : Behavior) :
    app (app (app flatNode r) x) y = app (app strictApp (app r x)) (app r y) := by
  unfold flatNode; beta

/-- The partial identity on codes of depth below `k`. -/
theorem unfold_flat (k : ℕ) (t : Term) :
    app (unfold flatStep k) (quote t) = if depth t < k then quote t else ⊥ := by
  induction k generalizing t with
  | zero =>
      change app ⊥ _ = _
      simp [bot_apply]
  | succ k ih =>
      change app (app flatStep (unfold flatStep k)) _ = _
      rw [flatStep_apply]
      cases t with
      | s => simp [depth]; rfl
      | k => simp [depth]; rfl
      | j => simp [depth]; rfl
      | app x y =>
          rw [case_app, flatNode_apply, ih, ih]
          by_cases hx : depth x < k
          · by_cases hy : depth y < k
            · simp [depth, hx, hy, strictApp_quote]
            · simp [depth, hx, hy, strictApp_bot_right]
          · simp [depth, hx, strictApp_bot_left]

theorem unfold_flat_bot (k : ℕ) : app (unfold flatStep k) ⊥ = ⊥ := by
  cases k with
  | zero => exact bot_apply _
  | succ k =>
      change app (app flatStep _) ⊥ = ⊥
      rw [flatStep_apply, case_bot]

theorem flatCode_quote (t : Term) : app flatCode (quote t) = quote t := by
  induction t with
  | s => rw [flatCode, fixed_unfold, flatStep_apply, case_s]; rfl
  | k => rw [flatCode, fixed_unfold, flatStep_apply, case_k]; rfl
  | j => rw [flatCode, fixed_unfold, flatStep_apply, case_j]; rfl
  | app x y ihx ihy =>
      rw [flatCode, fixed_unfold, flatStep_apply, case_app, flatNode_apply, ← flatCode, ihx, ihy,
        strictApp_quote]

theorem flatCode_bot : app flatCode ⊥ = ⊥ := by
  rw [flatCode, fixed_unfold, flatStep_apply, case_bot]

/-! ## Observing a fixed point in argument position -/

theorem app_fixed_le_iff (G f z : Behavior) :
    app G (fixed f) ≤ z ↔ ∀ n, app G (unfold f n) ≤ z := by
  constructor
  · intro h n
    exact (app_mono le_rfl (unfold_le_fixed f n)).trans h
  · induction G using Quotient.inductionOn with | h G
    induction f using Quotient.inductionOn with | h f
    induction z using Quotient.inductionOn with | h z
    change (∀ n, app (ofCode G) (unfold (ofCode f) n) ≤ ofCode z) →
      Less (.app G (.fixed f)) z
    intro h c hc
    have hc' : Converges ((c.compose (.appRight G .hole)).fill (.fixed f)) := by
      simpa only [Context.fill_compose, Context.fill] using hc
    obtain ⟨n, hn⟩ := (fixed_context_iff f (c.compose (.appRight G .hole))).mp hc'
    have hnz : Less (.app G (.iterate f n)) z := by
      simpa only [unfold_ofCode, app_ofCode, ofCode_le] using h n
    apply hnz c
    simpa only [Context.fill_compose, Context.fill] using hn

/-! ## Enumerating every code -/

/-- `\f x y. f (qApp x y)`. -/
def eachLeaf : Behavior := lam3 (v2 ⋆ (cst qApp ⋆ v1 ⋆ v0))

/-- `\r f x. r (eachLeaf f x)`. -/
def eachNode : Behavior := lam3 (v2 ⋆ (cst eachLeaf ⋆ v1 ⋆ v0))

/-- `\r f. f S | f K | f J | r (eachNode r f)`. -/
def eachStep : Behavior := lam2
  (.const .j ⋆ (v0 ⋆ cst qS) ⋆ (.const .j ⋆ (v0 ⋆ cst qK) ⋆ (.const .j ⋆ (v0 ⋆ cst qJ)
    ⋆ (v1 ⋆ (cst eachNode ⋆ v1 ⋆ v0)))))

/-- `each f` joins `f c` over every code `c`. -/
def each : Behavior := fixed eachStep

/-- The join of `f c` over a finite list of codes. -/
def joinOver (l : List Term) (f : Behavior) : Behavior :=
  l.foldr (fun c acc => app f (quote c) ⊔ acc) ⊥

theorem joinOver_append (l m : List Term) (f : Behavior) :
    joinOver (l ++ m) f = joinOver l f ⊔ joinOver m f := by
  induction l with
  | nil => simp [joinOver]
  | cons c l ih =>
      simp only [List.cons_append, joinOver, List.foldr_cons] at ih ⊢
      rw [ih, sup_assoc]

theorem eachStep_apply (r f : Behavior) :
    app (app eachStep r) f =
      app f qS ⊔ (app f qK ⊔ (app f qJ ⊔ app r (app (app eachNode r) f))) := by
  unfold eachStep
  simp only [lam2_apply, Algebra.eval, eval_cst]
  change app (app (Algebra.denote .j) _) (app (app (Algebra.denote .j) _)
    (app (app (Algebra.denote .j) _) _)) = _
  simp only [j_apply]
  rfl

theorem eachNode_apply (r f x : Behavior) :
    app (app (app eachNode r) f) x = app r (app (app eachLeaf f) x) := by
  unfold eachNode; beta

theorem eachLeaf_apply (f x y : Behavior) :
    app (app (app eachLeaf f) x) y = app f (app (app qApp x) y) := by
  unfold eachLeaf; beta

theorem joinOver_leaf (l : List Term) (f : Behavior) (c : Term) :
    joinOver l (app (app eachLeaf f) (quote c)) = joinOver (l.map (Term.app c)) f := by
  induction l with
  | nil => rfl
  | cons y l ih =>
      simp only [joinOver, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih, eachLeaf_apply]
      rfl

theorem joinOver_node (r f : Behavior) (B : List Term) (hr : ∀ g, app r g = joinOver B g)
    (l : List Term) :
    joinOver l (app (app eachNode r) f) = joinOver (l.flatMap fun x => B.map (Term.app x)) f := by
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [List.flatMap_cons, joinOver_append, ← ih, ← joinOver_leaf, ← hr, ← eachNode_apply]
      rfl

/-- The `n`th unfolding of `each` joins over the codes of depth below `n`. -/
theorem unfold_each (n : ℕ) (f : Behavior) :
    app (unfold eachStep n) f = joinOver (termsBelow n) f := by
  induction n generalizing f with
  | zero => exact bot_apply f
  | succ n ih =>
      change app (app eachStep (unfold eachStep n)) f = _
      rw [eachStep_apply, ih, termsBelow, joinOver_append]
      rw [joinOver_node _ f _ ih]
      simp [joinOver, quote, sup_assoc]

theorem joinOver_le {l : List Term} {f z : Behavior} :
    joinOver l f ≤ z ↔ ∀ c ∈ l, app f (quote c) ≤ z := by
  induction l with
  | nil => simp [joinOver]
  | cons c l ih =>
      simp only [joinOver, List.foldr_cons, sup_le_iff, List.mem_cons, forall_eq_or_imp] at ih ⊢
      rw [ih]

/-- `each f` is the least upper bound of `f c` over all codes. -/
theorem each_le {f z : Behavior} : app each f ≤ z ↔ ∀ c, app f (quote c) ≤ z := by
  have hbox (r : Behavior) : app (box f) r = app r f := box_apply _ _
  have h := app_fixed_le_iff (box f) eachStep z
  simp only [hbox, unfold_each, joinOver_le] at h
  refine h.trans ⟨fun hall c => hall (depth c + 1) c (mem_termsBelow.mpr (Nat.lt_succ_self _)),
    fun hall _ c _ => hall c⟩

theorem le_each (f : Behavior) (c : Term) : app f (quote c) ≤ app each f :=
  each_le.mp le_rfl c

end Hstar.PlotkinFlat
