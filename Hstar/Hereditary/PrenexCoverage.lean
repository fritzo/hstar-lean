module

public import Hstar.Hereditary.PrenexClosure
public import Hstar.Archive.HereditaryRepair
import Hstar.CallbackObservations
import Hstar.Hereditary.Closure

/-!
# Typed readback and output coverage for prenex casts

The tagged assignment that attains a prenex cast is a composite: Scott
tags after the one-atom ranked pair. So on a finite source the prenex cast
is the tag action applied to the one-atom cast of the erased type, which
`raw_finite_eq_repair` reads back as a typed eta-long form. Retagging that
form at the original atoms replaces each head whose result atom differs
from the expected atom by TOP. The retagged term is typed at the prenex
type and denotes the prenex cast exactly. Coverage of all outputs follows
by finite approximation through the whole observation.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open Tagged

variable {n : Nat}

/-! ## Erasure of atoms -/

def eraseType {α : Type} : ProbeType α → TypeCode
  | .atom _ => .atom ()
  | .arrow a b => .arrow (eraseType a) (eraseType b)

theorem typeSize_eraseType {α : Type} (t : ProbeType α) :
    Forwarding.typeSize (eraseType t) = Tagged.typeSize t := by
  induction t with
  | atom => rfl
  | arrow a b ha hb => simp only [eraseType, Forwarding.typeSize, Tagged.typeSize, ha, hb]

theorem probePair_const_erase {α : Type} (q : PairData) (t : ProbeType α) :
    probePair (fun _ => q) t = probePair (fun _ => q) (eraseType t) := by
  induction t with
  | atom => rfl
  | arrow a b ha hb =>
    change arrowPair (probePair _ a) (probePair _ b) = arrowPair (probePair _ _) (probePair _ _)
    rw [ha, hb]

theorem eraseType_eq_atom {α : Type} {t : ProbeType α} (h : eraseType t = .atom ()) :
    ∃ i, t = .atom i := by
  cases t with
  | atom i => exact ⟨i, rfl⟩
  | arrow => cases h

theorem eraseType_eq_arrow {α : Type} {t : ProbeType α} {a b : TypeCode}
    (h : eraseType t = .arrow a b) :
    ∃ a' b', t = .arrow a' b' ∧ eraseType a' = a ∧ eraseType b' = b := by
  cases t with
  | atom => cases h
  | arrow a' b' =>
    simp only [eraseType, ProbeType.arrow.injEq] at h
    exact ⟨a', b', rfl, h.1, h.2⟩

/-! ## The tag action -/

/-- Atom `i` is retracted by `proj i` and sectioned by `inj i`. -/
def tagPair (i : Fin n) : PairData := (proj i, Algebra.denote (injTerm i))

def tagUp (t : ProbeType (Fin n)) (x : Behavior) : Behavior := app (probePair tagPair t).1 x

def tagDown (t : ProbeType (Fin n)) (x : Behavior) : Behavior := app (probePair tagPair t).2 x

theorem tagUp_arrow (a b : ProbeType (Fin n)) (f x : Behavior) :
    app (tagUp (.arrow a b) f) x = tagUp b (app f (tagDown a x)) :=
  probe_retract_at _ a b f x

theorem tagDown_arrow (a b : ProbeType (Fin n)) (f x : Behavior) :
    app (tagDown (.arrow a b) f) x = tagDown b (app f (tagUp a x)) :=
  probe_section_at _ a b f x

theorem tagUp_bot (t : ProbeType (Fin n)) : tagUp t ⊥ = ⊥ := by
  induction t with
  | atom i => exact (proj_apply i ⊥).trans (applyList_bot _)
  | arrow a b _ hb =>
    apply le_antisymm ?_ _root_.bot_le
    apply le_of_app_le
    intro x
    rw [tagUp_arrow, bot_apply, hb, bot_apply]

theorem tagUp_top (t : ProbeType (Fin n)) : tagUp t TOP = TOP := by
  induction t with
  | atom i => exact proj_top i
  | arrow a b _ hb =>
    apply _root_.le_top.antisymm
    apply le_of_app_le
    intro x
    rw [tagUp_arrow, top_apply, top_apply, hb]

theorem tagUp_sup (t : ProbeType (Fin n)) (x y : Behavior) :
    tagUp t (x ⊔ y) = tagUp t x ⊔ tagUp t y := by
  induction t generalizing x y with
  | atom i => exact proj_sup i x y
  | arrow a b _ hb =>
    apply ext
    intro z
    rw [sup_app, tagUp_arrow, tagUp_arrow, tagUp_arrow, sup_app, hb]

theorem finiteAssign_eq (t : ProbeType (Fin n)) (b : Bohm 0) :
    finiteAssign t b = fun i => composePair (tagPair i)
      (Forwarding.retract (p := Tagged.finiteLayout t b) b.weight,
        Forwarding.sectionMap (p := Tagged.finiteLayout t b) b.weight) := rfl

/-- On a finite source the prenex cast is the tag action after the
one-atom cast of the erased type. -/
theorem prenexRaw_finite_eq_tagUp (t : ProbeType (Fin n)) (b : Bohm 0) :
    app (prenexRaw t) (b.denote Fin.elim0) =
      tagUp t (app (raw (eraseType t)) (b.denote Fin.elim0)) := by
  rw [prenexRaw_finite_eq_probe, finiteAssign_eq, probePair_comp, probePair_const_erase,
    raw_finite_eq_probe]
  have hl : Hereditary.finiteLayout (eraseType t) b = Tagged.finiteLayout t b := by
    simp only [Hereditary.finiteLayout, Tagged.finiteLayout, typeSize_eraseType]
  rw [hl]
  exact Observation.Behavior.comp_apply _ _ _

/-! ## Retagging typed long forms -/

mutual

/-- Retag a one-atom long form at a multi-atom type. A head whose result
atom differs from the expected atom becomes TOP. -/
def retagForm : {m : Nat} → (Fin m → ProbeType (Fin n)) → ProbeType (Fin n) →
    LambdaKappa m → LambdaKappa m
  | _, _, _, .bot => .bot
  | _, _, _, .top => .top
  | _, Γ, a, .join x y => .join (retagForm Γ a x) (retagForm Γ a y)
  | _, Γ, .arrow a b, .lam e => .lam (retagForm (Fin.cases a Γ) b e)
  | _, _, .atom _, .lam _ => .top
  | _, Γ, .arrow _ b, .kon e => .kon (retagForm Γ b e)
  | _, _, .atom _, .kon _ => .top
  | _, Γ, .atom i, .var v => if Γ v = .atom i then .var v else .top
  | _, _, .arrow _ _, .var _ => .top
  | _, Γ, .atom i, .app f x =>
    match retagHead Γ f with
    | some (h, .arrow a (.atom j)) => if j = i then .app h (retagForm Γ a x) else .top
    | _ => .top
  | _, _, .arrow _ _, .app _ _ => .top

/-- Retag a variable spine, returning its remaining multi-atom type. -/
def retagHead : {m : Nat} → (Fin m → ProbeType (Fin n)) → LambdaKappa m →
    Option (LambdaKappa m × ProbeType (Fin n))
  | _, Γ, .var v => some (.var v, Γ v)
  | _, Γ, .app f x =>
    match retagHead Γ f with
    | some (h, .arrow a b) => some (.app h (retagForm Γ a x), b)
    | _ => none
  | _, _, .bot => none
  | _, _, .top => none
  | _, _, .join _ _ => none
  | _, _, .lam _ => none
  | _, _, .kon _ => none

end

mutual

theorem retagForm_typed {m : Nat} (Γ : Fin m → ProbeType (Fin n)) (a : ProbeType (Fin n))
    (e : LambdaKappa m) : (retagForm Γ a e).HasType Γ a :=
  match e, a with
  | .bot, a => by rw [retagForm]; exact .bot Γ a
  | .top, a => by rw [retagForm]; exact .top Γ a
  | .join x y, a => by
    rw [retagForm]; exact .join (retagForm_typed Γ a x) (retagForm_typed Γ a y)
  | .lam e, .arrow a b => by rw [retagForm]; exact .lam (retagForm_typed (Fin.cases a Γ) b e)
  | .lam _, .atom i => by rw [retagForm]; exact .top Γ _
  | .kon e, .arrow a b => by rw [retagForm]; exact .kon (retagForm_typed Γ b e)
  | .kon _, .atom i => by rw [retagForm]; exact .top Γ _
  | .var v, .atom i => by
    rw [retagForm]
    split
    · rename_i h; exact h ▸ .var Γ v
    · exact .top Γ _
  | .var _, .arrow a b => by rw [retagForm]; exact .top Γ _
  | .app f x, .atom i => by
    rw [retagForm]
    split
    · rename_i h a j hh
      split
      · rename_i hji
        subst hji
        exact .app (retagHead_typed Γ f h _ hh) (retagForm_typed Γ a x)
      · exact .top Γ _
    · exact .top Γ _
  | .app _ _, .arrow a b => by rw [retagForm]; exact .top Γ _

theorem retagHead_typed {m : Nat} (Γ : Fin m → ProbeType (Fin n)) (e : LambdaKappa m)
    (h : LambdaKappa m) (c : ProbeType (Fin n)) (he : retagHead Γ e = some (h, c)) :
    h.HasType Γ c :=
  match e with
  | .var v => by
    rw [retagHead] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact .var Γ v
  | .app f x => by
    rw [retagHead] at he
    split at he
    · rename_i h' a b hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact .app (retagHead_typed Γ f h' _ hh) (retagForm_typed Γ a x)
    · cases he
  | .bot => by rw [retagHead] at he; cases he
  | .top => by rw [retagHead] at he; cases he
  | .join _ _ => by rw [retagHead] at he; cases he
  | .lam _ => by rw [retagHead] at he; cases he
  | .kon _ => by rw [retagHead] at he; cases he

end

/-- At an atom, a variable spine is kept exactly when its result atom matches. -/
theorem retagForm_head {m : Nat} (Γ : Fin m → ProbeType (Fin n)) (i : Fin n)
    (e : LambdaKappa m) (h : LambdaKappa m) (j : Fin n)
    (he : retagHead Γ e = some (h, .atom j)) :
    retagForm Γ (.atom i) e = if j = i then h else .top := by
  cases e with
  | var v =>
    rw [retagHead] at he
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (Option.some.inj he)
    rw [retagForm, hv]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  | app f x =>
    rw [retagHead] at he
    split at he
    · rename_i h' a b hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rw [retagForm, hh]
    · cases he
  | bot => rw [retagHead] at he; cases he
  | top => rw [retagHead] at he; cases he
  | join => rw [retagHead] at he; cases he
  | lam => rw [retagHead] at he; cases he
  | kon => rw [retagHead] at he; cases he

/-! ## Denotation of retagged long forms -/

private theorem tagDown_cases {m : Nat} (Γ : Fin m → ProbeType (Fin n)) (env : Fin m → Behavior)
    (a : ProbeType (Fin n)) (x : Behavior) :
    (Fin.cases (tagDown a x) (fun v => tagDown (Γ v) (env v)) : Fin (m + 1) → Behavior) =
      fun v => tagDown ((Fin.cases a Γ : Fin (m + 1) → ProbeType (Fin n)) v)
        ((Fin.cases x env : Fin (m + 1) → Behavior) v) := by
  funext v
  exact Fin.cases rfl (fun _ => rfl) v

mutual

theorem LongForm.retag_denote {m : Nat} {Γe : Fin m → TypeCode} {e : LambdaKappa m}
    {a : TypeCode} (hl : LongForm Γe e a) (Γ : Fin m → ProbeType (Fin n))
    (hΓ : ∀ v, Γe v = eraseType (Γ v)) (a' : ProbeType (Fin n)) (ha : a = eraseType a')
    (env : Fin m → Behavior) :
    tagUp a' (e.denote (fun v => tagDown (Γ v) (env v))) = (retagForm Γ a' e).denote env :=
  match hl with
  | .head hh => by
    obtain ⟨i, rfl⟩ := eraseType_eq_atom ha.symm
    obtain ⟨h, c, hr, hc, hd⟩ := hh.retag_denote Γ hΓ env
    obtain ⟨j, rfl⟩ := eraseType_eq_atom hc
    rw [retagForm_head Γ i _ h j hr, hd]
    change app (proj i) (inj j (h.denote env)) = _
    rw [proj_inj]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
    · simp only [hji, ↓reduceIte]
      exact denote_top.symm
  | .bot _ _ => by
    rw [retagForm]
    change tagUp a' (Algebra.denote .bottom) = Algebra.denote .bottom
    rw [denote_bottom]
    exact tagUp_bot a'
  | .top _ _ => by
    rw [retagForm]
    change tagUp a' (Algebra.denote .top) = Algebra.denote .top
    rw [denote_top]
    exact tagUp_top a'
  | .join hx hy => by
    rw [retagForm, LambdaKappa.denote_join, LambdaKappa.denote_join, tagUp_sup,
      hx.retag_denote Γ hΓ a' ha env, hy.retag_denote Γ hΓ a' ha env]
  | @LongForm.lam _ _ body u v hb => by
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow ha.symm
    rw [retagForm]
    apply ext
    intro x
    rw [tagUp_arrow, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, tagDown_cases]
    exact hb.retag_denote (Fin.cases u' Γ)
      (fun w => Fin.cases hu.symm (fun w => hΓ w) w) v' hv.symm (Fin.cases x env)
  | @LongForm.kon _ _ body u v hb => by
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow ha.symm
    rw [retagForm]
    apply ext
    intro x
    rw [tagUp_arrow, LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact hb.retag_denote Γ hΓ v' hv.symm env

theorem LongHead.retag_denote {m : Nat} {Γe : Fin m → TypeCode} {e : LambdaKappa m}
    {c : TypeCode} (hl : LongHead Γe e c) (Γ : Fin m → ProbeType (Fin n))
    (hΓ : ∀ v, Γe v = eraseType (Γ v)) (env : Fin m → Behavior) :
    ∃ h c', retagHead Γ e = some (h, c') ∧ eraseType c' = c ∧
      e.denote (fun v => tagDown (Γ v) (env v)) = tagDown c' (h.denote env) :=
  match hl with
  | .var _ v => ⟨.var v, Γ v, by rw [retagHead], (hΓ v).symm, rfl⟩
  | @LongHead.app _ _ f x u v hf hx => by
    obtain ⟨h, c', hr, hc, hd⟩ := hf.retag_denote Γ hΓ env
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow hc
    refine ⟨.app h (retagForm Γ u' x), v', by rw [retagHead, hr], hv, ?_⟩
    change app (f.denote _) (x.denote _) = tagDown v' (app (h.denote env) ((retagForm Γ u' x).denote env))
    rw [hd, tagDown_arrow, hx.retag_denote Γ hΓ u' hu.symm env]

end

/-! ## Readback and coverage -/

/-- Finite typed readback for a prenex cast. -/
def prenexRepair (t : ProbeType (Fin n)) (b : Bohm 0) : LambdaKappa 0 :=
  retagForm Fin.elim0 t (repair (eraseType t) b)

theorem prenexRepair_typed (t : ProbeType (Fin n)) (b : Bohm 0) :
    (prenexRepair t b).HasType Fin.elim0 t :=
  retagForm_typed _ _ _

/-- The finite prenex cast is exactly the denotation of the retagged repair. -/
theorem prenexRaw_finite_eq_repair (t : ProbeType (Fin n)) (b : Bohm 0) :
    app (prenexRaw t) (b.denote Fin.elim0) = (prenexRepair t b).denote Fin.elim0 := by
  rw [prenexRaw_finite_eq_tagUp, raw_finite_eq_repair]
  have h := (repair_longForm (eraseType t) b).retag_denote (Fin.elim0 : Fin 0 → ProbeType (Fin n))
    (fun v => Fin.elim0 v) t rfl Fin.elim0
  have he : (fun v : Fin 0 => tagDown ((Fin.elim0 : Fin 0 → ProbeType (Fin n)) v)
      ((Fin.elim0 : Fin 0 → Behavior) v)) = Fin.elim0 := funext (fun v => Fin.elim0 v)
  rwa [he] at h

/-- Every finite program-context observation of `f` is retained by one
finite term of type `a` below `f`. -/
def PrenexTypedCover (a : ProbeType (Fin n)) (f : Behavior) : Prop :=
  ∀ c : Observation.Context, c.act f ≠ ⊥ → ∃ t : LambdaKappa 0,
    t.HasType Fin.elim0 a ∧ t.denote Fin.elim0 ≤ f ∧ c.act (t.denote Fin.elim0) ≠ ⊥

private theorem act_prenexRaw (a : ProbeType (Fin n)) (c : Observation.Context) (x : Behavior) :
    (c.compose (.appRight (.ofTerm (prenexRawTerm a)) .hole)).act x =
      c.act (app (prenexRaw a) x) := by
  rw [Observation.Context.act_compose]
  change c.act (app (ofCode (.ofTerm (prenexRawTerm a))) x) = _
  rw [← denote_eq, prenexRaw_def]

theorem prenexRaw_fixes_of_typedCover {a : ProbeType (Fin n)} {f : Behavior}
    (hf : PrenexTypedCover a f) : app (prenexRaw a) f = f := by
  apply le_antisymm ?_ (prenexRaw_extensive a f)
  apply le_of_context_ne_bot
  intro c hc
  let d : Observation.Context := c.compose (.appRight (.ofTerm (prenexRawTerm a)) .hole)
  have hn : d.act f ≠ ⊥ := by rwa [act_prenexRaw]
  obtain ⟨t, ht, htf, hobs⟩ := hf d hn
  rw [act_prenexRaw, prenexRaw_fixes_typed ht] at hobs
  intro hz
  exact hobs (((c.act_mono htf).trans_eq hz).antisymm _root_.bot_le)

/-- T3.4, coverage half: every output of a prenex cast is covered by
finite terms of its type below it. -/
theorem prenexTypedOutputCover (a : ProbeType (Fin n)) (f : Behavior) :
    PrenexTypedCover a (app (prenexRaw a) f) := by
  intro c hc
  let d : Observation.Context := c.compose (.appRight (.ofTerm (prenexRawTerm a)) .hole)
  obtain ⟨b, hb, ho⟩ := d.bohm_ne_bot (show d.act f ≠ ⊥ by rwa [act_prenexRaw])
  rw [act_prenexRaw, prenexRaw_finite_eq_repair] at ho
  refine ⟨prenexRepair a b, prenexRepair_typed a b, ?_, ho⟩
  rw [← prenexRaw_finite_eq_repair]
  exact app_mono le_rfl hb

/-- The fixed points of a prenex cast are exactly the behaviors covered by
finite typed terms below them. -/
theorem prenexRaw_fixed_iff_typedCover (a : ProbeType (Fin n)) (f : Behavior) :
    app (prenexRaw a) f = f ↔ PrenexTypedCover a f :=
  ⟨fun hf => hf ▸ prenexTypedOutputCover a f, prenexRaw_fixes_of_typedCover⟩

end Hstar.Hereditary
