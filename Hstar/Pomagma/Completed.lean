module

public import Hstar.Oracle.NormalForm
public import Hstar.Oracle.SemisetCheck
public import Hstar.Pomagma.GenericTypes
import Hstar.Oracle.SemisetLimit

/-! # Source predicates and semiset operations on the completed observation order

Variables range over arbitrary unions of observation profiles. Only embedded
pure behaviors have spellings. The type generator predicates allow completed
payloads, while the two syntax families retain their finite witnesses.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion (embed app)
open GenericTypes (IsGenHandler IsNullaryPolyGen IsPolyGen)

/-- A closed spelling may use the comparison oracle. -/
def Closed (x : Completion) : Prop := ∃ t : OTerm, Semiset.sem t = x

def SKJDefinable (x : Completion) : Prop := ∃ b, embed b = x

theorem closed_embed (b : Behavior) : Closed (embed b) :=
  ⟨.const b, OTerm.osem_const b⟩

theorem closed_of_skjDefinable {x : Completion} (h : SKJDefinable x) : Closed x := by
  obtain ⟨b, rfl⟩ := h
  exact closed_embed b

theorem skjDefinable_embed (b : Behavior) : SKJDefinable (embed b) := ⟨b, rfl⟩

theorem skjDefinable_app {f x : Completion} (hf : SKJDefinable f) (hx : SKJDefinable x) :
    SKJDefinable (app f x) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hx
  exact ⟨Behavior.app a b, (Completion.app_embed a b).symm⟩

theorem skjDefinable_sup {x y : Completion} (hx : SKJDefinable x) (hy : SKJDefinable y) :
    SKJDefinable (x ⊔ y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a ⊔ b, Completion.embed_sup a b⟩

theorem closed_app {f x : Completion} (hf : Closed f) (hx : Closed x) : Closed (app f x) := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hx
  exact ⟨.app u v, Semiset.sem_app u v⟩

def ofPure (p : Behavior → Prop) (x : Completion) : Prop := ∃ b, p b ∧ embed b = x

def isHandler := ofPure IsGenHandler
def isPolynomial := ofPure IsPolyGen
def isNullaryPolynomial := ofPure IsNullaryPolyGen

def additive (f : Completion) : Prop := ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y

def reflectsTop (f : Completion) : Prop :=
  ∀ x, app f x = Top.top → x = Top.top

def isClosure (x : Completion) : Prop := app (embed (Algebra.denote .closure)) x = x

def finiteClosure (c : Completion) : Prop :=
  isClosure c ∧ (Set.range (app c)).Finite

def aComm (t : Completion) : Prop :=
  ∀ f : Completion,
    app t (app (embed Behavior.aConstructor) f) =
      app (embed Behavior.aConstructor)
        (app (app (embed (Algebra.denote .b)) (app (embed (Algebra.denote .b)) t)) f)

def preservesClosures (f : Completion) : Prop := ∀ x, isClosure x → isClosure (app f x)

def inst (g r s : Completion) : Completion := app (app g r) s

def arrow := inst (embed (Algebra.denote .typeArrow))

/-- The structural variance rules, with arbitrary completed arguments. -/
inductive Variance : Bool → Completion → Prop
  | ret {g} (h : ∀ r s, inst g r s = r) : Variance true g
  | sec {g} (h : ∀ r s, inst g r s = s) : Variance false g
  | const (pol : Bool) {g c} (hc : isClosure c) (h : ∀ r s, inst g r s = c) : Variance pol g
  | arrowOf (pol : Bool) {a b g} : Variance (!pol) a → Variance pol b →
      (∀ r s, inst g r s = arrow (inst a r s) (inst b r s)) → Variance pol g

/-- Positive payloads must also be strict and preserve binary joins. -/
inductive CastGen : Completion → Prop
  | ret {g} (h : ∀ r s, inst g r s = r) : CastGen g
  | const {g c} (hc : isClosure c) (hj : additive c) (hb : app c ⊥ = ⊥)
      (h : ∀ r s, inst g r s = c) : CastGen g
  | arrowOf {a b g} : Variance false a → CastGen b →
      (∀ r s, inst g r s = arrow (inst a r s) (inst b r s)) → CastGen g

/-- The set of spellings is empty outside the pure fragment. -/
def quote (x : Completion) : Completion :=
  Semiset.pack {t | embed (Algebra.denote t) = x}

theorem quote_embed (b : Behavior) : quote (embed b) = Semiset.name b := by
  unfold quote Semiset.name
  congr 1
  ext t
  exact Completion.embedding.injective.eq_iff

def evaluator : Completion := embed (Behavior.box Quoting.EVAL)

open ClosedLambda in
def qquoteInner : Behavior :=
  lam1 (cst (Algebra.denote .box) ⋆
    (cst Quoting.QAPP ⋆ cst (PlotkinFlat.quote .box) ⋆ (cst Quoting.QQUOTE ⋆ v0)))

def qquote : Completion := embed (Behavior.box qquoteInner)

def code : Completion := Semiset.sem Semiset.checked

open ClosedLambda in
def binaryBody : Behavior := lam3 (v1 ⋆ (cst (Algebra.denote .b) ⋆ v0 ⋆ v2))

/-- Curry the operation consuming one tree from each packed argument. -/
def binary (op : OTerm) : Completion := Semiset.sem (.app (.const binaryBody) op)

def qapp := binary Semiset.applyRow

theorem binary_apply (op x y : OTerm) :
    app (app (binary op) (Semiset.sem x)) (Semiset.sem y) =
      Semiset.sem (Semiset.binary op x y) := by
  rw [binary, ← Semiset.sem_app, ← Semiset.sem_app]
  apply OTerm.osem_eq_of_forall_interp
  intro o
  simp only [Semiset.binary, OTerm.compTerm, OTerm.interp, binaryBody,
    ClosedLambda.lam3_apply, Algebra.eval, ClosedLambda.eval_cst]
  rfl

open ClosedLambda in
private theorem represented (b : Behavior) :
    Semiset.sem (Semiset.seed (termOf b)) = Semiset.name b := by
  rw [Semiset.seed_spec, denote_termOf]

theorem closed_quote {x : Completion} (h : SKJDefinable x) : Closed (quote x) := by
  obtain ⟨b, rfl⟩ := h
  rw [quote_embed]
  exact ⟨_, represented b⟩

theorem evaluator_quote (b : Behavior) :
    app evaluator (quote (embed b)) = embed b := by
  rw [quote_embed, ← represented b, evaluator,
    ← show Semiset.sem (.const (Behavior.box Quoting.EVAL)) = _ from OTerm.osem_const _,
    ← Semiset.sem_app]
  refine Eq.trans ?_ (Semiset.eval_spec (represented b))
  exact OTerm.osem_eq_of_forall_interp fun _ => Behavior.box_apply _ _

theorem qapp_quote (f x : Behavior) :
    app (app qapp (quote (embed f))) (quote (embed x)) = quote (app (embed f) (embed x)) := by
  rw [Completion.app_embed, quote_embed, quote_embed, quote_embed, ← represented f,
    ← represented x, qapp, binary_apply]
  exact Semiset.qapp_spec (represented f) (represented x)

theorem skjDefinable_evaluator : SKJDefinable evaluator := ⟨_, rfl⟩

theorem closed_evaluator : Closed evaluator := closed_embed _

theorem skjDefinable_qquote : SKJDefinable qquote := ⟨_, rfl⟩

theorem closed_qquote : Closed qquote := closed_embed _

theorem qquote_bot : app qquote (embed (Bot.bot : Behavior)) = embed (Bot.bot : Behavior) := by
  rw [qquote, Completion.app_embed, Behavior.box_apply, Behavior.bot_apply]

theorem qquote_top : app qquote (embed (Top.top : Behavior)) = embed (Top.top : Behavior) := by
  rw [qquote, Completion.app_embed, Behavior.box_apply, Behavior.top_apply]

private theorem qquoteInner_quote (t : Term) :
    Behavior.app qquoteInner (PlotkinFlat.quote t) =
      Behavior.box (PlotkinFlat.quote (.app .box (Quoting.quoteTerm t))) := by
  have h1 : Behavior.app qquoteInner (PlotkinFlat.quote t) =
      Behavior.box (Behavior.app (Behavior.app Quoting.QAPP (PlotkinFlat.quote .box))
        (Behavior.app Quoting.QQUOTE (PlotkinFlat.quote t))) := by
    unfold qquoteInner Behavior.box
    beta
  rw [h1, Quoting.QQUOTE_quote, Quoting.QAPP_quote]

private theorem qquote_pack (s : Set Term) :
    app qquote (Semiset.pack s) =
      Semiset.pack ((fun t => Term.app .box (Quoting.quoteTerm t)) '' s) := by
  have h1 : app qquote (Semiset.pack s) = app (Semiset.pack s) (embed qquoteInner) := by
    apply le_antisymm
    · refine iSup_le fun f => iSup_le fun y => ?_
      have hf := (Completion.embed_le_iff _ _).mp f.property
      have hle : Behavior.app f.val y.val ≤ Behavior.app y.val qquoteInner :=
        (Behavior.app_mono hf le_rfl).trans (Behavior.box_apply qquoteInner y.val).le
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le y.property le_rfl)
    · refine iSup_le fun y => iSup_le fun g => ?_
      have hg := (Completion.embed_le_iff _ _).mp g.property
      have hle : Behavior.app y.val g.val ≤ Behavior.app (Behavior.box qquoteInner) y.val :=
        (Behavior.app_mono le_rfl hg).trans (Behavior.box_apply qquoteInner y.val).ge
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le le_rfl y.property)
  rw [h1, Semiset.consume_pure]
  simp only [qquoteInner_quote]
  apply le_antisymm
  · exact iSup_le fun t => iSup_le fun ht => Semiset.member_le ⟨t, ht, rfl⟩
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, rfl⟩ := hu
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem evaluator_qquote_pack (s : Set Term) :
    app evaluator (app qquote (Semiset.pack s)) = Semiset.pack s := by
  rw [qquote_pack]
  have h1 : app evaluator (Semiset.pack ((fun t => Term.app .box (Quoting.quoteTerm t)) '' s)) =
      app (Semiset.pack ((fun t => Term.app .box (Quoting.quoteTerm t)) '' s)) (embed Quoting.EVAL) := by
    apply le_antisymm
    · refine iSup_le fun f => iSup_le fun y => ?_
      have hf := (Completion.embed_le_iff _ _).mp f.property
      have hle : Behavior.app f.val y.val ≤ Behavior.app y.val Quoting.EVAL :=
        (Behavior.app_mono hf le_rfl).trans (Behavior.box_apply Quoting.EVAL y.val).le
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le y.property le_rfl)
    · refine iSup_le fun y => iSup_le fun g => ?_
      have hg := (Completion.embed_le_iff _ _).mp g.property
      have hle : Behavior.app y.val g.val ≤ Behavior.app (Behavior.box Quoting.EVAL) y.val :=
        (Behavior.app_mono le_rfl hg).trans (Behavior.box_apply Quoting.EVAL y.val).ge
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le le_rfl y.property)
  rw [h1, Semiset.consume_pure]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, rfl⟩ := hu
    rw [Quoting.EVAL_quote]
    change embed (Behavior.box (Algebra.denote (Quoting.quoteTerm t))) ≤ _
    rw [Quoting.denote_quoteTerm]
    exact Semiset.member_le ht
  · refine iSup_le fun t => iSup_le fun ht =>
      le_iSup_of_le (Term.app .box (Quoting.quoteTerm t)) (le_iSup_of_le ⟨t, ht, rfl⟩ ?_)
    rw [Quoting.EVAL_quote]
    change embed (Behavior.box (PlotkinFlat.quote t)) ≤ embed (Behavior.box (Algebra.denote (Quoting.quoteTerm t)))
    rw [Quoting.denote_quoteTerm]

theorem evaluator_qquote_quote {x : Completion} (hx : SKJDefinable x) :
    app evaluator (app qquote (quote x)) = quote x := by
  obtain ⟨b, rfl⟩ := hx
  rw [quote_embed, Semiset.name, evaluator_qquote_pack]

theorem not_qquote_quote_le_bot {x : Completion} (hx : SKJDefinable x) :
    ¬ app qquote (quote x) ≤ embed (Bot.bot : Behavior) := by
  obtain ⟨b, rfl⟩ := hx
  have hemp : Semiset.pack ∅ = embed (Bot.bot : Behavior) :=
    le_antisymm (iSup_le fun _ => iSup_le fun h => False.elim h) (Completion.embed_bot_le _)
  rw [quote_embed, Semiset.name, qquote_pack, ← hemp, Semiset.pack_le_iff]
  intro h
  exact h ⟨ClosedLambda.termOf b, ClosedLambda.denote_termOf b, rfl⟩

theorem not_top_le_qquote_quote {x : Completion} (hx : SKJDefinable x) :
    ¬ embed (Top.top : Behavior) ≤ app qquote (quote x) := by
  obtain ⟨b, rfl⟩ := hx
  rw [quote_embed, Semiset.name, qquote_pack]
  intro h
  let kbot : Behavior := Behavior.app (Algebra.denote .k) ⊥
  have h1 : embed (Behavior.app (Top.top : Behavior) kbot) ≤
      app (Semiset.pack ((fun t => Term.app .box (Quoting.quoteTerm t)) '' {t | Algebra.denote t = b})) (embed kbot) :=
    Completion.embed_app_le h le_rfl
  rw [Behavior.top_apply, Semiset.consume_pure] at h1
  have h2 : (⨆ t ∈ (fun t => Term.app .box (Quoting.quoteTerm t)) '' {t | Algebra.denote t = b},
      embed (Behavior.app kbot (PlotkinFlat.quote t))) ≤ embed (Bot.bot : Behavior) :=
    iSup_le fun _ => iSup_le fun _ => by simp [kbot, Behavior.k_apply]
  have h3 := (Completion.embed_le_iff _ _).mp (h1.trans h2)
  exact Behavior.bot_ne_top (le_antisymm bot_le h3)

theorem eq_of_qquote_quote_le {x y : Completion} (hx : SKJDefinable x) (hy : SKJDefinable y)
    (h : app qquote (quote x) ≤ app qquote (quote y)) : x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [quote_embed, quote_embed, Semiset.name, Semiset.name, qquote_pack, qquote_pack,
    Semiset.pack_le_iff] at h
  obtain ⟨u, hu, heq⟩ := h ⟨ClosedLambda.termOf a, ClosedLambda.denote_termOf a, rfl⟩
  have hq : PlotkinFlat.quote u = PlotkinFlat.quote (ClosedLambda.termOf a) := by
    have hqt := (Term.app.inj heq).2
    have hd := congrArg (Algebra.denote (D := Behavior)) hqt
    simpa only [Quoting.denote_quoteTerm] using hd
  have hua : u = ClosedLambda.termOf a := Quoting.quote_injective hq
  have hu' : Algebra.denote (ClosedLambda.termOf a) = b := hua ▸ hu
  rw [ClosedLambda.denote_termOf] at hu'
  rw [hu']

theorem closed_code : Closed code := ⟨Semiset.checked, rfl⟩

theorem closed_qapp : Closed qapp := ⟨.app (.const binaryBody) Semiset.applyRow, rfl⟩

theorem evaluator_bot : app evaluator (embed (Bot.bot : Behavior)) = embed (Bot.bot : Behavior) := by
  rw [evaluator, Completion.app_embed, Behavior.box_apply, Behavior.bot_apply]

theorem evaluator_top : app evaluator (embed (Top.top : Behavior)) = embed (Top.top : Behavior) := by
  rw [evaluator, Completion.app_embed, Behavior.box_apply, Behavior.top_apply]

theorem le_code (x : Completion) : x ≤ app code x := by
  refine (Completion.iSup_embed_below x).ge.trans (iSup_le fun y => ?_)
  let F0 : QLess.Sub QLess.qlessTable := ⟨∅, by simp⟩
  have h0 : embed (OTerm.interp (QLess.approx QLess.qlessTable F0) Semiset.checked) ≤ code :=
    OTerm.embed_le_osem _ Semiset.checked F0
  have hext : y.val ≤ Behavior.app (OTerm.interp (QLess.approx QLess.qlessTable F0) Semiset.checked) y.val := by
    rw [Semiset.checked, OTerm.closureTerm, OTerm.interp, OTerm.interp]
    exact (TypeConstruction.isClosure_closure _).extensive y.val
  exact ((Completion.embed_le_iff _ _).mpr hext).trans (Completion.embed_app_le h0 y.property)

private theorem pack_empty : Semiset.pack ∅ = embed (Bot.bot : Behavior) := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun h => False.elim h
  · exact Completion.embed_bot_le _

theorem code_bot : app code (embed (Bot.bot : Behavior)) = embed (Bot.bot : Behavior) := by
  have hx : Semiset.sem (.const (Bot.bot : Behavior)) = Semiset.pack ∅ :=
    (OTerm.osem_const _).trans pack_empty.symm
  have hm : ¬ Semiset.mixed ∅ := by rintro ⟨_, h, _⟩; exact h
  have hs : Semiset.saturate ∅ = ∅ := by ext t; simp [Semiset.saturate]
  have hbot : embed (Bot.bot : Behavior) = Semiset.sem (.const (Bot.bot : Behavior)) :=
    (OTerm.osem_const _).symm
  rw [code, hbot, ← Semiset.sem_app, Semiset.checked_spec hx, ite_eq_right hm, hs, pack_empty, hbot]

theorem code_top : app code (embed (Top.top : Behavior)) = embed (Top.top : Behavior) := by
  refine le_antisymm ?_ (le_code _)
  exact iSup_le fun f => iSup_le fun y => (Completion.embed_le_iff _ _).mpr le_top

theorem evaluator_quote_skj {x : Completion} (hx : SKJDefinable x) : app evaluator (quote x) = x := by
  obtain ⟨b, rfl⟩ := hx
  exact evaluator_quote b

theorem qapp_quote_skj {f x : Completion} (hf : SKJDefinable f) (hx : SKJDefinable x) :
    app (app qapp (quote f)) (quote x) = quote (app f x) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hx
  exact qapp_quote a b

theorem code_quote {x : Completion} (hx : SKJDefinable x) : app code (quote x) = quote x := by
  obtain ⟨b, rfl⟩ := hx
  rw [quote_embed, code, ← represented b, ← Semiset.sem_app]
  have hm : ¬ Semiset.mixed {t | Algebra.denote t = b} := by
    rintro ⟨t, ht, u, hu, hne⟩
    exact hne (ht.trans hu.symm)
  exact (Semiset.checked_nonempty (represented b) (ClosedLambda.denote_termOf b) hm).trans
    ((congrArg Semiset.name (ClosedLambda.denote_termOf b)).trans (represented b).symm)

theorem not_quote_le_bot {x : Completion} (hx : SKJDefinable x) :
    ¬ quote x ≤ embed (Bot.bot : Behavior) := by
  obtain ⟨b, rfl⟩ := hx
  rw [quote_embed, ← pack_empty, Semiset.name, Semiset.pack_le_iff]
  intro h
  exact h (ClosedLambda.denote_termOf b)

theorem not_top_le_quote {x : Completion} (hx : SKJDefinable x) :
    ¬ embed (Top.top : Behavior) ≤ quote x := by
  obtain ⟨b, rfl⟩ := hx
  rw [quote_embed]
  intro h
  let kbot : Behavior := Behavior.app (Algebra.denote .k) ⊥
  have h1 : embed (Behavior.app (Top.top : Behavior) kbot) ≤ app (Semiset.name b) (embed kbot) :=
    Completion.embed_app_le h le_rfl
  rw [Behavior.top_apply, Semiset.name, Semiset.consume_pure] at h1
  have h2 : (⨆ t ∈ {t | Algebra.denote t = b}, embed (Behavior.app kbot (PlotkinFlat.quote t))) ≤
      embed (Bot.bot : Behavior) :=
    iSup_le fun _ => iSup_le fun _ => by simp [kbot, Behavior.k_apply]
  have h3 := (Completion.embed_le_iff _ _).mp (h1.trans h2)
  exact Behavior.bot_ne_top (le_antisymm bot_le h3)

theorem eq_of_quote_le {x y : Completion} (hx : SKJDefinable x) (hy : SKJDefinable y)
    (h : quote x ≤ quote y) : x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [quote_embed, quote_embed, Semiset.name_le_iff] at h
  rw [h]

theorem code_sup_quote {x y : Completion} (hx : SKJDefinable x) (hy : SKJDefinable y)
    (h : ¬ x ≤ y) : app code (quote x ⊔ quote y) = embed (Top.top : Behavior) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : a ≠ b := fun e => h (e ▸ le_rfl)
  let s : Set Term := {t | Algebra.denote t = a} ∪ {t | Algebra.denote t = b}
  have hsup : Semiset.name a ⊔ Semiset.name b = Semiset.pack s := by
    apply le_antisymm
    · exact sup_le (Semiset.pack_mono Set.subset_union_left) (Semiset.pack_mono Set.subset_union_right)
    · exact iSup_le fun t => iSup_le fun ht => by
        rcases ht with ha | hb
        · exact (Semiset.member_le ha).trans le_sup_left
        · exact (Semiset.member_le hb).trans le_sup_right
  have hj : Semiset.sem (OTerm.joinTerm (Semiset.seed (ClosedLambda.termOf a))
      (Semiset.seed (ClosedLambda.termOf b))) = Semiset.pack s := by
    change OTerm.osem _ (OTerm.joinTerm _ _) = _
    rw [OTerm.osem_joinTerm]
    change Semiset.sem (Semiset.seed (ClosedLambda.termOf a)) ⊔
      Semiset.sem (Semiset.seed (ClosedLambda.termOf b)) = _
    rw [represented a, represented b, hsup]
  have hm : Semiset.mixed s :=
    ⟨ClosedLambda.termOf a, Or.inl (ClosedLambda.denote_termOf a),
     ClosedLambda.termOf b, Or.inr (ClosedLambda.denote_termOf b),
     by rwa [ClosedLambda.denote_termOf, ClosedLambda.denote_termOf]⟩
  rw [quote_embed, quote_embed, hsup, ← hj, code, ← Semiset.sem_app, Semiset.checked_spec hj,
    ite_eq_left hm]

private theorem ne_app_identity (t : Term) : t ≠ Term.app .identity t := by
  induction t with
  | app f a _ iha =>
    intro h
    obtain ⟨hf, ha⟩ := Term.app.inj h
    exact iha (hf ▸ ha)
  | _ => intro h; cases h

theorem code_qquote_quote_eq_top {x : Completion} (hx : SKJDefinable x) :
    app code (app qquote (quote x)) = embed (Top.top : Behavior) := by
  obtain ⟨b, rfl⟩ := hx
  let t1 := ClosedLambda.termOf b
  let t2 := Term.app .identity t1
  have ht1 : Algebra.denote (D := Behavior) t1 = b := ClosedLambda.denote_termOf b
  have ht2 : Algebra.denote (D := Behavior) t2 = b := by
    change Behavior.app (Algebra.denote .identity) (Algebra.denote t1) = b
    rw [Behavior.identity_apply, ht1]
  let s : Set Term := (fun t => Term.app .box (Quoting.quoteTerm t)) '' {t | Algebra.denote t = b}
  have hrep : Semiset.sem (.app (.const (Behavior.box qquoteInner)) (Semiset.seed t1)) =
      Semiset.pack s := by
    rw [Semiset.sem_app, show Semiset.sem (.const (Behavior.box qquoteInner)) = qquote from OTerm.osem_const _,
      show Semiset.sem (Semiset.seed t1) = Semiset.name b from represented b,
      Semiset.name, qquote_pack]
  have hm : Semiset.mixed s := by
    refine ⟨Term.app .box (Quoting.quoteTerm t1), ⟨t1, ht1, rfl⟩,
      Term.app .box (Quoting.quoteTerm t2), ⟨t2, ht2, rfl⟩, ?_⟩
    intro heq
    change Behavior.box (Algebra.denote (Quoting.quoteTerm t1)) =
      Behavior.box (Algebra.denote (Quoting.quoteTerm t2)) at heq
    rw [Quoting.denote_quoteTerm, Quoting.denote_quoteTerm] at heq
    have hq : PlotkinFlat.quote t1 = PlotkinFlat.quote t2 := by
      have hi := congrArg (fun f => Behavior.app f (Algebra.denote .identity)) heq
      simpa only [Behavior.box_apply, Behavior.identity_apply] using hi
    exact ne_app_identity t1 (Quoting.quote_injective hq)
  rw [quote_embed, Semiset.name, qquote_pack, ← hrep, code, ← Semiset.sem_app,
    Semiset.checked_spec hrep, ite_eq_left hm]

theorem not_skjDefinable_code : ¬ SKJDefinable code := by
  rintro ⟨b, hb⟩
  let t := ClosedLambda.termOf (Bot.bot : Behavior)
  have h2 : app code (embed (Behavior.box (PlotkinFlat.quote t))) =
      Semiset.name (Bot.bot : Behavior) := by
    have ht : Semiset.sem (.const (Behavior.box (PlotkinFlat.quote t))) = Semiset.pack {t} :=
      (OTerm.osem_const _).trans (Semiset.pack_singleton t).symm
    have hm : ¬ Semiset.mixed {t} := by
      rintro ⟨u, hu, v, hv, hne⟩
      rw [Set.mem_singleton_iff] at hu hv
      exact hne (by rw [hu, hv])
    rw [code, ← show Semiset.sem (.const (Behavior.box (PlotkinFlat.quote t))) = _ from OTerm.osem_const _,
      ← Semiset.sem_app, Semiset.checked_nonempty ht (Set.mem_singleton t) hm,
      ClosedLambda.denote_termOf]
  rw [← hb, Completion.app_embed] at h2
  exact Semiset.name_ne_embed Behavior.bot_ne_top _ h2.symm

theorem not_skjDefinable_qapp : ¬ SKJDefinable qapp := by
  rintro ⟨b, hb⟩
  let tI := ClosedLambda.termOf (Algebra.denote .identity : Behavior)
  let tB := ClosedLambda.termOf (Bot.bot : Behavior)
  have h1 : app (app qapp (embed (Behavior.box (PlotkinFlat.quote tI))))
      (embed (Behavior.box (PlotkinFlat.quote tB))) = Semiset.name (Bot.bot : Behavior) := by
    rw [qapp, ← show Semiset.sem (.const (Behavior.box (PlotkinFlat.quote tI))) = _ from OTerm.osem_const _,
      ← show Semiset.sem (.const (Behavior.box (PlotkinFlat.quote tB))) = _ from OTerm.osem_const _,
      binary_apply]
    have hb_eq : Semiset.sem (Semiset.binary Semiset.applyRow
        (.const (Behavior.box (PlotkinFlat.quote tI))) (.const (Behavior.box (PlotkinFlat.quote tB)))) =
        Semiset.sem (.app (.app Semiset.applyRow (.const (PlotkinFlat.quote tI))) (.const (PlotkinFlat.quote tB))) := by
      apply OTerm.osem_eq_of_forall_interp
      intro o
      simp only [Semiset.binary, OTerm.compTerm, OTerm.interp, Behavior.box_apply]
      exact (Algebra.b_apply (D := Behavior) _ _ _).trans (Behavior.box_apply _ _)
    rw [hb_eq, Semiset.applyRow_spec, ClosedLambda.denote_termOf, ClosedLambda.denote_termOf,
      Behavior.identity_apply]
  rw [← hb, Completion.app_embed, Completion.app_embed] at h1
  exact Semiset.name_ne_embed Behavior.bot_ne_top _ h1.symm

/-! ## Pure beta-normal forms and 4-unary-relation Horn rules in `Completion` -/

def isNormal (x : Completion) : Prop := ofPure Oracle.IsNormal x

def isNormalOp (p : Completion) : Prop := ofPure Oracle.IsNormalOp p

def isNormalCps (f : Completion) : Prop := ofPure Oracle.IsNormalCps f

def isNormalHole (h : Completion) : Prop := ofPure Oracle.IsNormalHole h

theorem isNormalOp_identity : isNormalOp (embed (Algebra.denote .identity)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_identity, rfl⟩

theorem isNormalOp_k : isNormalOp (embed (Algebra.denote .k)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_k, rfl⟩

theorem isNormalOp_c : isNormalOp (embed (Algebra.denote .c)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_c, rfl⟩

theorem isNormalOp_w : isNormalOp (embed (Algebra.denote .w)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_w, rfl⟩

theorem isNormalOp_b : isNormalOp (embed (Algebra.denote .b)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_b, rfl⟩

theorem isNormalOp_s : isNormalOp (embed (Algebra.denote .s)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_s, rfl⟩

theorem isNormalOp_inl : isNormalOp (embed (Algebra.denote .inl)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_inl, rfl⟩

theorem isNormalOp_inr : isNormalOp (embed (Algebra.denote .inr)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_inr, rfl⟩

theorem isNormalOp_pair : isNormalOp (embed (Algebra.denote .pair)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_pair, rfl⟩

theorem isNormalOp_box : isNormalOp (embed (Algebra.denote .box)) :=
  ⟨_, Oracle.PureNormal.isNormalOp_box, rfl⟩

theorem isNormalOp_cb : isNormalOp (embed (Behavior.app (Algebra.denote .c) (Algebra.denote .b))) :=
  ⟨_, Oracle.PureNormal.isNormalOp_cb, rfl⟩

theorem isNormalOp_app_k {x : Completion} (hx : isNormal x) :
    isNormalOp (app (embed (Algebra.denote .k)) x) := by
  rcases hx with ⟨xb, hnx, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_app_k hnx, (Completion.app_embed _ _).symm⟩

theorem isNormalOp_pair_app {x : Completion} (hx : isNormal x) :
    isNormalOp (app (embed (Algebra.denote .pair)) x) := by
  rcases hx with ⟨xb, hnx, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_pair_app hnx, (Completion.app_embed _ _).symm⟩

theorem isNormalOp_lift {p : Completion} (hp : isNormalOp p) :
    isNormalOp (app (embed (Algebra.denote .b)) p) := by
  rcases hp with ⟨pb, hnp, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_lift hnp, (Completion.app_embed _ _).symm⟩

theorem isNormal_of_isNormalOp {p : Completion} (hp : isNormalOp p) : isNormal p := by
  rcases hp with ⟨pb, hnp, rfl⟩
  exact ⟨pb, Oracle.PureNormal.isNormalOp_toNormal hnp, rfl⟩

theorem isNormal_of_isNormalOp_app {p f : Completion} (hp : isNormalOp p) (hf : isNormal f) :
    isNormal (app p f) := by
  rcases hp with ⟨pb, hnp, rfl⟩
  rcases hf with ⟨fb, hnf, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_app hnp hnf, (Completion.app_embed _ _).symm⟩

theorem isNormalCps_base : isNormalCps (embed (Algebra.denote .identity)) :=
  ⟨_, Oracle.PureNormal.isNormalCps_base, rfl⟩

theorem isNormalCps_fill {h g : Completion} (hh : isNormalHole h) (hg : isNormal g) :
    isNormalCps (app h g) := by
  rcases hh with ⟨hb, hnh, rfl⟩
  rcases hg with ⟨gb, hng, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalHole_fill hnh hng, (Completion.app_embed _ _).symm⟩

theorem isNormal_of_isNormalCps {f : Completion} (hf : isNormalCps f) :
    isNormal (app f (embed (Algebra.denote .identity))) := by
  rcases hf with ⟨fb, hnf, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalCps_toNormal hnf, (Completion.app_embed _ _).symm⟩

theorem isNormal_antichain {x y : Completion} (hx : isNormal x) (hy : isNormal y) (hle : x ≤ y) :
    x = y := by
  rcases hx with ⟨xb, hnx, rfl⟩
  rcases hy with ⟨yb, hny, rfl⟩
  exact congrArg embed
    (Oracle.PureNormal.isNormal_antichain hnx hny ((Completion.embed_le_iff _ _).mp hle))

theorem isNormal_not_top_le {x : Completion} (hx : isNormal x) :
    ¬ embed (Top.top : Behavior) ≤ x := by
  rcases hx with ⟨xb, hnx, rfl⟩
  intro hle
  exact Oracle.PureNormal.isNormal_not_top_le hnx ((Completion.embed_le_iff _ _).mp hle)

theorem isNormal_not_le_bot {x : Completion} (hx : isNormal x) :
    ¬ x ≤ embed (Bot.bot : Behavior) := by
  rcases hx with ⟨xb, hnx, rfl⟩
  intro hle
  exact Oracle.PureNormal.isNormal_not_le_bot hnx ((Completion.embed_le_iff _ _).mp hle)

/-! ## Determinism and nondeterminism in `Completion` -/

/-- Join-free, `TOP`-free finite combinatory code. -/
inductive PureDet : Code → Prop where
  | s : PureDet .s
  | k : PureDet .k
  | ident : PureDet .ident
  | compose : PureDet .compose
  | copy : PureDet .copy
  | bot : PureDet .bot
  | app {f x : Code} : PureDet f → PureDet x → PureDet (.app f x)

/-- Structural relation replacing `.top` with `.bot` while fixing deterministic constructors. -/
private inductive DetSub : Code → Code → Prop where
  | top : DetSub .top .bot
  | s : DetSub .s .s
  | k : DetSub .k .k
  | ident : DetSub .ident .ident
  | compose : DetSub .compose .compose
  | copy : DetSub .copy .copy
  | bot : DetSub .bot .bot
  | app {f f' x x' : Code} : DetSub f f' → DetSub x x' → DetSub (.app f x) (.app f' x')

private theorem PureDet.detSub_refl {c : Code} (hc : PureDet c) : DetSub c c := by
  induction hc with
  | s => exact .s
  | k => exact .k
  | ident => exact .ident
  | compose => exact .compose
  | copy => exact .copy
  | bot => exact .bot
  | app _ _ ihf ihx => exact .app ihf ihx

private theorem DetSub.not_succeeds {c : Code} {args : List Code}
    (h1 : Succeeds c args) :
    ∀ {c' : Code} {args' extra : List Code},
      Succeeds c' (args' ++ extra) → DetSub c c' → List.Forall₂ DetSub args args' → False := by
  induction h1 with
  | top =>
    intro c' args' extra h2 hc _
    cases hc
    exact not_succeeds_bot _ h2
  | app _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc with
    | app hf hx =>
      cases h2 with
      | app h2' => exact ih h2' hf (.cons hx hargs)
  | s _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc
    cases hargs with
    | cons hf hargs =>
      cases hargs with
      | cons hg hargs =>
        cases hargs with
        | cons hx hargs =>
          cases h2 with
          | s h2' => exact ih h2' (.app (.app hf hx) (.app hg hx)) hargs
  | k _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc
    cases hargs with
    | cons hx hargs =>
      cases hargs with
      | cons _ hargs =>
        cases h2 with
        | k h2' => exact ih h2' hx hargs
  | i _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc
    cases hargs with
    | cons hx hargs =>
      cases h2 with
      | i h2' => exact ih h2' hx hargs
  | b _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc
    cases hargs with
    | cons hf hargs =>
      cases hargs with
      | cons hg hargs =>
        cases hargs with
        | cons hx hargs =>
          cases h2 with
          | b h2' => exact ih h2' (.app hf (.app hg hx)) hargs
  | w _ ih =>
    intro c' args' extra h2 hc hargs
    cases hc
    cases hargs with
    | cons hf hargs =>
      cases hargs with
      | cons hx hargs =>
        cases h2 with
        | w h2' => exact ih h2' (.app (.app hf hx) hx) hargs
  | j_left => intro _ _ _ _ hc _; cases hc
  | j_right => intro _ _ _ _ hc _; cases hc

private theorem succeeds_applyArgs_iff {c : Code} :
    ∀ (args extra : List Code), Succeeds (c.applyArgs args) extra ↔ Succeeds c (args ++ extra)
  | [], _ => Iff.rfl
  | a :: as, extra =>
    (succeeds_applyArgs_iff as extra).trans (succeeds_app c a (as ++ extra))

private theorem ofCode_applyArgs_bot {c : Code} :
    ∀ (n : Nat), Behavior.ofCode (c.applyArgs (List.replicate n .bot)) =
      (List.replicate n (Bot.bot : Behavior)).foldl Behavior.app (Behavior.ofCode c)
  | 0 => rfl
  | n + 1 => ofCode_applyArgs_bot n

private theorem foldl_app_top :
    ∀ (xs : List Behavior), xs.foldl Behavior.app (Top.top : Behavior) = Top.top
  | [] => rfl
  | _ :: xs => by
    simp only [List.foldl_cons, Behavior.top_apply]
    exact foldl_app_top xs

private theorem foldl_app_mono :
    ∀ (xs : List Behavior) {a b : Behavior}, a ≤ b →
      xs.foldl Behavior.app a ≤ xs.foldl Behavior.app b
  | [], _, _, h => h
  | _ :: xs, _, _, h => foldl_app_mono xs (Behavior.app_mono h le_rfl)

theorem PureDet.exists_bot_not_converges {c : Code} (hc : PureDet c) :
    ∃ n : Nat, ∀ N : Nat, n ≤ N → ¬ Converges (c.applyArgs (List.replicate N .bot)) := by
  by_cases hconv : Converges c
  · obtain ⟨n, hn⟩ := hconv
    refine ⟨n, fun N hN hconvN => ?_⟩
    obtain ⟨m, hm⟩ := hconvN
    have h2 : Succeeds c (List.replicate N .bot ++ List.replicate m .top) :=
      (succeeds_applyArgs_iff (List.replicate N .bot) (List.replicate m .top)).mp hm
    have hrep : List.replicate N Code.bot =
        List.replicate n Code.bot ++ List.replicate (N - n) Code.bot := by
      rw [← List.replicate_add, Nat.add_sub_of_le hN]
    rw [hrep, List.append_assoc] at h2
    have hargs : List.Forall₂ DetSub (List.replicate n .top) (List.replicate n .bot) := by
      clear h2 hm hn hN hrep
      induction n with
      | zero => exact .nil
      | succ k ih => exact .cons .top ih
    exact DetSub.not_succeeds hn h2 hc.detSub_refl hargs
  · refine ⟨0, fun N _ hconvN => hconv ?_⟩
    obtain ⟨m, hm⟩ := hconvN
    have h2 := (succeeds_applyArgs_iff (List.replicate N .bot) (List.replicate m .top)).mp hm
    exact ⟨N + m, by
      have hts := h2.top_stack
      simp only [List.length_append, List.length_replicate] at hts
      exact hts⟩

private def foldJoinCode : List Code → Code
  | [] => .bot
  | c :: cs => .join c (foldJoinCode cs)

private theorem ofCode_foldJoinCode :
    ∀ cs : List Code, Behavior.ofCode (foldJoinCode cs) =
      cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥
  | [] => rfl
  | c :: cs => by
    change Behavior.ofCode (.join c (foldJoinCode cs)) = _
    rw [← Behavior.sup_ofCode, ofCode_foldJoinCode cs]
    rfl

private theorem succeeds_foldJoinCode :
    ∀ {cs : List Code} {args : List Code}, Succeeds (foldJoinCode cs) args →
      ∃ c ∈ cs, Succeeds c args
  | [], _, h => False.elim (not_succeeds_bot _ h)
  | c :: cs, args, h => by
    rcases (succeeds_join c (foldJoinCode cs) args).mp h with hc | hcs
    · exact ⟨c, by simp, hc⟩
    · obtain ⟨x, hx, hs⟩ := succeeds_foldJoinCode hcs
      exact ⟨x, by simp [hx], hs⟩

theorem PureDet.not_top_le_list {cs : List Code} (hcs : ∀ c ∈ cs, PureDet c) :
    ¬ (Top.top : Behavior) ≤ cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
  have hex : ∃ N : Nat, ∀ c ∈ cs, ∀ M : Nat, N ≤ M →
      ¬ Converges (c.applyArgs (List.replicate M .bot)) := by
    induction cs with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons c cs ih =>
      obtain ⟨n1, hn1⟩ := (hcs c (by simp)).exists_bot_not_converges
      obtain ⟨n2, hn2⟩ := ih (fun x hx => hcs x (by simp [hx]))
      refine ⟨max n1 n2, fun x hx M hM => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hn1 M (le_trans (le_max_left _ _) hM)
      · exact hn2 x hx M (le_trans (le_max_right _ _) hM)
  obtain ⟨N, hN⟩ := hex
  intro hle
  rw [← ofCode_foldJoinCode] at hle
  have htop : (Top.top : Behavior) ≤
      Behavior.ofCode ((foldJoinCode cs).applyArgs (List.replicate N .bot)) := by
    rw [ofCode_applyArgs_bot, ← foldl_app_top (List.replicate N (Bot.bot : Behavior))]
    exact foldl_app_mono _ hle
  have hconv : Converges ((foldJoinCode cs).applyArgs (List.replicate N .bot)) :=
    htop .hole converges_top
  obtain ⟨m, hm⟩ := hconv
  have h1 := (succeeds_applyArgs_iff (List.replicate N .bot) (List.replicate m .top)).mp hm
  obtain ⟨c, hc, hsc⟩ := succeeds_foldJoinCode h1
  exact hN c hc N le_rfl ⟨m, (succeeds_applyArgs_iff _ _).mpr hsc⟩

theorem PureDet.not_top_le {c : Code} (hc : PureDet c) :
    ¬ (Top.top : Behavior) ≤ Behavior.ofCode c := by
  intro hle
  have h := PureDet.not_top_le_list (cs := [c]) (fun x hx => by
    simp only [List.mem_singleton] at hx; exact hx ▸ hc)
  exact h (hle.trans le_sup_left)

private inductive PureTerm : Term → Prop where
  | s : PureTerm .s
  | k : PureTerm .k
  | app {f x : Term} : PureTerm f → PureTerm x → PureTerm (.app f x)

private theorem PureTerm.pureDet_ofTerm {t : Term} (h : PureTerm t) : PureDet (Code.ofTerm t) := by
  induction h with
  | s => exact .s
  | k => exact .k
  | app _ _ ihf ihx => exact .app ihf ihx

private inductive PureExpr {α : Type} : Expr α → Prop where
  | var (a : α) : PureExpr (.var a)
  | const {t : Term} : PureTerm t → PureExpr (.const t)
  | app {f x : Expr α} : PureExpr f → PureExpr x → PureExpr (.app f x)

private theorem PureExpr.rename {α β : Type} (f : α → β) {e : Expr α} (h : PureExpr e) :
    PureExpr (e.rename f) := by
  induction h with
  | var a => exact .var (f a)
  | const ht => exact .const ht
  | app _ _ ihf ihx => exact .app ihf ihx

private theorem PureExpr.abstract {α : Type} {e : Expr (Option α)} (h : PureExpr e) :
    PureExpr e.abstract := by
  induction h with
  | var a =>
    cases a with
    | none => exact .const (.app (.app .s .k) .k)
    | some a => exact .app (.const .k) (.var a)
  | const ht => exact .app (.const .k) (.const ht)
  | app _ _ ihf ihx => exact .app (.app (.const .s) ihf) ihx

private theorem PureExpr.close {e : Expr Empty} (h : PureExpr e) : PureTerm e.close := by
  induction h with
  | var a => exact Empty.elim a
  | const ht => exact ht
  | app _ _ ihf ihx => exact .app ihf ihx

mutual

private theorem pureExpr_toExpr_pureNormal {n : Nat} :
    (t : Oracle.PureNormal n) → PureExpr t.toBohm.toLambda.toExpr
  | .lam body => (pureExpr_toExpr_pureNormal body).rename LambdaKappa.unbind |>.abstract
  | .head v xs => pureExpr_toExpr_pureNormalArgs xs (.var v) (.var v)

private theorem pureExpr_toExpr_pureNormalArgs {n : Nat} :
    (xs : Oracle.PureNormalArgs n) → (acc : LambdaKappa n) → PureExpr acc.toExpr →
      PureExpr (List.foldl LambdaKappa.app acc xs.toBohmArgs.toList).toExpr
  | .nil, _, hacc => hacc
  | .cons x xs, acc, hacc =>
    pureExpr_toExpr_pureNormalArgs xs (.app acc x.toBohm.toLambda)
      (.app hacc (pureExpr_toExpr_pureNormal x))

end

private theorem pureDet_pureNormal (t : Oracle.PureNormal 0) :
    PureDet (Code.ofTerm t.toBohm.compile) :=
  ((pureExpr_toExpr_pureNormal t).rename Fin.elim0).close.pureDet_ofTerm

/-- Deterministic elements: below the embedded denotation of a join-free, `TOP`-free code. -/
def Deterministic (x : Completion) : Prop :=
  ∃ c : Code, PureDet c ∧ x ≤ embed (Behavior.ofCode c)

theorem deterministic_s : Deterministic (embed (Algebra.denote .s)) := ⟨.s, .s, le_rfl⟩

theorem deterministic_k : Deterministic (embed (Algebra.denote .k)) := ⟨.k, .k, le_rfl⟩

theorem deterministic_bot : Deterministic (embed (Bot.bot : Behavior)) := ⟨.bot, .bot, le_rfl⟩

theorem deterministic_mono {x y : Completion} (hx : Deterministic x) (hle : y ≤ x) :
    Deterministic y := by
  rcases hx with ⟨c, hc, hxc⟩
  exact ⟨c, hc, hle.trans hxc⟩

theorem deterministic_not_top_le {x : Completion} (hx : Deterministic x) :
    ¬ embed (Top.top : Behavior) ≤ x := by
  rcases hx with ⟨c, hc, hxc⟩
  intro htop
  exact hc.not_top_le ((Completion.embed_le_iff _ _).mp (htop.trans hxc))

theorem deterministic_of_isNormal {x : Completion} (hx : isNormal x) : Deterministic x := by
  rcases hx with ⟨xb, ⟨t, rfl⟩, rfl⟩
  refine ⟨Code.ofTerm t.toBohm.compile, pureDet_pureNormal t, ?_⟩
  rw [← Behavior.denote_eq, Bohm.denote_compile]
  exact le_rfl

/-- Elements below a finite join of join-free, `TOP`-free combinatory codes. -/
def FiniteDet (x : Completion) : Prop :=
  ∃ cs : List Code, (∀ c ∈ cs, PureDet c) ∧
    x ≤ embed (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)

theorem finiteDet_of_deterministic {x : Completion} (hx : Deterministic x) : FiniteDet x := by
  rcases hx with ⟨c, hc, hxc⟩
  refine ⟨[c], fun y hy => by simp only [List.mem_singleton] at hy; exact hy ▸ hc, ?_⟩
  simpa only [List.foldr_cons, List.foldr_nil, sup_bot_eq] using hxc

theorem finiteDet_mono {x y : Completion} (hx : FiniteDet x) (hle : y ≤ x) : FiniteDet y := by
  rcases hx with ⟨cs, hcs, hxc⟩
  exact ⟨cs, hcs, hle.trans hxc⟩

private theorem foldr_sup_append (cs ds : List Code) :
    (cs ++ ds).foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ =
      cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ ⊔
      ds.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
  induction cs with
  | nil => simp only [List.nil_append, List.foldr_nil, bot_sup_eq]
  | cons c cs ih =>
    simp only [List.cons_append, List.foldr_cons, ih, sup_assoc]

theorem finiteDet_sup {x y : Completion} (hx : FiniteDet x) (hy : FiniteDet y) :
    FiniteDet (x ⊔ y) := by
  rcases hx with ⟨cs, hcs, hxc⟩
  rcases hy with ⟨ds, hds, hyd⟩
  refine ⟨cs ++ ds, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact hcs c h
    · exact hds c h
  · rw [foldr_sup_append, Completion.embed_sup]
    exact sup_le_sup hxc hyd

theorem finiteDet_not_top_le {x : Completion} (hx : FiniteDet x) :
    ¬ embed (Top.top : Behavior) ≤ x := by
  rcases hx with ⟨cs, hcs, hxc⟩
  intro htop
  exact PureDet.not_top_le_list hcs ((Completion.embed_le_iff _ _).mp (htop.trans hxc))

end Hstar.Pomagma.Completed
