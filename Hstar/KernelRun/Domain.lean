module

public import Hstar.KernelRun.Reflection
public import Hstar.KernelQuote.Subtype
import Hstar.KernelQuote.Profiles
import Mathlib.Computability.Halting

/-! # When can a compiler prove the equalities of its restricted functions?

We vary a predicate on a fixed finite input type with a natural parameter.
The compiler produces ordinary finite programs. The proof system is fixed
independently of the parameter.
-/

@[expose] public section
namespace Hstar.KernelRun.Domain

open KernelQuote PartrecCompiler
open Observation (Behavior)
open Observation.Completion.Reflection.Work
open Observation.Completion.DataTerms (value value_app)
open QLess (appIndex primrec_appIndex decodeSyntax decode_encodeSyntax)
local infixl:70 " ▹ " => Term.app
local notation "Q" => Term.quoteTree
local notation "val" => (Algebra.denote (D := Behavior))
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "BOT" => Term.bottom

/-- The concrete numbering of finite programs is used only for computability. -/
def EffectiveTerms (r : ℕ → Term) := Computable fun n => encodeTerm (r n)

theorem fixed (t : Term) : EffectiveTerms fun _ => t := Computable.const _

variable {f g : ℕ → Term}

theorem EffectiveTerms.ap (hf : EffectiveTerms f) (hg : EffectiveTerms g) :
    EffectiveTerms fun n => f n ▹ g n := primrec_appIndex.to_comp.comp hf hg

theorem EffectiveTerms.live (hf : EffectiveTerms f) : REPred fun n => val (f n) ≠ ⊥ := by
  have m : REPred fun n => ConvergesCode (encodeTerm (f n)) := Partrec.comp convergence_re hf
  refine m.of_eq fun n => ?_
  rw [Behavior.denote_eq,← Behavior.converges_iff_ne_bot]
  exact ⟨fun ⟨_,e,h⟩ => encodeTerm_injective e ▸ h, fun h => ⟨_,rfl,h⟩⟩

/-! ## The equality test is enumerable for any finite list of native laws -/

private def node (x y : ℕ) := appIndex (appIndex (encodeTerm .quotedNode) x) y

private theorem node_pr : Primrec₂ node :=
  (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) Primrec.fst) Primrec.snd).to₂

private def quoted (x : Term) := encodeTerm (Q (Transport.code x))

/-- Convert the program number to the number of its existing tree quotation. -/
private theorem quoted_pr : Primrec (quoted ∘ decodeSyntax) := by
  let op := fun x y => node (node x y) (encodeTerm .k)
  have pr : Primrec₂ op := (node_pr.comp node_pr (Primrec.const _)).to₂
  let step := fun h : List ℕ =>
    let p := (h.length - 3).unpair
    if h.length < 3 then [quoted .s,quoted .k,quoted .j][h.length]?.getD 0
    else op (h[p.1]?.getD 0) (h[p.2]?.getD 0)
  have s : Primrec step := by
    have n : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
    have p := Primrec.unpair.comp (Primrec.nat_sub.comp n (Primrec.const 3))
    have prev {k : List ℕ → ℕ} (hk : Primrec k) : Primrec fun h => h[k h]?.getD 0 :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hk) (Primrec.const 0)
    exact Primrec.ite (Primrec.nat_lt.comp n (Primrec.const 3))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const _) n) (Primrec.const 0))
      (pr.comp (prev (Primrec.fst.comp p)) (prev (Primrec.snd.comp p)))
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) => some (step h) :=
    (Primrec.option_some.comp (s.comp Primrec.snd)).to₂
  refine (Primrec.nat_strong_rec (fun (_ : Unit) => quoted ∘ decodeSyntax) hs ?_).comp
    (Primrec.const ()) Primrec.id
  intro _ n
  obtain ⟨t,rfl⟩ := encodeTerm_surjective n
  rw [Function.comp_apply,decode_encodeSyntax]
  cases t with
  | s | k | j => rfl
  | app a b =>
    have ha : encodeTerm a < Nat.pair (encodeTerm a) (encodeTerm b) + 3 := by
      have := Nat.left_le_pair (encodeTerm a) (encodeTerm b)
      omega
    have hb : encodeTerm b < Nat.pair (encodeTerm a) (encodeTerm b) + 3 := by
      have := Nat.right_le_pair (encodeTerm a) (encodeTerm b)
      omega
    have hn : ¬ Nat.pair (encodeTerm a) (encodeTerm b) + 3 < 3 := by omega
    simp only [step,encodeTerm,List.length_map,List.length_range,hn,ite_false,Nat.add_sub_cancel,
      Nat.unpair_pair,List.getElem?_map,List.getElem?_range ha,List.getElem?_range hb,
      Option.map_some,Option.getD_some,Function.comp_apply,decode_encodeSyntax]
    rfl

theorem EffectiveTerms.quote (hf : EffectiveTerms f) :
    EffectiveTerms fun n => Q (Transport.code (f n)) :=
  (quoted_pr.to_comp.comp hf).of_eq fun n => by simp only [Function.comp_apply,decode_encodeSyntax]; rfl

private theorem EffectiveTerms.binary (hf : EffectiveTerms f) (hg : EffectiveTerms g)
    (l : List Native.Law) (rel : Term → Term → Claim) (tag : ℕ)
    (form : ∀ x y, Native.fact (rel x y) = Native.binary tag (Transport.code x) (Transport.code y)) :
    REPred fun n => Proves (Native.base l) (rel (f n) (g n)) := by
  have pair {a b : ℕ → QuotedTree} (i : EffectiveTerms fun n => Q (a n))
      (j : EffectiveTerms fun n => Q (b n)) :
      EffectiveTerms fun n => Q (.node (a n) (b n)) := ((fixed .quotedNode).ap i).ap j
  have q : EffectiveTerms fun n => Q (Native.evidence (rel (f n) (g n))) := by
    simp only [Native.evidence,form]
    exact pair (a := fun _ => .leaf) (fixed _) (pair (a := fun _ => TreeCode.nat tag) (fixed _)
      (pair (a := Transport.code ∘ f) (b := Transport.code ∘ g) hf.quote hg.quote))
  have i : Head.rules ⊆ Head.rules := List.Subset.refl _
  refine ((fixed (search (Horn.checker (Native.compile l)).check)).ap q).live.of_eq fun n => ?_
  exact (Head.exact i Head.certified _).symm.trans (Native.search i Head.certified l _)

theorem EffectiveTerms.equations (hf : EffectiveTerms f) (hg : EffectiveTerms g)
    (l : List Native.Law) : REPred fun n => Proves (Native.base l) (.eq (f n) (g n)) :=
  hf.binary hg l .eq 0 fun _ _ => rfl

theorem EffectiveTerms.separations (hf : EffectiveTerms f) (hg : EffectiveTerms g)
    (l : List Native.Law) : REPred fun n => Proves (Native.base l) (.nle (f n) (g n)) :=
  hf.binary hg l .nle 2 fun _ _ => rfl

/-! ## One uniform program for an enumerable family of finite domains -/

open Observation.Behavior ClosedLambda
local infixl:70 " ◇ " => Observation.Behavior.app
variable {α : Type} (A : Cases α) (D : ℕ → α → Prop)

open Classical in
/-- The decision procedure is used only to state the denotational target. -/
noncomputable def target (D : α → Prop) := (A.subtype D).restrict

def Represents (r : ℕ → Term) := ∀ n, value (r n) = value (target A (D n))

theorem positive {r : ℕ → Term} (eff : EffectiveTerms r) (rep : Represents A D r) (x : α) :
    REPred fun n => D n x := by
  classical
  refine ((eff.ap (fixed (K ▹ I))).ap (fixed (A.lit x))).live.of_eq fun n => ?_
  rw [← Head.nonzero, Claim.True,value_app,value_app,rep n,
    ← value_app,← value_app]
  exact A.accepts_iff (D n) x

/-- Given a table of machines, test the indicated one on the parameter.
On success it returns the first projection, which we turn into identity. -/
def tests (machines : Term) := Expr.closeFin
  (.const machines ⋆ v0 ⋆ v1 ⋆ .const I ⋆ .const BOT).bindFin.bindFin

def restrictor (machines : Term) := Expr.closeFin
  (.const .b ⋆ .const A.restrict ⋆ (.const .s ⋆ (.const (tests machines) ⋆ v0))).bindFin

theorem restrictor_at (machines n : Term) :
    val (restrictor A machines ▹ n) = val (A.guard (tests machines ▹ n)) := by
  simp only [restrictor,app_value,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

open Classical in
theorem tests_exist (h : ∀ x, REPred fun n => D n x) :
    ∃ m : Term, ∀ n x, val (tests m ▹ numTerm n ▹ A.lit x) = if D n x then val I else ⊥ := by
  choose c k using fun x => normalized_machine (h x)
  let machines := A.tab fun x => termOf (compile (c x))
  refine ⟨machines,fun n x => ?_⟩
  have run : val machines ◇ val (A.lit x) = compile (c x) := by
    rw [← denote_termOf (compile (c x))]
    exact Observation.Completion.embedding.injective
      ((Spine.reduce (List.Subset.refl _) (A.run (fun a => termOf (compile (c a))) x)).sound
        Spine.certified)
  have t (u v : Behavior) :
      val (tests machines) ◇ u ◇ v = val machines ◇ v ◇ u ◇ val I ◇ val BOT := by
    simp only [tests,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [app_value,app_value,t,run,denote_numTerm]
  split
  · next a => rw [(k x n).1 a,k_apply]
  next a => rw [(k x n).2 a,bot_apply,bot_apply]

theorem uniform (h : ∀ x, REPred fun n => D n x) :
    ∃ u : Term, Represents A D (fun n => u ▹ numTerm n) := by
  classical
  obtain ⟨m,k⟩ := tests_exist A D h
  refine ⟨restrictor A m,fun n => ?_⟩
  change Observation.Completion.embed (val (restrictor A m ▹ numTerm n)) = _
  rw [restrictor_at]
  exact A.guard_eq (D n) _ (k n)

theorem program_iff :
    (∃ r, EffectiveTerms r ∧ Represents A D r) ↔ ∀ x, REPred fun n => D n x := by
  constructor
  · rintro ⟨_,eff,rep⟩
    exact positive A D eff rep
  intro h
  obtain ⟨u,m⟩ := uniform A D h
  exact ⟨_,(fixed u).ap (show EffectiveTerms numTerm from primrec_encodeNum.to_comp),m⟩

/-! ## Extensional equality in the proof calculus -/

/-- Extend and reflect exactly the branch equations the given rules can
prove. This does not ask the rules to prove all true program equations. -/
def Exact (s : Bundle) (r : ℕ → Term) :=
  ∀ n f g, Proves s (.eq (r n ▹ f) (r n ▹ g)) ↔
    ∀ x, D n x → Proves s (.eq (f ▹ A.lit x) (g ▹ A.lit x))

/-- A proof of ordinary application at every valid call. -/
def Calls (s : Bundle) (r : ℕ → Term) :=
  ∀ n x, D n x → ∀ f, Proves s (.eq (r n ▹ f ▹ A.lit x) (f ▹ A.lit x))

/-- Lift derivable branch equations and preserve calls semantically.
Nothing is prescribed at an excluded call. -/
structure Bounds (s : Bundle) (r : ℕ → Term) : Prop where
  lift : ∀ n f g, (∀ x, D n x → Proves s (.eq (f ▹ A.lit x) (g ▹ A.lit x))) →
    Proves s (.eq (r n ▹ f) (r n ▹ g))
  read : ∀ n x, D n x → ∀ f, value (r n ▹ f ▹ A.lit x) = value (f ▹ A.lit x)

variable {s : Bundle} {r : ℕ → Term}

/-- Neither implementation needs to return anything at an excluded input.
Both semantic equality and derivability coincide with dependent equality. -/
theorem Bounds.literals (i : Spine.rules ⊆ s) (j : Certified s) (b : Bounds A D s r)
    {β : α → Type} (B : ∀ x, Cases (β x)) (n : ℕ) (f g : Term)
    (p q : ∀ x, D n x → β x)
    (u : ∀ x h, Reduces (f ▹ A.lit x) ((B x).lit (p x h)))
    (v : ∀ x h, Reduces (g ▹ A.lit x) ((B x).lit (q x h))) :
    (Proves s (.eq (r n ▹ f) (r n ▹ g)) ↔ p = q) ∧
    (value (r n ▹ f) = value (r n ▹ g) ↔ p = q) := by
  have read : value (r n ▹ f) = value (r n ▹ g) → p = q := by
    intro h
    funext x a
    have e : value (f ▹ A.lit x) = value (g ▹ A.lit x) := by
      rw [← b.read n x a f,← b.read n x a g,value_app,h,← value_app]
    have l : value _ = value _ := (Spine.reduce i (u x a)).sound j
    have k : value _ = value _ := (Spine.reduce i (v x a)).sound j
    exact ((B x).order ..).mp (l.symm.trans (e.trans k)).le
  have lift : p = q → Proves s (.eq (r n ▹ f) (r n ▹ g)) := by
    rintro rfl
    exact b.lift n f g fun x h => .trans (Spine.reduce i (u x h)) (.symm (Spine.reduce i (v x h)))
  exact ⟨⟨fun h => read (h.sound j),lift⟩,⟨read,fun h => (lift h).sound j⟩⟩

variable (l : List Native.Law) (i : Spine.rules ⊆ Native.base l)

private def pulse (x y : α) := let _ := A.decEq; Cases.bool.lit (decide (y = x))
private def off (_ : α) := Cases.bool.lit false

/-- Only one equality per input is needed for the lower bound. -/
private def Detects (s : Bundle) (r : ℕ → Term) :=
  ∀ n x, Proves s (.eq (r n ▹ A.tab (pulse A x)) (r n ▹ A.tab off)) ↔ ¬ D n x

private theorem Bounds.detects (i : Spine.rules ⊆ s) (j : Certified s) (b : Bounds A D s r) :
    Detects A D s r := by
  let _ := A.decEq
  intro n x
  rw [(Bounds.literals A D i j b (fun _ => Cases.bool) n (A.tab (pulse A x)) (A.tab off)
    (fun y _ => decide (y = x)) (fun _ _ => false) (fun y _ => A.run (pulse A x) y)
    (fun y _ => A.run off y)).1]
  exact ⟨fun e a => by simpa using congrFun (congrFun e x) a,
    fun k => funext fun y => funext fun a => decide_eq_false fun e => k (e ▸ a)⟩

private theorem excluded_re (eff : EffectiveTerms r) (b : Detects A D (Native.base l) r) (x : α) :
    REPred fun n => ¬ D n x :=
  ((eff.ap (fixed (A.tab (pulse A x)))).equations (eff.ap (fixed (A.tab off))) l).of_eq
    fun n => b n x

include i in
theorem Bounds.negative (j : Certified (Native.base l)) (eff : EffectiveTerms r)
    (b : Bounds A D (Native.base l) r) : ∀ x, REPred fun n => ¬ D n x :=
  excluded_re A D l eff (Bounds.detects A D i j b)

include i in
/-- Even without any prescribed denotation, agreement with the branch
equations makes nonmembership semidecidable. -/
theorem negative (j : Certified (Native.base l)) (eff : EffectiveTerms r)
    (ex : Exact A D (Native.base l) r) : ∀ x, REPred fun n => ¬ D n x := by
  let _ := A.decEq
  apply excluded_re A D l eff
  intro n x
  rw [ex]
  constructor
  · intro h a
    have d := (Cases.bool.signed i j (decide (x = x)) false).mpr (by simp)
    have e := Proves.trans (.symm (Spine.reduce i (A.run (pulse A x) x)))
      (.trans (h x a) (Spine.reduce i (A.run off x)))
    exact d.sound j (Eq.le (e.sound j))
  intro no y a
  have e : pulse A x y = off y := by simp [pulse,off,show y ≠ x from fun h => no (h ▸ a)]
  have h := Spine.reduce i (A.run (pulse A x) y)
  rw [e] at h
  exact .trans h (.symm (Spine.reduce i (A.run off y)))

include A in
/-- A computable bit per input suffices for any choice of output depending
only on that finite truth table. -/
private theorem specialize (h : ∀ x, ComputablePred fun n => D n x)
    (out : (α → Prop) → ℕ) : Computable fun n => out (D n) := by
  classical
  let fill (xs : List α) (n : ℕ) (p : α → Prop) := fun x => if x ∈ xs then D n x else p x
  have aux (xs : List α) (p : α → Prop) : Computable fun n => out (fill xs n p) := by
    induction xs generalizing p with
    | nil => simpa [fill] using (Computable.const (α := ℕ) (out p))
    | cons a xs ih =>
      let update := fun (b : Prop) x => if x = a then b else p x
      refine (Computable.cond (h a).decide (ih (update True)) (ih (update False))).of_eq fun n => ?_
      by_cases k : D n a <;> simp only [k,decide_true,decide_false,Bool.cond_true,Bool.cond_false] <;>
        apply congrArg out <;> funext x <;> by_cases e : x = a <;> simp [fill,update,e,k]
  refine (aux (Cases.inputs A.tree) (fun _ => False)).of_eq fun n => ?_
  exact congrArg out (funext fun x => by simp [fill,A.covers x])

include i in
private theorem target_ok :
    Exact A D (Native.base l) (fun n => target A (D n)) ∧
    Calls A D (Native.base l) (fun n => target A (D n)) := by
  classical
  constructor
  · intro n f g
    refine ((A.subtype (D n)).restrict_proved i f g).trans ?_
    exact ⟨fun k x a => k ⟨x,a⟩,fun k x => k x.val x.property⟩
  intro n x d f
  exact Spine.reduce i ((A.subtype (D n)).restrict_apply f ⟨x,d⟩)

include i in
/-- Exact proof-level erasure and executable positive observation together
cost precisely decidability, even for a single optional input. -/
theorem compiler_iff (j : Certified (Native.base l)) :
    (∃ r, EffectiveTerms r ∧ Represents A D r ∧ Exact A D (Native.base l) r) ↔
      ∀ x, ComputablePred fun n => D n x := by
  constructor
  · rintro ⟨r,eff,rep,ex⟩ x
    exact ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨positive A D eff rep x,negative A D l i j eff ex x⟩
  exact fun h => ⟨_,specialize A D h (encodeTerm ∘ target A),fun _ => rfl,(target_ok A D l i).1⟩

include i in
/-- Even with arbitrary padding, lifting equations and proving application
together force decidability. One signed comparison per input suffices. -/
theorem calls_iff (j : Certified (Native.base l)) :
    (∃ r, EffectiveTerms r ∧ Bounds A D (Native.base l) r ∧ Calls A D (Native.base l) r) ↔
      ∀ x, ComputablePred fun n => D n x := by
  constructor
  · rintro ⟨r,eff,b,c⟩ x
    have eq := Bounds.detects A D i j b
    refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_,excluded_re A D l eff eq x⟩
    refine ((eff.ap (fixed (A.tab (pulse A x)))).separations (eff.ap (fixed (A.tab off))) l).of_eq
      fun n => ?_
    constructor
    · exact fun sep => by_contra fun no => sep.sound j (Eq.le (((eq n x).mpr no).sound j))
    intro d
    let _ := A.decEq
    have sep : Proves (Native.base l) (.nle (pulse A x x) (off x)) :=
      (Cases.bool.signed i j (decide (x = x)) false).mpr (by simp)
    exact Spine.lift i (z := A.lit x) (.nle sep
      (.symm (.trans (c n x d _) (Spine.reduce i (A.run (pulse A x) x))))
      (.symm (.trans (c n x d _) (Spine.reduce i (A.run off x)))))
  intro h
  obtain ⟨ex,c⟩ := target_ok A D l i
  exact ⟨_,specialize A D h (encodeTerm ∘ target A),
    ⟨fun n f g => (ex n f g).mpr,fun n x d f => (c n x d f).sound j⟩,c⟩

/-! ## One missing argument suffices -/

/-- True is always present. False is present exactly if the given
machine halts on zero. -/
def optional (n : ℕ) : Bool → Prop
  | true => True
  | false => ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom

theorem optional_program :
    ∃ u : Term, Represents Cases.bool optional (fun n => u ▹ numTerm n) := by
  apply uniform
  intro b
  cases b
  · exact Partrec.comp (ComputablePred.halting_problem_re 0) (Computable.ofNat Nat.Partrec.Code)
  exact (show ComputablePred (fun _ : ℕ => True) from ⟨inferInstance,Computable.const true⟩).to_re

theorem optional_eq {r : ℕ → Term} (rep : Represents Cases.bool optional r) (n : ℕ) :
    value (r n ▹ I) = value (r n ▹ (K ▹ K)) ↔ ¬ optional n false := by
  classical
  rw [value_app,value_app,rep n,← value_app,← value_app]
  refine ((Cases.bool.subtype (optional n)).restrict_eq I (K ▹ K)).trans ?_
  have call (x : Subtype (optional n)) :
      value (I ▹ (Cases.bool.subtype (optional n)).lit x) =
        value (K ▹ K ▹ (Cases.bool.subtype (optional n)).lit x) ↔ x.val = true := by
    have l := (Spine.reduce (List.Subset.refl _) (identity_apply (Cases.bool.lit x.val))).sound
      Spine.certified
    have m := (Spine.reduce (List.Subset.refl _) (show Reduces (K ▹ K ▹ Cases.bool.lit x.val) K
      from .single (.k ..))).sound Spine.certified
    change value (I ▹ Cases.bool.lit x.val) = value (K ▹ K ▹ Cases.bool.lit x.val) ↔ _
    rw [show value _ = value _ from l,show value _ = value _ from m]
    exact ⟨fun e => (Cases.bool.order x.val true).mp e.le,fun e => by rw [e]; rfl⟩
  simp only [call]
  refine ⟨fun h k => Bool.false_ne_true (h ⟨false,k⟩),?_⟩
  rintro h ⟨_|_,k⟩
  · exact (h k).elim
  rfl

/-- A fixed pair of tiny functions witnesses a gap in every sound finite
law list, even if the compiler is allowed to depend on that list. -/
theorem missed (j : Certified (Native.base l)) {r : ℕ → Term} (eff : EffectiveTerms r)
    (rep : Represents Cases.bool optional r) :
    ∃ n, value (r n ▹ I) = value (r n ▹ (K ▹ K)) ∧
      ¬ Proves (Native.base l) (.eq (r n ▹ I) (r n ▹ (K ▹ K))) := by
  by_contra bad
  apply ComputablePred.halting_problem_not_re 0
  have h := (eff.ap (fixed I)).equations (eff.ap (fixed (K ▹ K))) l
  have neg : REPred fun n => ¬ optional n false := by
    refine h.of_eq fun n => ?_
    rw [← optional_eq rep]
    exact ⟨fun p => p.sound j,fun e => by_contra fun m => bad ⟨n,e,m⟩⟩
  have z : REPred fun c : Nat.Partrec.Code => ¬ optional (Encodable.encode c) false :=
    Partrec.comp neg Computable.encode
  exact z.of_eq fun c => by simp [optional]

end Hstar.KernelRun.Domain
