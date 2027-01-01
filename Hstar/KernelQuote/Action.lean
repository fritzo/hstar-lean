module

import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction
public import Hstar.KernelQuote.Row
public import Hstar.KernelQuote.Verifier
import Hstar.KernelQuote.Profiles
import Hstar.KernelQuote.Criterion

/-! # Literal application for an enumerable quotient of syntax

The quotient may be partial. We require substitution only at applications
in the source domain. All operations on the target are finite programs.
-/

@[expose] public section
namespace Hstar.KernelQuote.Action

open Observation (Behavior Completion)
open Observation.Behavior ClosedLambda
open Observation.Completion (embed app_embed embedding embed_le_iff)
open ExprQuotient (matchTerm matchNodeTerm)
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "BOT" => Term.bottom
local notation "Q" => Term.quoteTree

/-! ## Compile the linear matcher from a tree by structural recursion -/

def both := Expr.closeFin
  (v3 ⋆ v1 ⋆ (v2 ⋆ v0)).bindFin.bindFin.bindFin.bindFin

def fork := Expr.closeFin
  (v0 ⋆ .const BOT ⋆ (.const both ⋆ (v3 ⋆ v2) ⋆ (v3 ⋆ v1))).bindFin.bindFin.bindFin.bindFin

def step := Expr.closeFin
  (v0 ⋆ .const (matchTerm .leaf) ⋆ (.const fork ⋆ v1)).bindFin.bindFin

def matcher := Term.leastFixedPoint ▹ step

private theorem both_at (m n : Term) :
    val both ◇ val m ◇ val n = val (matchNodeTerm m n) := by
  apply Behavior.ext
  intro x
  apply Behavior.ext
  intro y
  simp only [both,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  change _ = Algebra.app (Algebra.app (val (matchNodeTerm m n)) x) y
  simp only [matchNodeTerm, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem match_at (t : QuotedTree) : val matcher ◇ quoteTree t = val (matchTerm t) := by
  have recStep (a : Behavior) : val matcher ◇ a =
      a ◇ val (matchTerm .leaf) ◇ (val fork ◇ val matcher) := by
    have u : val matcher = val step ◇ val matcher := by
      rw [matcher,app_value,leastFixedPoint_apply]
      exact fixed_unfold _
    conv_lhs => rw [u]
    simp only [step,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  have branch (r a b x : Behavior) : val fork ◇ r ◇ a ◇ b ◇ x =
      x ◇ ⊥ ◇ (val both ◇ (r ◇ a) ◇ (r ◇ b)) := by
    simp only [fork,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    change x ◇ val BOT ◇ _ = _
    rw [denote_bottom]
    rfl
  induction t with
  | leaf => rw [recStep,quotedLeaf_apply]
  | node a b i j =>
    apply Behavior.ext
    intro x
    rw [recStep,quoteTree_node_apply,branch,i,j,both_at]
    change _ = Algebra.app (val (matchTerm (.node a b))) x
    simp only [matchTerm,Algebra.denote_close,Algebra.abstract_apply,Algebra.eval,
      Algebra.extend,denote_bottom]
    rfl

/-- The linear test returns identity or divergence even on a whole class. -/
theorem inspect {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (t : QuotedTree) [Decidable (P t)] :
    val matcher ◇ quoteTree t ◇ u = if P t then val I else ⊥ := by
  rw [match_at]
  apply embedding.injective
  change embed _ = embed _
  rw [← app_embed,hu]
  apply le_antisymm
  · rw [row,ExprQuotient.matchTerm_iSup]
    refine iSup_le fun a => ?_
    rw [ExprQuotient.matchTerm_iSup]
    refine iSup_le fun ha => ?_
    by_cases e : a = t
    · subst a
      rw [ExprQuotient.matchTerm_self,ite_eq_left (show P t from ha)]
    rw [ExprQuotient.matchTerm_ne e]
    exact bot_le
  split
  · next h =>
    have m := Observation.Completion.app_mono (le_refl (embed (val (matchTerm t))))
      ((member P t).mpr h)
    rwa [ExprQuotient.matchTerm_self] at m
  rw [bottom_embed]
  exact bot_le

/-- Evaluate once per representative. Every occurrence under the callback
uses the same representative. -/
def each := Expr.closeFin
  (.const matcher ⋆ v0 ⋆ v1 ⋆ (v2 ⋆ v0)).bindFin.bindFin.bindFin

def lift := Expr.closeFin
  (.const Generate.allTrees ⋆ (.const each ⋆ v1 ⋆ v0)).bindFin.bindFin

private theorem lift_def (f u : Behavior) :
    val lift ◇ f ◇ u = val Generate.allTrees ◇ (val each ◇ f ◇ u) := by
  simp only [lift,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

private theorem each_at {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (f : Behavior) (t : QuotedTree) [Decidable (P t)] :
    val each ◇ f ◇ u ◇ quoteTree t = if P t then f ◇ quoteTree t else ⊥ := by
  have k (a : Behavior) : val each ◇ f ◇ u ◇ a = val matcher ◇ a ◇ u ◇ (f ◇ a) := by
    simp only [each,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [k,inspect hu]
  split
  · exact Behavior.identity_apply _
  exact bot_apply _

theorem lift_live {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (f : Behavior) :
    val lift ◇ f ◇ u ≠ ⊥ ↔ ∃ t, P t ∧ f ◇ quoteTree t ≠ ⊥ := by
  classical
  rw [lift_def,Generate.live]
  refine exists_congr fun t => ?_
  rw [each_at hu]
  by_cases k : P t <;> simp [k]

theorem lift_le {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (f : Behavior) (z : Completion) :
    embed (val lift ◇ f ◇ u) ≤ z ↔ ∀ t, P t → embed (f ◇ quoteTree t) ≤ z := by
  classical
  rw [lift_def,Generate.all_le]
  constructor
  · intro k t a
    simpa only [each_at hu,ite_eq_left a] using k t
  intro k t
  rw [each_at hu]
  split
  · exact k t ‹_›
  exact Observation.Completion.embed_bot_le _

theorem lift_at {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (f z : Behavior) (witness : ∃ t, P t) (h : ∀ t, P t → f ◇ quoteTree t = z) :
    val lift ◇ f ◇ u = z := by
  apply embedding.injective
  change embed _ = embed _
  apply le_antisymm
  · exact (lift_le hu ..).mpr fun t k => (congrArg embed (h t k)).le
  obtain ⟨t,k⟩ := witness
  have a := (lift_le hu f _).mp le_rfl t k
  rwa [h t k] at a

/-! ## Substitution on classes -/

/-- A partial equivalence. The well-formed expressions are those related
to themselves. Equality need only be respected when both calls are valid. -/
structure Congruence (R : QuotedTree → QuotedTree → Prop) : Prop where
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  sub : ∀ {f x g y}, R f g → R x y → R (.node f x) (.node f x) →
    R (.node g y) (.node g y) → R (.node f x) (.node g y)

def Classifies (R : QuotedTree → QuotedTree → Prop) (p : Term) :=
  ∀ t, embed (val p ◇ quoteTree t) = row (R t)

variable {R : QuotedTree → QuotedTree → Prop} {p : Term}

theorem classify (h : Effective identityTree identityTree R) :
    ∃ p, Classifies R p := by
  obtain ⟨p,hp⟩ := profile_finite identityTree R identityTree h
  refine ⟨p,fun t => ?_⟩
  have v := hp t
  simp only [profile,identityTree,id_eq,exists_eq_left] at v
  exact v

/-- Read one raw candidate out of an entire class. -/
def verify (p : Term) := Expr.closeFin
  (.const matcher ⋆ v0 ⋆ (.const p ⋆ v1)).bindFin.bindFin

theorem classifies_iff :
    (∃ p, Classifies R p) ↔ Effective identityTree identityTree R := by
  refine ⟨?_,classify⟩
  rintro ⟨p,h⟩
  apply (effective_iff ..).mpr
  refine ⟨verify p,fun i j x t => ?_⟩
  have step (u v : Behavior) : val (verify p) ◇ u ◇ v = val matcher ◇ v ◇ (val p ◇ u) := by
    simp only [verify,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [Head.exact i j,app_value,app_value,step]
  change val matcher ◇ quoteTree t ◇ (val p ◇ quoteTree x) ≠ ⊥ ↔
    ∃ y, y = t ∧ R x y
  rw [match_at,exists_eq_left]
  exact read_row _ _ (p ▹ Q x) (h x)


theorem Classifies.eq (h : Classifies R p) (e : Congruence R)
    {x y : QuotedTree} (r : R x y) : val p ◇ quoteTree x = val p ◇ quoteTree y := by
  apply embedding.injective
  change embed _ = embed _
  rw [h,h,same]
  exact fun _ => ⟨e.trans (e.symm r),e.trans r⟩

def inner (f : Term) := Expr.closeFin
  (.const lift ⋆ (.const f ⋆ v0) ⋆ v1).bindFin.bindFin

def lift₂ (f : Term) := Expr.closeFin
  (.const lift ⋆ (.const (inner f) ⋆ v0) ⋆ v1).bindFin.bindFin

private theorem lift₂_at (f : Term) (u v : Behavior) :
    val (lift₂ f) ◇ u ◇ v = val lift ◇ (val (inner f) ◇ v) ◇ u := by
  simp only [lift₂,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

private theorem inner_at (f : Term) (v t : Behavior) :
    val (inner f) ◇ v ◇ t = val lift ◇ (val f ◇ t) ◇ v := by
  simp only [inner,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

def act (p : Term) := lift₂ (Generate.send ▹ p)

theorem Classifies.act_at (h : Classifies R p) (e : Congruence R)
    {f x : QuotedTree} (a : R f f) (b : R x x) (c : R (.node f x) (.node f x)) :
    val (act p) ◇ (val p ◇ quoteTree f) ◇ (val p ◇ quoteTree x) =
      val p ◇ quoteTree (.node f x) := by
  have bound (z : Completion) :
      embed (val (act p) ◇ (val p ◇ quoteTree f) ◇ (val p ◇ quoteTree x)) ≤ z ↔
        ∀ g, R f g → ∀ y, R x y → row (R (.node g y)) ≤ z := by
    simp only [act,lift₂_at,lift_le (h f),inner_at,lift_le (h x),app_value,
      Generate.send_apply,← quoteTree_node,h _]
  apply embedding.injective
  change embed _ = embed _
  rw [h]
  apply le_antisymm
  · rw [bound]
    intro g fg y xy
    rw [inclusion]
    intro t d
    exact e.trans (e.sub fg xy c (e.trans d (e.symm d))) d
  exact (bound _).mp le_rfl f a x b

/-! ## One extra observation makes application literal -/

/-- On any nonempty union of trees, this test selects the first branch. -/
def tag := Expr.closeFin
  (v0 ⋆ .const K ⋆ .const (K ▹ (K ▹ K))).bindFin

theorem tag_at (x : Behavior) : val tag ◇ x = x ◇ val K ◇ val (K ▹ (K ▹ K)) := by
  simp only [tag,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem tag_row {P : QuotedTree → Prop} {u : Behavior} (hu : embed u = row P)
    (h : ∃ t, P t) : val tag ◇ u = val K := by
  have one (t : QuotedTree) : quoteTree t ◇ val K ◇ val (K ▹ (K ▹ K)) = val K := by
    cases t
    · exact quotedLeaf_apply _ _
    rw [quoteTree_node_apply,app_value,app_value,k_apply,k_apply]
  rw [tag_at]
  apply embedding.injective
  change embed _ = embed _
  rw [← app_embed,← app_embed,hu,row,ExprQuotient.app_iSup_left,ExprQuotient.app_iSup_left]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [ExprQuotient.app_iSup_left,ExprQuotient.app_iSup_left]
    refine iSup_le fun _ => ?_
    change Observation.Completion.app (Observation.Completion.app (embed (quoteTree t)) _) _ ≤ _
    rw [app_embed,app_embed,one]
  obtain ⟨t,k⟩ := h
  refine le_iSup_of_le t ?_
  rw [ExprQuotient.app_iSup_left,ExprQuotient.app_iSup_left]
  refine le_iSup_of_le k ?_
  change _ ≤ Observation.Completion.app (Observation.Completion.app (embed (quoteTree t)) _) _
  rw [app_embed,app_embed,one]

/-- A single argument to read the class, shared across every type. -/
def key := K ▹ (K ▹ (K ▹ (K ▹ I)))

theorem key_tag : val tag ◇ (val key ◇ val key) = val (K ▹ I) := by
  simp only [tag_at,key,app_value,k_apply]

/-- When the argument has a class, apply at the class level and repack.
When it supplies the reserved selector, return the stored class. -/
def body (p : Term) := Expr.closeFin
  (.const tag ⋆ (v0 ⋆ .const key) ⋆ (v2 ⋆ (.const (act p) ⋆ v1 ⋆ (v0 ⋆ .const key))) ⋆ v1).bindFin.bindFin.bindFin

/-- Keep comparisons from normalizing the entire recursive evaluator. -/
opaque program (p : Term) : {t : Term // t = Term.leastFixedPoint ▹ body p} := ⟨_,rfl⟩

def pack (p : Term) := (program p).1

theorem pack_def (p : Term) : pack p = Term.leastFixedPoint ▹ body p := (program p).2

theorem unfold (p : Term) (c x : Behavior) :
    val (pack p) ◇ c ◇ x = val tag ◇ (x ◇ val key) ◇
      (val (pack p) ◇ (val (act p) ◇ c ◇ (x ◇ val key))) ◇ c := by
  have u : val (pack p) = val (body p) ◇ val (pack p) := by
    rw [pack_def,app_value,leastFixedPoint_apply]
    exact fixed_unfold _
  conv_lhs => rw [u]
  simp only [body,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem read (p : Term) (c : Behavior) : val (pack p) ◇ c ◇ val key = c := by
  rw [unfold,key_tag,app_value,k_apply,Behavior.identity_apply]

def code (p : Term) (t : QuotedTree) := pack p ▹ (p ▹ Q t)

theorem code_at (p : Term) (t : QuotedTree) :
    val (code p t) = val (pack p) ◇ (val p ◇ quoteTree t) := by
  rw [code,app_value,app_value]
  rfl

theorem Classifies.apply (h : Classifies R p) (e : Congruence R)
    {f x : QuotedTree} (a : R f f) (b : R x x) (c : R (.node f x) (.node f x)) :
    val (code p f) ◇ val (code p x) = val (code p (.node f x)) := by
  rw [code_at,code_at,code_at,unfold,read,tag_row (h x) ⟨x,b⟩,k_apply,h.act_at e a b c]

theorem Classifies.order (h : Classifies R p) (e : Congruence R)
    {x y : QuotedTree} (a : R x x) : val (code p x) ≤ val (code p y) ↔ R x y := by
  rw [code_at,code_at]
  constructor
  · intro k
    have m := app_mono k (le_refl (val key))
    rw [read,read,← embed_le_iff,h,h,inclusion] at m
    exact e.symm (m x a)
  intro k
  rw [h.eq e k]

theorem Classifies.equal (h : Classifies R p) (e : Congruence R)
    {x y : QuotedTree} (a : R x x) : val (code p x) = val (code p y) ↔ R x y := by
  refine ⟨fun k => (h.order e a).mp k.le,fun k => ?_⟩
  rw [code_at,code_at,h.eq e k]

/-- Check equality using a single program on two translated inputs. -/
def compare := Expr.closeFin
  (.const lift ⋆ (.const (Term.c ▹ matcher) ⋆ (v0 ⋆ .const key)) ⋆
    (v1 ⋆ .const key)).bindFin.bindFin

theorem compare_at (f x : Behavior) :
    val compare ◇ f ◇ x = val lift ◇ (val Term.c ◇ val matcher ◇ (x ◇ val key)) ◇ (f ◇ val key) := by
  simp only [compare,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem Classifies.compare_at (h : Classifies R p) (e : Congruence R)
    {x y : QuotedTree} (a : R x x) [Decidable (R x y)] :
    val compare ◇ val (code p x) ◇ val (code p y) = if R x y then val I else ⊥ := by
  classical
  rw [Action.compare_at,code_at,code_at,read,read]
  apply lift_at (h x) _ _ ⟨x,a⟩
  intro t k
  have flip (u v w : Behavior) : val Term.c ◇ u ◇ v ◇ w = u ◇ w ◇ v := Algebra.c_apply _ _ _
  rw [flip]
  rw [inspect (h y)]
  have d : R y t ↔ R x y := ⟨fun j => e.trans k (e.symm j),fun j => e.trans (e.symm j) k⟩
  simp only [d]

open Observation.Completion.Reflection.Work hiding embed

theorem Classifies.test (h : Classifies R p) (e : Congruence R)
    {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) {x y : QuotedTree} (a : R x x) :
    Proves s (.nle (compare ▹ code p x ▹ code p y) BOT) ↔ R x y := by
  classical
  rw [Head.exact i j,app_value,app_value,h.compare_at e a]
  split
  · exact iff_of_true identity_ne_bot ‹_›
  simp_all only [ne_eq,not_true_eq_false]

/-! ## Checking a goal and an offered proof after independent erasures

The two relations may differ. A program using the quotient can verify
exactly those effective judgments stable under changing either spelling.
Proof search without an offered proof needs only goal invariance.
-/

section
variable {U P : QuotedTree → QuotedTree → Prop} {q d : Term}

/-- Run a checker on one representative of each input at a time. -/
def check (d : Term) := Expr.closeFin
  (.const (lift₂ d) ⋆ (v1 ⋆ .const key) ⋆ (v0 ⋆ .const key)).bindFin.bindFin

def Stable (R U P : QuotedTree → QuotedTree → Prop) :=
  ∀ ⦃x y u v⦄, R x u → U y v → P u v → P x y

def Checks (R U P : QuotedTree → QuotedTree → Prop) (p q c : Term) :=
  ∀ {s : Bundle}, Head.rules ⊆ s → Certified s →
    ∀ x y, R x x → U y y → (Proves s (.nle (c ▹ code p x ▹ code q y) BOT) ↔ P x y)

private theorem raw (k : Verifies identityTree identityTree P d) (x y : QuotedTree) :
    val d ◇ quoteTree x ◇ quoteTree y ≠ ⊥ ↔ P x y := by
  have a := k.check (s := Head.rules) (fun _ z => z) Head.certified x y
  rw [Head.exact (fun _ z => z) Head.certified,app_value,app_value] at a
  exact a

/-- Without stability, success means some equivalent request succeeds.
This also describes rejection on invalid inputs. -/
theorem check_iff (h : Classifies R p) (l : Classifies U q)
    (k : Verifies identityTree identityTree P d)
    {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (x y : QuotedTree) :
    Proves s (.nle (check d ▹ code p x ▹ code q y) BOT) ↔
      ∃ a, R x a ∧ ∃ b, U y b ∧ P a b := by
  have run (u v : Behavior) :
      val (check d) ◇ u ◇ v = val (lift₂ d) ◇ (u ◇ val key) ◇ (v ◇ val key) := by
    simp only [check,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  simp only [Head.exact i j,app_value,run,code_at,read,lift₂_at,lift_live (h x),inner_at,
    lift_live (l y),raw k]

theorem checks_iff (h : Classifies R p) (l : Classifies U q)
    (e : Congruence R) (a : Congruence U) (eff : Effective identityTree identityTree P) :
    (∃ c, Checks R U P p q c) ↔ Stable R U P := by
  constructor
  · rintro ⟨c,k⟩ x y u v xu yv ok
    have m := k (s := Head.rules) (fun _ z => z) Head.certified
    have b := m x y (e.trans xu (e.symm xu)) (a.trans yv (a.symm yv))
    have t := (m u v (e.trans (e.symm xu) xu) (a.trans (a.symm yv) yv)).mpr ok
    apply b.mp
    rw [Head.exact (fun _ z => z) Head.certified,app_value,app_value,code_at,code_at] at t ⊢
    rwa [h.eq e xu,l.eq a yv]
  intro stable
  obtain ⟨d,k⟩ := build_verifier _ _ _ eff
  refine ⟨check d,fun i j x y hx hy => (check_iff h l k i j x y).trans ?_⟩
  exact ⟨fun ⟨_,r,_,t,b⟩ => stable r t b,fun b => ⟨x,hx,y,hy,b⟩⟩

/-- Search first. No classifier or canonical form for proofs is required. -/
def find (d : Term) := Expr.closeFin
  (.const lift ⋆ .const (search d) ⋆ (v0 ⋆ .const key)).bindFin

theorem find_iff (h : Classifies R p) (k : Verifies identityTree identityTree P d)
    {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (x : QuotedTree) :
    Proves s (.nle (find d ▹ code p x) BOT) ↔ ∃ a, R x a ∧ ∃ b, P a b := by
  have run (u : Behavior) :
      val (find d) ◇ u = val lift ◇ val (search d) ◇ (u ◇ val key) := by
    simp only [find,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  simp only [Head.exact i j,app_value,run,code_at,read,lift_live (h x),
    search,comp_apply,Generate.live,raw k]

/-- On goals alone the maximal allowed erasure can be coarser.
It is enough to preserve the existence of a proof, in either direction. -/
theorem finds_iff (h : Classifies R p) (e : Congruence R)
    (eff : Effective identityTree identityTree P) :
    Observable (fun x : {t // R t t} => code p x.val) (fun x => ∃ b, P x.val b) ↔
      ∀ ⦃x y⦄, R x y → (∃ b, P y b) → ∃ b, P x b := by
  constructor
  · rintro ⟨c,k⟩ x y xy ok
    have m := k (s := Head.rules) (fun _ z => z) Head.certified
    have t := (m ⟨y,e.trans (e.symm xy) xy⟩).mpr ok
    apply (m ⟨x,e.trans xy (e.symm xy)⟩).mp
    simp only [Head.exact (fun _ z => z) Head.certified,app_value,code_at] at t ⊢
    rwa [h.eq e xy]
  intro stable
  obtain ⟨d,k⟩ := build_verifier _ _ _ eff
  refine ⟨find d,fun i j x => (find_iff h k i j x.val).trans ?_⟩
  exact ⟨fun ⟨_,r,b⟩ => stable r b,fun b => ⟨x.val,x.property,b⟩⟩

/-- Derive enumerability of the equality relation from a checker on
pairs with supplied proof bodies. Rejected inputs are included. -/
theorem from_checker (k : Verifies identityTree identityTree P d)
    (spec : ∀ x y, R x y ↔ ∃ w, P (.node x y) w) :
    Effective identityTree identityTree R := by
  apply (effective_iff ..).mpr
  refine ⟨curry (search d),fun i j x y => ?_⟩
  have m := (k.search i j (.node x y)).trans (spec x y).symm
  rw [Head.exact i j,app_value,app_value,curry_apply]
  rw [Head.exact i j,app_value] at m
  change _ ↔ ∃ z, z = y ∧ R x z
  rw [exists_eq_left]
  exact m

end

/-- The same finite compiler supplies order, application and proof search.
No claim about a particular source theory's effectiveness is implicit. -/
theorem realize (e : Congruence R) (h : Effective identityTree identityTree R) :
    ∃ q : Term,
      (∀ x y, R x x → (val (q ▹ Q x) ≤ val (q ▹ Q y) ↔ R x y)) ∧
      (∀ x y, R x x → (val (q ▹ Q x) = val (q ▹ Q y) ↔ R x y)) ∧
      (∀ f x, R f f → R x x → R (.node f x) (.node f x) →
        val (q ▹ Q f ▹ (q ▹ Q x)) = val (q ▹ Q (.node f x))) ∧
      ∀ {s : Bundle}, Head.rules ⊆ s → Certified s → ∀ x y, R x x →
        (Proves s (.nle (compare ▹ (q ▹ Q x) ▹ (q ▹ Q y)) BOT) ↔ R x y) := by
  obtain ⟨p,k⟩ := classify h
  have b (x : QuotedTree) : val ((pack p).comp p ▹ Q x) = val (code p x) := by
    rw [app_value,comp_apply,code_at]
    rfl
  refine ⟨(pack p).comp p,?_,?_,?_,?_⟩
  · intro x y a
    rw [b,b,k.order e a]
  · intro x y a
    rw [b,b,k.equal e a]
  · intro f x a d c
    rw [app_value,b,b,b,k.apply e a d c]
  intro s i j x y a
  rw [Head.exact i j,app_value,app_value,b,b]
  simpa only [Head.exact i j,app_value] using k.test e i j (y := y) a

/-- For an enumerable partial equivalence, compatibility on pairs of
valid calls is necessary and sufficient for literal application. A call
outside the domain need not be sent to a distinguished error value. -/
theorem literal_iff (eff : Effective identityTree identityTree R)
    (symm : ∀ {x y}, R x y → R y x) (trans : ∀ {x y z}, R x y → R y z → R x z) :
    Congruence R ↔ ∃ q : Term,
      (∀ x y, R x x → R y y → (val (q ▹ Q x) = val (q ▹ Q y) ↔ R x y)) ∧
      ∀ f x, R f f → R x x → R (.node f x) (.node f x) →
        val (q ▹ Q f ▹ (q ▹ Q x)) = val (q ▹ Q (.node f x)) := by
  constructor
  · intro e
    obtain ⟨q,_,k,a,_⟩ := realize e eff
    exact ⟨q,fun x y h _ => k x y h,a⟩
  rintro ⟨q,k,a⟩
  refine ⟨symm,trans,?_⟩
  intro f x g y fg xy fx gy
  have ff := trans fg (symm fg)
  have gg := trans (symm fg) fg
  have xx := trans xy (symm xy)
  have yy := trans (symm xy) xy
  apply (k _ _ fx gy).mp
  rw [← a _ _ ff xx fx,← a _ _ gg yy gy,app_value,app_value (q ▹ Q g),
    (k _ _ ff gg).mpr fg,(k _ _ xx yy).mpr xy]

end Hstar.KernelQuote.Action
