module

public import Hstar.KernelRun.JointSearch
import Hstar.Oracle.CompletedLimits

/-! # Represent a gap in a signed theory by a gap about two programs

One comparison with divergence represents precisely two disjoint
semidecidable predicates. Search for either proof, also watching for
deductions about the test itself. A deduction whose discovery would
invalidate it cannot win the search in a sound theory.
-/

@[expose] public section
namespace Hstar.KernelRun.GuardedEquality

open KernelQuote FiniteSearch JointSearch
open Observation (Behavior)
open Observation.Completion.Reflection.Work
open Transport (code applyCode)
local infixl:70 " ▹ " => Term.app
local notation "Q" => Term.quoteTree
local notation "I" => Term.identity
local notation "BOT" => Term.bottom
local notation "val" => (Algebra.denote (D := Behavior))

/-! ## A term can pass its own syntax to a program -/

def applyTree {α : Type} (x y : Expr α) :=
  Expr.app (.app (.const .quotedNode) (.app (.app (.const .quotedNode) x) y)) (.const .k)

/-- Compute the code of the quotation of an arbitrary tree. -/
def copyStep : Term :=
  let r := Expr.var (α := Option (Option (Option (Option Empty)))) (some (some (some none)))
  let recode := fun x => Expr.app r (.var x)
  let node := applyTree (applyTree (.const (Q (code .quotedNode))) (recode (some none))) (recode none)
  let walk := Expr.app (.app (.var none) (.const (Q (code .k)))) node.abstract.abstract
  walk.abstract.abstract.close

private theorem liftCode {p q : Term} {a b : QuotedTree}
    (i : Reduces p (Q a)) (j : Reduces q (Q b)) :
    Reduces (.quotedNode ▹ (.quotedNode ▹ p ▹ q) ▹ .k) (Q (applyCode a b)) :=
  (((i.app_right _).app j).app_right _).app_left _

def copy := recur copyStep

theorem copy_run (t : QuotedTree) : Reduces (copy ▹ Q t) (Q (code (Q t))) := by
  induction t with
  | leaf =>
    refine ((FiniteSearch.unfold _).app_left _).trans ((Expr.abstract_apply_two ..).trans ?_)
    exact .single (.k ..)
  | node a b i j =>
    refine ((FiniteSearch.unfold _).app_left _).trans ((Expr.abstract_apply_two ..).trans ?_)
    refine (node_step ..).trans (((Expr.abstract_apply ..).app_left _).trans
      ((Expr.abstract_apply ..).trans ?_))
    exact liftCode (liftCode .refl i) j

/-- The code of f applied to the quotation of its own code. -/
def diagonal :=
  let x := Expr.var (α := Option Empty) none
  Expr.close (applyTree x (.app (.const copy) x)).abstract

def fix (g : Term) :=
  let f := g.comp diagonal
  f ▹ Q (code f)

theorem fix_run (g : Term) : Reduces (fix g) (g ▹ Q (code (fix g))) :=
  (Hstar.b_apply ..).trans (Reduces.app_right _ ((Expr.abstract_apply _ Empty.elim _).trans
    (liftCode .refl (copy_run _))))

/-! ## Include a finite list of observations about the test itself -/

variable (m : Machine) (p n : Claim) (a : List Native.Atom)

/-- Variable zero denotes the compiled test. Additional variables
range over all programs and are supplied by the proof search. -/
def seen (r : Native.Atom) (z : Term) (σ : Nat → Term) := r.eval (Nat.casesOn · z σ)

def select : List Native.Atom → Reg
  | [] => Reg.input.left.left.right
  | r :: rs => .branch Reg.input.right
      (.atInput (.pair Reg.input.left.left.left Reg.input.left.right) (Native.ask r.reg))
      (.atInput (.pair Reg.input.left Reg.input.right.right) (select rs))

def observation (r : Native.Atom) (z : Term) (d : QuotedTree) :=
  (Native.ask r.reg).get (.node (code z) d)

theorem select_iff (z : Term) (d : QuotedTree) (B : QuotedTree → Prop) :
    let env := QuotedTree.node (.node (code z) (Native.evidence n)) d
    (∃ i, B ((select a).get (.node env i))) ↔
    B (Native.evidence n) ∨ ∃ r ∈ a, B (observation r z d) := by
  intro env
  induction a with
  | nil => simp [select, Reg.get,left,right,env,show Nonempty QuotedTree from ⟨.leaf⟩]
  | cons r rs ih =>
    have yes : (select (r :: rs)).get (.node env .leaf) = observation r z d := by
      simp [select,Reg.get,right,Reg.atInput_spec,left,env,observation]
    have more (x i : QuotedTree) : (select (r :: rs)).get (.node env (.node x i)) =
        (select rs).get (.node env i) := by
      simp [select,Reg.get,right,Reg.atInput_spec,left]
    rw [show (∃ i, B ((select (r :: rs)).get (.node env i))) ↔
        B (observation r z d) ∨ ∃ i, B ((select rs).get (.node env i)) from by
      constructor
      · rintro ⟨_|⟨x,i⟩,k⟩
        · exact .inl (yes ▸ k)
        exact .inr ⟨i,more x i ▸ k⟩
      rintro (k|⟨i,k⟩)
      · exact ⟨.leaf,yes.symm ▸ k⟩
      exact ⟨.node .leaf i,(more .leaf i).symm ▸ k⟩,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact or_left_comm

def alternate : Machine :=
  let w := Reg.input.right
  let env := Reg.pair Reg.input.left w.right.left
  let goal := Reg.atInput (.pair env w.left) (select a)
  ⟨Reg.atInput (.pair goal w.right.right) m.init, m.loop⟩

def accepts (g : QuotedTree) := ∃ t, m.Accepts (.node g t)

theorem either (z : Term) :
    (∃ t, (alternate m a).Accepts (.node (.node (code z) (Native.evidence n)) t)) ↔
    accepts m (Native.evidence n) ∨ ∃ r ∈ a, ∃ d, accepts m (observation r z d) := by
  let env := QuotedTree.node (code z) (Native.evidence n)
  suffices (∃ t, (alternate m a).Accepts (.node env t)) ↔
      ∃ d i, accepts m ((select a).get (.node (.node env d) i)) by
    rw [this]
    simp only [env, select_iff n a z _ (accepts m)]
    exact ⟨fun ⟨d,h⟩ => h.imp_right fun ⟨r,u,k⟩ => ⟨r,u,d,k⟩,
      fun h => h.elim (fun k => ⟨.leaf,.inl k⟩) fun ⟨r,u,d,k⟩ => ⟨d,.inr ⟨r,u,k⟩⟩⟩
  simp only [accepts,Machine.Accepts,alternate,Reg.atInput_spec,Reg.get,right,left]
  exact ⟨fun ⟨t,k⟩ => ⟨left (right t),left t,right (right t),k⟩,
    fun ⟨d,i,t,k⟩ => ⟨.node i (.node d t),k⟩⟩

/-- The driver receives its own code and a pair of quoted goals.
Only the two goals vary when compiling against a fixed theory. -/
def driver :=
  let x := Expr.var (α := Option (Option Empty)) (some none)
  let d := Expr.var (α := Option (Option Empty)) none
  let self := applyTree x (.app (.const copy) d)
  let prepare := fun u : Machine => fun goal => Expr.app (.const (.b ▹ u.boot))
    (.app (.const .quotedNode) goal)
  let pos := prepare m (.app (.app d (.const .k)) (.const .k))
  let neg := prepare (alternate m a) (.app (.app (.const .quotedNode) self)
    (.app (.app d (.const .k)) (.const (.k ▹ I))))
  Expr.close (Expr.app (.app (.const (engine m.loop)) pos) neg).abstract.abstract

def guard := fix (driver m a) ▹ Q (.node (Native.evidence p) (Native.evidence n))

theorem guard_run :
    let z := guard m p n a
    Reduces z (test m.loop (input m (Native.evidence p))
      (input (alternate m a) (.node (code z) (Native.evidence n)))) := by
  refine ((fix_run _).app_left _).trans ((Expr.abstract_apply_two ..).trans ?_)
  let g := Q (Native.evidence p)
  let h := Q (Native.evidence n)
  have pre := KernelQuote.left g h
  have post := KernelQuote.right g h
  have self := liftCode (a := code (fix (driver m a))) .refl
    (copy_run (.node (Native.evidence p) (Native.evidence n)))
  have right := (self.app_right .quotedNode).app post
  exact ((((pre.app_right _).app_right _).app_right _).app
    ((right.app_right _).app_right _)).trans (engine_run ..)

/-- If winning the alternative search invalidates the extra observation,
then a proof of that observation can only come with a positive answer. -/
theorem guard_spec
    (P N : Prop) (watch : Term → Prop)
    (hp : (∃ t, m.Accepts (.node (Native.evidence p) t)) ↔ P)
    (hn : (∃ t, m.Accepts (.node (Native.evidence n) t)) ↔ N)
    (ha : ∀ z, (∃ r ∈ a, ∃ d, accepts m (observation r z d)) ↔ watch z)
    (safe : P → ¬ N)
    (blocks : ∀ z, val z ≠ ⊥ → ¬ watch z) :
    let z := guard m p n a
    (P → Reduces z BOT) ∧ (val z ≠ ⊥ ↔ N) ∧ (watch z → P) := by
  let z := guard m p n a
  have l := input_run m (Native.evidence p)
  have r := input_run (alternate m a) (.node (code z) (Native.evidence n))
  have neg := (either m n a z).trans (or_congr hn (ha z))
  rcases outcome l r m.loop (guard_run m p n a) hp neg with ⟨d,k⟩|⟨v,k⟩|⟨e,u,v⟩
  · have e : val z = ⊥ := (Algebra.reduces_sound d).trans Behavior.denote_bottom
    exact ⟨fun _ => d,iff_of_false (fun h => h e) (safe k),fun _ => k⟩
  · have b := blocks z v
    have t := k.resolve_right b
    exact ⟨fun h => (safe h t).elim,iff_of_true v t,fun h => (b h).elim⟩
  exact ⟨fun h => (u h).elim,iff_of_false (fun k => k e) (not_or.mp v).1,
    fun h => (v (.inr h)).elim⟩

/-- Recompile against the target law list. The blocked observations may
refer to the output program via variable zero. -/
def compile (l : List Native.Law) (p n : Claim) (a : List Native.Atom) :=
  guard (Horn.checker (Native.compile l)) p n a

variable {l : List Native.Law}
local notation "Der" => Proves (Native.base l)

private theorem checked (r : Native.Atom) (z : Term) :
    (∃ d, accepts (Horn.checker (Native.compile l)) (observation r z d)) ↔
    ∃ σ, Der (seen r z σ) := by
  simp only [accepts,Horn.complete]
  constructor
  · rintro ⟨d,h⟩
    let c := QuotedTree.node (code z) d
    let e := Native.assignment (fun _ => Term.k) c
    have eq : e = (Nat.casesOn · z (fun i => e (i+1))) := by
      funext i
      cases i with
      | zero => exact Native.read_code _ _
      | succ => rfl
    refine ⟨fun i => e (i+1),?_⟩
    have u : Der (r.eval e) := (Native.ask_good _ _ c r).mp
      (Native.generalize_proof h (fun _ => Term.k))
    exact eq ▸ u
  rintro ⟨σ,h⟩
  let ρ : Nat → Term := (Nat.casesOn · z σ)
  refine ⟨Native.pack r.width (fun i => code (σ i)),?_⟩
  have eq : observation r z (Native.pack r.width (fun i => code (σ i))) =
      Native.evidence (seen r z σ) :=
    congrArg (QuotedTree.node .leaf) (r.reg_pack ρ (Nat.le_succ _))
  rw [eq]
  exact Native.encode h

theorem represents (safe : Der p → ¬ Der n)
    (blocks : ∀ z, val z ≠ ⊥ → ∀ r ∈ a, ∀ σ, ¬ Der (seen r z σ)) :
    let z := compile l p n a
    (Der p → Reduces z BOT) ∧ (val z ≠ ⊥ ↔ Der n) ∧
      ∀ r ∈ a, ∀ σ, Der (seen r z σ) → Der p := by
  let c := Horn.checker (Native.compile l)
  have check (u : Claim) : accepts c (Native.evidence u) ↔ Der u :=
    (Horn.complete _ _).trans (Native.has_iff ..)
  have j := guard_spec c p n a _ _ (fun z => ∃ r ∈ a, ∃ σ, Der (seen r z σ))
    (check p) (check n) (fun _ => exists_congr fun r => and_congr_right fun _ => checked r _)
    safe (fun z h ⟨r,i,σ,d⟩ => blocks z h r i σ d)
  exact ⟨j.1,j.2.1,fun r i σ h => j.2.2 ⟨r,i,σ,h⟩⟩

/-! ## Positive and negative derivability at bottom -/

def zero : Native.Atom := .eq (.var 0) (.const BOT)

def below : Native.Atom := .le (.var 0) (.const BOT)

/-- A single term for two independent goals. -/
def pair (l : List Native.Law) (p n : Claim) := compile l p n [zero,below]

/-- Equality and non-inclusion carry the two sides exactly. The tiny
computation core need not even know reflexivity of order at BOT. -/
theorem pair_spec (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    (safe : Der p → ¬ Der n) :
    let z := pair l p n
    (Der (.eq z BOT) ↔ Der p) ∧ (Der (.nle z BOT) ↔ Der n) ∧
    (Der (.le z BOT) ↔ Der p ∧ Der (.le BOT BOT)) := by
  have blocked (z : Term) (h : val z ≠ ⊥) : ∀ r ∈ [zero,below], ∀ σ, ¬ Der (seen r z σ) := by
    have u := ((Head.exact i j z).mpr h).sound j
    intro r b σ d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl
    · exact u (Eq.le (d.sound j))
    exact u (d.sound j)
  have k := represents p n _ safe blocked
  have eq (t : Der p) : Der (.eq (pair l p n) BOT) := Spine.reduce (Head.basic i) (k.1 t)
  refine ⟨⟨k.2.2 zero (.head _) (fun _ => BOT),eq⟩,(Head.exact i j _).trans k.2.1,?_⟩
  constructor
  · intro d
    have t := k.2.2 below (.tail _ (.head _)) (fun _ => BOT) d
    exact ⟨t,.le d (eq t) (.refl _)⟩
  exact fun ⟨t,d⟩ => .le d (.symm (eq t)) (.refl _)

/-! ## One uniform program on the original quoted input -/

open Domain PartrecCompiler

def query (f : Term) : Expr (Option Empty) :=
  let x := applyTree (.const (Q (code f))) (.app (.const copy) (.var none))
  let pair := Expr.app (.app (.const .quotedNode) x) (.const (Q (code BOT)))
  let atom := Expr.app (.const (.quotedNode ▹ Q (TreeCode.nat 2))) pair
  .app (.const (.quotedNode ▹ Q .leaf)) atom

def goal (f : Term) (t : QuotedTree) := Claim.nle (f ▹ Q t) BOT

theorem query_run (f : Term) (t : QuotedTree) :
    Reduces ((query f).eval (Expr.extend Empty.elim (Q t))) (Q (Native.evidence (goal f t))) :=
  ((((liftCode .refl (copy_run t)).app_right _).app_left _).app_right _).app_right _

/-- The caller supplies the original datum only. The two semidecision
procedures and the target theory are fixed in the compiled program. -/
def uniform (l : List Native.Law) (f g : Term) :=
  let base := fix (driver (Horn.checker (Native.compile l)) a)
  Expr.close (Expr.app (.const base) (.app (.app (.const .quotedNode) (query f)) (query g))).abstract

theorem uniform_run (l : List Native.Law) (f g : Term) (t : QuotedTree) :
    Reduces (uniform a l f g ▹ Q t) (compile l (goal f t) (goal g t) a) :=
  (Expr.abstract_apply _ Empty.elim _).trans
    ((((query_run f t).app_right _).app (query_run g t)).app_right _)

variable {α : Type}

theorem uniform_spec (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    (f g : Term) (t : QuotedTree)
    (safe : Der (goal f t) → ¬ Der (goal g t)) :
    let z := uniform [zero,below] l f g ▹ Q t
    (Der (.eq z BOT) ↔ Der (goal f t)) ∧ (Der (.nle z BOT) ↔ Der (goal g t)) := by
  have e := Spine.reduce (Head.basic i) (uniform_run [zero,below] l f g t)
  have k := pair_spec _ _ i j safe
  exact ⟨⟨fun d => k.1.mp (e.symm.trans d),fun d => e.trans (k.1.mpr d)⟩,
    ⟨fun d => k.2.1.mp (.nle d e (.refl _)),fun d => .nle (k.2.1.mpr d) e.symm (.refl _)⟩⟩

/-- Exact expressiveness of one signed comparison with BOT, relative to
any fixed sound finite presentation containing the computation rules. -/
theorem pair_iff (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    (c : Codec α) (P N : α → Prop) :
    (∃ u : Term, ∀ x, (Der (.eq (u ▹ c.term x) BOT) ↔ P x) ∧
      (Der (.nle (u ▹ c.term x) BOT) ↔ N x)) ↔
    EnumerableOn c.term P ∧ EnumerableOn c.term N ∧ ∀ x, P x → ¬ N x := by
  constructor
  · rintro ⟨u,k⟩
    have d : EffectiveTerms QLess.decodeSyntax :=
      Computable.id.of_eq fun x => (QLess.encode_decodeSyntax x).symm
    have h := (fixed u).ap d
    refine ⟨⟨_,h.equations (fixed BOT) l,fun x => ?_⟩,
      ⟨_,h.separations (fixed BOT) l,fun x => ?_⟩,
      fun t a b => ((k t).2.mpr b).sound j (Eq.le (((k t).1.mpr a).sound j))⟩
    · rw [QLess.decode_encodeSyntax,(k x).1]
    rw [QLess.decode_encodeSyntax,(k x).2]
  rintro ⟨m,r,d⟩
  obtain ⟨f,u⟩ := compile_observation c P m
  obtain ⟨g,v⟩ := compile_observation c N r
  refine ⟨uniform [zero,below] l f g,fun x => ?_⟩
  have k := uniform_spec i j f g (c.put x)
    (fun a b => d x ((u i j x).mp a) ((v i j x).mp b))
  exact ⟨k.1.trans (u i j x),k.2.trans (v i j x)⟩

/-! ## A pair of goals for the original replay checker -/

def project (b : Bool) :=
  Expr.close (Expr.app (.app (.var none) (.const .k)) (.const (Cases.bool.lit b))).abstract

theorem project_run (x y : QuotedTree) (b : Bool) :
    Reduces (project b ▹ Q (.node x y)) (if b then Q x else Q y) := by
  refine (Expr.abstract_apply _ Empty.elim _).trans ?_
  cases b
  · exact KernelQuote.right ..
  exact KernelQuote.left ..

/-- One comparison for both sides of any disjoint pair of replay goals.
No proof of disjointness is passed to the compiled term. -/
theorem replay (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (driver_ok : Executable (Wire.driver sig env fuel depth)) :
    ∃ u : Term, ∀ x y : Program,
      let yes := ∃ w, Accepted sig env fuel depth x w
      let no := ∃ w, Accepted sig env fuel depth y w
      let z := u ▹ (program.pair program).term (x,y)
      (yes → ¬ no) → (Der (.eq z BOT) ↔ yes) ∧ (Der (.nle z BOT) ↔ no) := by
  obtain ⟨f,h⟩ := KernelRun.uniform sig env fuel depth driver_ok
  let look := fun b => (search f).comp (project b)
  refine ⟨uniform [zero,below] l (look true) (look false),fun x y safe => ?_⟩
  let t := QuotedTree.node (program.put x) (program.put y)
  have step (b : Bool) : Der (goal (look b) t) ↔
      ∃ w, Accepted sig env fuel depth (if b then x else y) w := by
    have d : Reduces (look b ▹ Q t) (search f ▹ program.term (if b then x else y)) := by
      refine (Hstar.b_apply ..).trans (Reduces.app_right _ ?_)
      simpa only [apply_ite,Codec.term] using project_run (program.put x) (program.put y) b
    have e := Spine.reduce (Head.basic i) d
    exact Iff.trans ⟨fun k => Proves.nle k e (.refl BOT),fun k => Proves.nle k e.symm (.refl BOT)⟩
      (h.search i j _)
  have k := uniform_spec i j (look true) (look false) t
    (fun a b => safe ((step true).mp a) ((step false).mp b))
  exact ⟨k.1.trans (step true),k.2.trans (step false)⟩

open Signed in
/-- The same native equation measures two different questions. The
negative evidence controls truth. Positive evidence controls whether
adding that true equation preserves all deductions. -/
theorem conservative_iff (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    (safe : Der p → ¬ Der n) :
    let z := pair l p n
    (val z = ⊥ ↔ ¬ Der n) ∧
      (Conservative (Native.base l) [assume (.eq z BOT)] ↔ Der p) := by
  have k := pair_spec p n i j safe
  refine ⟨?_,conservative_assume.trans k.1⟩
  rw [← k.2.1,Head.exact i j]
  exact not_not.symm

open Signed in
/-- A concrete strict extension for each fixed sound finite presentation.
Changing the presentation changes the witness. -/
theorem gap (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l)) :
    let z := pair l (.nle BOT BOT) (.nle BOT BOT)
    val z = ⊥ ∧ ¬ Der (.le z BOT) ∧ ¬ Der (.nle z BOT) ∧
      ¬ Conservative (Native.base l) [assume (.eq z BOT)] := by
  have no : ¬ Der (.nle BOT BOT) := fun h => h.sound j le_rfl
  have k := pair_spec (.nle BOT BOT) (.nle BOT BOT) i j (fun _ => no)
  have e := conservative_iff (.nle BOT BOT) (.nle BOT BOT) i j (fun _ => no)
  exact ⟨e.1.mpr no,fun h => no (k.2.2.mp h).1,fun h => no (k.2.1.mp h),fun h => no (e.2.mp h)⟩

open Signed in
/-- A single success test for theoremhood can survive the addition
of a true ground fact exactly when adding it is conservative. -/
theorem reuse_iff (i : Head.rules ⊆ Native.base l) (j : Certified (Native.base l))
    {a : Claim} (ok : a.True) :
    let t := Native.base l ++ [assume a]
    (∃ u : Term, ∀ b, let q := Claim.nle (u ▹ Q (Native.evidence b)) BOT
      (Der q ↔ Der b) ∧ (Proves t q ↔ Proves t b)) ↔
    Conservative (Native.base l) [assume a] := by
  let t := Native.base l ++ [assume a]
  have it : Head.rules ⊆ t := fun _ h => List.mem_append_left _ (i h)
  have jt : Certified t := j.append (assumed (l := [a])
    (by simp [ok]))
  constructor
  · rintro ⟨u,h⟩
    have d : Proves t a := given (l := [a]) _ (.head _)
    exact conservative_assume.mpr ((h a).1.mp ((Head.exact i j _).mpr
      ((Head.exact it jt _).mp ((h a).2.mpr d))))
  intro k
  exact ⟨search (Horn.checker (Native.compile l)).check,fun b =>
    ⟨Native.search i j l b,(Native.search it jt l b).trans (k _ (List.Subset.refl _) b).symm⟩⟩

/-! ## One pattern covers every program context -/

namespace Mask
open Domain
open Observation.Completion
open DataTerms (value value_app)
local infixl:70 " ⋆ " => Expr.app

def fill (z x : Term) := Term.j ▹ (.div ▹ z) ▹ x

/-- When the test succeeds both arguments become TOP, so this observation
is invalid for every choice of context and payloads. -/
def probe : Native.Atom :=
  let atArg := fun i => Expr.app (.var 1) (.const .j ⋆ (.const .div ⋆ .var 0) ⋆ .var i)
  .nle (atArg 2) (atArg 3)

def key (l : List Native.Law) (p n : Claim) := compile l p n [probe]

variable {p n}
variable (i : Native.base JointSearch.laws ⊆ Native.base l) (j : Certified (Native.base l))
  (safe : Proves (Native.base l) p → ¬ Proves (Native.base l) n)
include i j safe

theorem spec :
    (Der p → Reduces (key l p n) BOT) ∧ (val (key l p n) ≠ ⊥ ↔ Der n) ∧
    ∀ c x y : Term, Der (.nle (c ▹ fill (key l p n) x) (c ▹ fill (key l p n) y)) → Der p := by
  have block (z : Term) (h : val z ≠ ⊥) : ∀ r ∈ [probe], ∀ σ, ¬ Der (seen r z σ) := by
    intro r k σ d
    cases List.mem_singleton.mp k
    have e (x : Term) : Der (.eq (fill z x) .top) := Exclusion.excluded (core i) j z x h
    have eq := Proves.ap (.refl (σ 0)) ((e (σ 1)).trans (e (σ 2)).symm)
    exact d.sound j (Eq.le (eq.sound j))
  have k := represents p n [probe] safe block
  exact ⟨k.1,k.2.1,fun c x y => k.2.2 probe (.head _) (Spine.args c x y)⟩

attribute [local irreducible] key

/-- Signed observations factor into an ordinary deduction on the payloads
and a source proof permitting the observation. -/
theorem contextual (c x y : Term) :
    Der (.nle (c ▹ fill (key l p n) x) (c ▹ fill (key l p n) y)) ↔
      Der p ∧ Der (.nle (c ▹ x) (c ▹ y)) := by
  have k := spec i j safe
  have e (h : Der p) (t : Term) := Proves.ap (.refl c) (reset i (k.1 h) t)
  exact ⟨fun d => let h := k.2.2 c x y d; ⟨h,.nle d (e h x) (e h y)⟩,
    fun ⟨h,d⟩ => .nle d (e h x).symm (e h y).symm⟩

/-- Observing any unmasked result that a program distinguishes from TOP
by a proved zero is already evidence of admission. -/
theorem zero_iff {x c : Term}
    (live : Der (.nle (c ▹ .top) BOT)) :
    Der (.eq (c ▹ fill (key l p n) x) BOT) ↔ Der p ∧ Der (.eq (c ▹ x) BOT) := by
  have eq (h : Der p) := Proves.ap (.refl c) (reset i ((spec i j safe).1 h) x)
  refine ⟨fun h => ?_,fun ⟨m,d⟩ => (eq m).trans d⟩
  have hd := Exclusion.head (core i)
  have up : value .top ≤ value (fill (key l p n) .top) :=
    (Head.join_right hd (.div ▹ key l p n) .top).sound j
  have good : Der (.nle (c ▹ fill (key l p n) .top) BOT) := by
    rw [Head.exact hd j,← Head.nonzero]
    intro k
    apply live.sound j
    rw [value_app]
    refine (app_mono le_rfl up).trans ?_
    rw [← value_app]
    exact k
  have d := ((contextual i j safe c .top x).mp (.nle good (.refl _) h.symm)).1
  exact ⟨d,(eq d).symm.trans h⟩

theorem recover {x c : Term} (zeroAt : Der (.eq (c ▹ x) BOT))
    (live : Der (.nle (c ▹ .top) BOT)) :
    Der (.eq (fill (key l p n) x) x) ↔ Der p :=
  ⟨fun h => ((zero_iff i j safe live).mp ((Proves.ap (.refl _) h).trans zeroAt)).1,
    fun m => reset i ((spec i j safe).1 m) _⟩

end Mask

end Hstar.KernelRun.GuardedEquality
