module

public import Hstar.KernelRun.FiniteSearch
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction
public import Hstar.KernelRun.Exclusion
public import Hstar.KernelRun.Uniform

/-! # Application from evidence without assuming a consistency equation

Interleave two proof searches inside one term. Successful membership
reduces the exclusion test to explicit divergence. A successful exclusion
instead produces identity. An unresolved search diverges semantically.
-/

@[expose] public section
namespace Hstar.KernelRun.JointSearch

open KernelQuote FiniteSearch ClosedLambda
open Observation (Behavior)
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "BOT" => Term.bottom
local notation "val" => (Algebra.denote (D := Behavior))
local notation "Q" => Term.quoteTree

variable (b : Block) (p q : Term)

/-- The enumerator and the bounded evaluator grow together. Membership
has priority if both sides report a proof in the same round. -/
def schedule : Expr (Option (Option Empty)) :=
  let r : Expr (Option (Option (Option (Option (Option Empty))))) := .var (some (some none))
  let e : Expr (Option (Option (Option (Option (Option Empty))))) := .var (some none)
  let u : Expr (Option (Option (Option (Option (Option Empty))))) := .var none
  let found := fun g => e ⋆ (.const .b ⋆ u ⋆ g)
  let next := .const .pair ⋆ (.const grow ⋆ e) ⋆ (.const (tick b) ⋆ u)
  let other := found (.var (some (some (some none))))
  (found (.var (some (some (some (some none))))) ⋆ .const BOT ⋆ (other ⋆ .const I ⋆ (r ⋆ next))).abstract.abstract.abstract

def loop := Term.s ▹ (.k ▹ (.c ▹ I)) ▹ (schedule b).eval (Expr.extend (Expr.extend Empty.elim p) q)

def state (n : ℕ) := Term.pair ▹ forest n ▹ fuel b n

def test := Term.leastFixedPoint ▹ loop b p q ▹ state b 0

/-- A reusable program accepting both initializers at run time. -/
def engine := Expr.close
  (Expr.app (.app (.const .leastFixedPoint)
    (.app (.const (Term.s ▹ (.k ▹ (.c ▹ I)))) (schedule b))) (.const (state b 0))).abstract.abstract

theorem engine_run : Reduces (engine b ▹ p ▹ q) (test b p q) :=
  Expr.abstract_apply_two ..

private theorem step (r : Term) (n : ℕ) :
    Reduces (loop b p q ▹ r ▹ state b n)
      (forest n ▹ ((fuel b n).comp p) ▹ BOT ▹
        (forest n ▹ ((fuel b n).comp q) ▹ I ▹ (r ▹ state b (n + 1)))) := by
  refine .head (.app_left (.s ..) _) ?_
  refine .head (.app_left (.app_left (.k ..) _) _) ?_
  refine (Hstar.c_apply ..).trans (((identity_apply _).app_left _).trans ?_)
  refine (Hstar.pair_apply ..).trans ?_
  refine (((Expr.abstract_apply _ _ _).app_left _).app_left _).trans ?_
  exact ((Expr.abstract_apply _ _ _).app_left _).trans (Expr.abstract_apply ..)

variable {b p q}
variable {x y : QuotedTree → QuotedTree} (l : Initializes p x) (r : Initializes q y)

open Classical in
private noncomputable def result (b : Block) (x y : QuotedTree → QuotedTree) (n : ℕ) (rest : Term) :=
  if Found b x n then BOT else if Found b y n then I else rest

include l r

private theorem decide_round (b : Block) (f : Term) (n : ℕ) :
    Reduces (loop b p q ▹ f ▹ state b n)
      (result b x y n (f ▹ state b (n + 1))) := by
  refine (step ..).trans ((Reduces.app ((round b l n).app_left _)
    (((round b r n).app_left _).app_left _)).trans ?_)
  by_cases h : Found b x n
  · simp only [mark,result,h,ite_true]
    exact .single (.k ..)
  simp only [mark,result,h,ite_false]
  refine .head (.app_left (.k ..) _) ((identity_apply _).trans ?_)
  by_cases k : Found b y n
  · simp only [k,ite_true]
    exact .single (.k ..)
  simp only [k,ite_false]
  exact .head (.app_left (.k ..) _) (identity_apply _)

private theorem reach (b : Block) (n : ℕ)
    (silent : ∀ k < n, ¬ (Found b x k ∨ Found b y k)) :
    Reduces (test b p q) (recur (loop b p q) ▹ state b n) := by
  induction n with
  | zero => exact (start _).app_left _
  | succ n ih =>
    have d := decide_round l r b (recur (loop b p q)) n
    have no := not_or.mp (silent n (Nat.lt_succ_self n))
    rw [result,ite_eq_right no.1,ite_eq_right no.2] at d
    exact (ih fun a h => silent a (Nat.lt_succ_of_lt h)).trans
      (((FiniteSearch.unfold _).app_left _).trans d)

/-- A finite computation settles the test whenever either search succeeds.
No disjointness hypothesis is used to choose the first answer. -/
theorem first (b : Block)
    (hit : ∃ k, Found b x k ∨ Found b y k) :
    (Reduces (test b p q) BOT ∧ ∃ w, b.Accepts (x w)) ∨
    (Reduces (test b p q) I ∧ ∃ w, b.Accepts (y w)) := by
  classical
  let n := Nat.find hit
  have seen : Found b x n ∨ Found b y n := Nat.find_spec hit
  have h := (reach l r b n (fun _ a => Nat.find_min hit a)).trans
    (((FiniteSearch.unfold _).app_left _).trans (decide_round l r b _ n))
  by_cases a : Found b x n
  · rw [result,ite_eq_left a] at h
    exact .inl ⟨h,(eventually ..).mp ⟨n,a⟩⟩
  have d := seen.resolve_left a
  rw [result,ite_eq_right a,ite_eq_left d] at h
  exact .inr ⟨h,(eventually ..).mp ⟨n,d⟩⟩

/-- In the absence of either proof, every finite unfolding diverges. -/
theorem silent (b : Block) (h : ¬ ∃ k, Found b x k ∨ Found b y k) :
    val (test b p q) = ⊥ := by
  rw [test,app_value,app_value,Behavior.leastFixedPoint_apply,← le_bot_iff,
    Behavior.fixed_app_le_iff_unfold]
  suffices aux : ∀ j n, Behavior.app (Behavior.unfold (val (loop b p q)) j)
      (val (state b n)) = ⊥ from fun j => (aux j 0).le
  intro j
  induction j with
  | zero => exact fun n => Behavior.bot_apply _
  | succ j ih =>
    intro n
    obtain ⟨f,hf⟩ := Behavior.exists_term (Behavior.unfold (val (loop b p q)) j)
    have d := decide_round l r b f n
    have no := not_or.mp (not_exists.mp h n)
    rw [result,ite_eq_right no.1,ite_eq_right no.2] at d
    have eq := Algebra.reduces_sound (D := Behavior) d
    rw [app_value,app_value,app_value,hf] at eq
    exact eq.trans (ih _)

/-- All possible outcomes, including when both searches have solutions.
In the last case we assert semantic divergence only. -/
theorem outcome (b : Block) {z : Term} (red : Reduces z (test b p q))
    {P N : Prop} (m : (∃ w, b.Accepts (x w)) ↔ P) (n : (∃ w, b.Accepts (y w)) ↔ N) :
    (Reduces z BOT ∧ P) ∨ (val z ≠ ⊥ ∧ N) ∨ (val z = ⊥ ∧ ¬ P ∧ ¬ N) := by
  by_cases h : ∃ k, Found b x k ∨ Found b y k
  · rcases first l r b h with ⟨d,a⟩|⟨d,a⟩
    · exact .inl ⟨red.trans d,m.mp a⟩
    refine .inr (.inl ⟨?_,n.mp a⟩)
    rw [Algebra.reduces_sound (red.trans d)]
    exact Behavior.identity_ne_bot
  refine .inr (.inr ⟨(Algebra.reduces_sound red).trans (silent l r b h),?_⟩)
  rwa [exists_or,eventually,eventually,m,n,not_or] at h

/-- Disjointness identifies the winner with the intended side. The positive
case supplies an actual reduction to the finite term BOT. -/
theorem answers (b : Block) (safe : (∃ w, b.Accepts (x w)) → ¬ ∃ w, b.Accepts (y w)) :
    ((∃ w, b.Accepts (x w)) → Reduces (test b p q) BOT) ∧
    (val (test b p q) ≠ ⊥ ↔ ∃ w, b.Accepts (y w)) := by
  rcases outcome l r b .refl Iff.rfl Iff.rfl with ⟨d,a⟩|⟨h,a⟩|⟨h,u,v⟩
  · have z : val (test b p q) = ⊥ := (Algebra.reduces_sound d).trans Behavior.denote_bottom
    exact ⟨fun _ => d,iff_of_false (fun k => k z) (safe a)⟩
  · exact ⟨fun m => (safe m a).elim,iff_of_true h a⟩
  exact ⟨fun m => (u m).elim,iff_of_false (fun k => k h) v⟩

omit l r

/-! ## One exclusion test and one ground equation -/

open Observation.Completion.Reflection.Work
open Observation.Completion.DataTerms (value value_app)
open Domain

/-- This is the only addition to the ten exclusion laws. -/
def neutral : Native.Law := ⟨[],.eq (.const (.j ▹ (.div ▹ BOT))) (.const I)⟩

def laws := neutral :: Exclusion.laws

open Observation.Completion in
theorem certified : Certified (Native.base laws) := by
  refine certified_cons ?_ Exclusion.certified
  intro σ _
  change value (.j ▹ (.div ▹ BOT)) = value I
  apply ext_app
  intro a
  rw [value_app,value_app,Reflection.Merge.value_div,DataTerms.value_bot,
    Reflection.Complement.div_zero]
  exact (j_apply _ _).trans ((sup_eq_right.mpr (embed_bot_le a)).trans
    (Observation.Completion.identity_apply a).symm)

variable {α : Type} (A : Cases α)

/-- M and N describe the positive and negative evidence respectively.
There is no requirement that either kind of evidence be available. -/
structure Resolves (z : Term) (M N : α → Prop) : Prop where
  positive : ∀ a, M a → Reduces (z ▹ A.lit a) BOT
  negative : ∀ a, val (z ▹ A.lit a) ≠ ⊥ ↔ N a

variable {A} {z : Term} {M N : α → Prop} {s : Bundle}

theorem Resolves.disjoint (h : Resolves A z M N) (a : α) (m : M a) : ¬ N a :=
  fun n => (h.negative a).mpr n ((Algebra.reduces_sound (h.positive a m)).trans Behavior.denote_bottom)

theorem core (i : Native.base laws ⊆ s) : Native.base Exclusion.laws ⊆ s :=
  fun _ k => i (.tail _ k)

theorem reset (i : Native.base laws ⊆ s) (h : Reduces z BOT) (x : Term) :
    Proves s (.eq (.j ▹ (.div ▹ z) ▹ x) x) := by
  have j := Head.basic (Exclusion.head (core i))
  have eq : Proves s (.eq (.j ▹ (.div ▹ BOT)) I) :=
    .fire (c := neutral.family) (i (.head _)) (fun _ => I) (fun _ k => nomatch k)
  have v := Proves.trans (.ap (.refl .j) (.ap (.refl .div) (Spine.reduce j h))) eq
  exact .trans (.ap v (.refl _)) (Spine.reduce j (Hstar.identity_apply _))

/-- An admitted call has a finite derivation. No consistency equation is
used, and the rule set is independent of the source checker. -/
theorem Resolves.call (h : Resolves A z M N) (i : Native.base laws ⊆ s)
    (a : α) (m : M a) (f : Term) :
    Proves s (.eq (Exclusion.restrict A z ▹ f ▹ A.lit a) (f ▹ A.lit a)) :=
  .trans (Spine.reduce (Head.basic (Exclusion.head (core i))) (Exclusion.apply ..))
    (reset i (h.positive a m) _)

/-- A witness at one input is sufficient for signed separation. -/
theorem Resolves.separate (h : Resolves A z M N) (i : Native.base laws ⊆ s)
    (a : α) (m : M a) {f g : Term} (k : Proves s (.nle (f ▹ A.lit a) (g ▹ A.lit a))) :
    Proves s (.nle (Exclusion.restrict A z ▹ f) (Exclusion.restrict A z ▹ g)) :=
  Spine.lift (Head.basic (Exclusion.head (core i))) (z := A.lit a)
    (.nle k (.symm (h.call i a m f)) (.symm (h.call i a m g)))

variable (A)

/-- A common verifier with different initial states for the two claims. -/
def table (b : Block) (pos neg : α → Term) : Term :=
  A.tab fun a => test b (pos a) (neg a)

theorem resolves_iff (b : Block) (pos neg : α → Term)
    (X Y : α → QuotedTree → QuotedTree)
    (u : ∀ a, Initializes (pos a) (X a)) (v : ∀ a, Initializes (neg a) (Y a))
    (mx : ∀ a, (∃ w, b.Accepts (X a w)) ↔ M a)
    (ny : ∀ a, (∃ w, b.Accepts (Y a w)) ↔ N a) :
    Resolves A (table A b pos neg) M N ↔ ∀ a, M a → ¬ N a := by
  refine ⟨Resolves.disjoint,fun safe => ?_⟩
  have key (a : α) := answers (u a) (v a) b
    (fun h k => safe a ((mx a).mp h) ((ny a).mp k))
  constructor
  · intro a h
    exact (A.run _ a).trans ((key a).1 ((mx a).mpr h))
  intro a
  have r : Reduces (table A b pos neg ▹ A.lit a) (test b (pos a) (neg a)) := A.run _ _
  rw [Algebra.reduces_sound r,(key a).2,ny]

/-! ## Self-hosting and kernel replay -/

def native (src : List Native.Law) (pos neg : α → Claim) :=
  let m := Horn.checker (Native.compile src)
  table A m.loop (fun a => input m (Native.evidence (pos a)))
    (fun a => input m (Native.evidence (neg a)))

theorem native_iff (src : List Native.Law) (pos neg : α → Claim) :
    Resolves A (native A src pos neg) (fun a => Proves (Native.base src) (pos a))
      (fun a => Proves (Native.base src) (neg a)) ↔
      ∀ a, Proves (Native.base src) (pos a) → ¬ Proves (Native.base src) (neg a) := by
  let m := Horn.checker (Native.compile src)
  have k (p : Claim) : (∃ w, m.Accepts (.node (Native.evidence p) w)) ↔
      Proves (Native.base src) p :=
    (Horn.complete _ _).trans (Native.has_iff ..)
  exact resolves_iff A m.loop _ _ _ _ (fun a => input_run m (Native.evidence (pos a)))
    (fun a => input_run m (Native.evidence (neg a))) (fun a => k (pos a)) (fun a => k (neg a))

/-- The eleven laws can use evidence from their own proof search.
The disjointness proof lives here, outside the searched theory. -/
theorem self (pos neg : α → Claim) (h : ∀ a, Opposite (pos a) (neg a)) :
    Resolves A (native A laws pos neg) (fun a => Proves (Native.base laws) (pos a))
      (fun a => Proves (Native.base laws) (neg a)) :=
  (native_iff ..).mpr fun a m n => (h a).iff.mp (n.sound certified) (m.sound certified)

/-- A pair of requests to the same binary tape verifier. -/
def replay {n : Nat} (d : Tape.Controller n) (pos neg : α → Program) :=
  table A d.machine.loop (fun a => request d.machine (program.put (pos a)))
    (fun a => request d.machine (program.put (neg a)))

theorem replay_iff (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    {n : Nat} (d : Tape.Controller n)
    (hd : ∀ t, d.Accepts (Wire.bits t) ↔ Wire.driver sig env fuel depth (Wire.bits t) = true)
    (pos neg : α → Program) :
    Resolves A (replay A d pos neg) (fun a => ∃ w, Accepted sig env fuel depth (pos a) w)
      (fun a => ∃ w, Accepted sig env fuel depth (neg a) w) ↔
      ∀ a, (∃ w, Accepted sig env fuel depth (pos a) w) →
        ¬ ∃ w, Accepted sig env fuel depth (neg a) w := by
  have k (g : Program) : (∃ w, d.machine.Accepts (Wire.word (Wire.bits (.node (program.put g) w)))) ↔
      ∃ w, Accepted sig env fuel depth g w := by
    have step (w : QuotedTree) := (d.machine_iff _).trans
      ((hd (.node (program.put g) w)).trans (Wire.tree_iff sig env fuel depth g w))
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨a,_,m⟩ := (step w).mp h
      exact ⟨a,m⟩
    rintro ⟨a,m⟩
    exact ⟨program.put a,(step _).mpr ⟨a,rfl,m⟩⟩
  exact resolves_iff A d.machine.loop _ _ _ _
    (fun a => request_run d.machine (program.put (pos a)))
    (fun a => request_run d.machine (program.put (neg a)))
    (fun a => k (pos a)) (fun a => k (neg a))

end Hstar.KernelRun.JointSearch
