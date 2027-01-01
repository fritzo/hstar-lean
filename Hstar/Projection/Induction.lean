module

public import Hstar.Projection.Validity
public import Hstar.Oracle.TraceNaturality
public import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.TraceComparison

/-! # Induction by finite traces

A change of state commuting with every labelled transition commutes with
the whole trace. All datatypes enter as transition and seed programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work TraceTest
open Formal (first second)
open DataTerms (value value_comp value_app)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "B" => Term.b
local notation "C" => Term.c
local notation "I" => Term.identity

def pre (f : Term) := C ▹ B ▹ f
def post (f : Term) := B ▹ f
def pack (x y : Term) := Term.pair ▹ x ▹ y
def observe (d z : Term) := C ▹ (machine ▹ d) ▹ z

theorem observe_value (d z : Term) :
    value (observe d z) = test (value d) (value z) := by
  rw [observe,value_app,value_app,value_app,test_machine]
  rfl

/-- Reapply an output transformation at every node of a recorded trace. -/
def relabel (h : Term) := machine ▹ (C ▹ second) ▹ (h ◆ first)

theorem relabel_at (d z h f : Completion) :
    record (value C •ₐ value second) (h ○ value first) •ₐ (record d f •ₐ z) =
      record d (h ○ f) •ₐ z := by
  have step (x a : Completion) :
      value C •ₐ value second •ₐ a •ₐ (record d f •ₐ x) =
        record d f •ₐ (d •ₐ a •ₐ x) := by
    rw [show value C = embed (Algebra.denote C) from rfl,tran_apply,
      TraceTest.unfold d,second_value,Shallow.Basis.tl_pair,next]
  have run_eq (l : List Completion) :
      run (value C •ₐ value second) (record d f •ₐ z) l = record d f •ₐ run d z l := by
    induction l generalizing z with
    | nil => rfl
    | cons a l ih => rw [run,run,step,ih]
  rw [← test_at,← test_at d z (h ○ f),test_eq]
  intro l
  rw [run_eq,comp_apply,TraceTest.unfold,first_value,Shallow.Basis.hd_pair,comp_apply]

theorem relabel_law (d z h : Completion) :
    test d z ○ (value B •ₐ h) =
      (value machine •ₐ (value C •ₐ value second) •ₐ (h ○ value first)) ○ test d z := by
  apply ext_app
  intro f
  rw [comp_apply,comp_apply,machine_at,test_at,test_at]
  exact (relabel_at d z h f).symm

def relabelOp := (machine ▹ (C ▹ second)) ◆ pre first

theorem output_eq (d z : Completion) :
    (value B •ₐ test d z) ○ value B =
      (value C •ₐ value B •ₐ test d z) ○ value relabelOp := by
  apply ext_app
  intro h
  rw [comp_apply,comp_apply,relabelOp,value_comp,comp_apply,pre,value_app,value_app,
    value_app,value_app]
  simpa only [value,tran_apply] using! relabel_law d z h

/-- Map evaluation at each argument over a recorded trace. -/
def evaluateTrace := relabelOp ◆ (C ▹ I)

theorem transpose_eq (d z f : Completion) :
    test d z ○ (value C •ₐ f) = value C •ₐ value evaluateTrace •ₐ (test d z •ₐ f) := by
  apply ext_app
  intro x
  let h := value C •ₐ value I •ₐ x
  have k : (value C •ₐ f) •ₐ x = (value B •ₐ h) •ₐ f := by
    apply ext_app
    intro y
    simp only [h,value,tran_apply,blue,identity_apply]
  rw [comp_apply,k,← comp_apply,relabel_law,comp_apply]
  simp only [evaluateTrace,relabelOp,pre,value_comp,value_app]
  simp only [value,tran_apply,comp_apply,h]
  rfl

/-- Pack the two transitions together. Arbitrary programs may fill the pair slot. -/
def changeState := two fun p r =>
  ⟨[.eq (post r ◆ (first ▹ p)) (pre r ◆ (second ▹ p))],
    .eq ((machine ▹ (first ▹ p)) ◆ pre r) (pre r ◆ (machine ▹ (second ▹ p)))⟩

def sameState := two fun d r =>
  ⟨[.eq (post r ◆ d) (pre r ◆ d)],
    .eq ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ d))⟩

/-- Abstract the relabeling function once for both applications of this law. -/
def changeOutput := two fun d z =>
  let o := observe d z
  ⟨[],.eq (post o ◆ B) (pre o ◆ relabelOp)⟩

def rows : Bundle := [changeState,sameState,changeOutput]

theorem rows_sound : Certified rows := by
  apply certified_cons
  · intro σ h
    have a := h
    simp only [changeState,two,List.Forall,Claim.True,pre,post,value_comp,value_app] at a ⊢
    exact natural (d := value first •ₐ value (σ 0)) (e := value second •ₐ value (σ 0))
      (r := value (σ 1)) a
  apply certified_cons
  · intro σ h
    simp only [sameState,two,List.Forall,Claim.True,pre,post,value_comp,value_app] at h ⊢
    exact natural (d := value (σ 0)) (e := value (σ 0)) (r := value (σ 1)) h
  apply certified_cons _ Work.nil
  intro σ _
  simp only [changeOutput,two,Claim.True,pre,post,value_comp,value_app,observe_value]
  exact output_eq _ _

def theory := Direct.equations ++ bridges ++ rows

theorem certified : Certified theory := by
  refine Certified.append (Certified.append ?_ bridges_sound) rows_sound
  apply (Direct.model false (fun _ _ => none)).sub
  apply List.Subset.trans _ (Direct.included false (fun _ _ => none))
  intro c h
  exact List.mem_append_left _ (List.mem_append_left _ h)

/-! ## Finite deductions

The computation steps use the existing finite equational basis.
-/

open scoped Algebra
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

/-- An explicit tree of inference steps. A conversion records both endpoints
and a checked proof in the open combinatory algebra. -/
inductive Deduction : Claim → Type where
  | refl (x : Term) : Deduction (.eq x x)
  | symm {x y : Term} : Deduction (.eq x y) → Deduction (.eq y x)
  | trans {x y z : Term} : Deduction (.eq x y) → Deduction (.eq y z) → Deduction (.eq x z)
  | ap {f g x y : Term} : Deduction (.eq f g) → Deduction (.eq x y) →
      Deduction (.eq (f ▹ x) (g ▹ y))
  | convert {x y : Term} : v(x) = v(y) → Deduction (.eq x y)
  | fact {c : Family} (m : c ∈ theory) (σ : ℕ → Term) (e : (c σ).inputs = []) :
      Deduction (c σ).output
  | fire {c : Family} (m : c ∈ theory) (σ : ℕ → Term) {p : Claim} (e : (c σ).inputs = [p]) :
      Deduction p → Deduction (c σ).output

theorem Deduction.proves {p : Claim} (d : Deduction p) : Proves theory p := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k
  | ap _ _ h k => exact .ap h k
  | convert i =>
    apply Direct.basic (fun _ m => List.mem_append_left _ (List.mem_append_left _ m))
    exact Delta.red.beta i
  | fact m σ e => exact .fire m σ (by simp [e])
  | fire m σ e _ h =>
    apply Proves.fire m σ
    rw [e]
    exact fun _ k => (List.mem_singleton.mp k).symm ▸ h

/-- List every intermediate conclusion in dependency order, including repetitions. -/
def Deduction.steps {p : Claim} (d : Deduction p) : List Claim :=
  match d with
  | .refl _ | .convert _ | .fact .. => [p]
  | .symm a | .fire _ _ _ a => a.steps ++ [p]
  | .trans a b | .ap a b => a.steps ++ b.steps ++ [p]

abbrev Eqn (x y : Term) := Deduction (.eq x y)
variable {a b c d e f g h r x y z : Term}

def Deduction.arg (p : Eqn x y) (f : Term) : Eqn (f ▹ x) (f ▹ y) := (Deduction.refl f).ap p
def Deduction.call (p : Eqn f g) (x : Term) : Eqn (f ▹ x) (g ▹ x) := p.ap (.refl _)
def Deduction.comp (p : Eqn a b) (q : Eqn c d) : Eqn (a ◆ c) (b ◆ d) := (p.arg B).ap q

def Deduction.valid (p : Eqn f g) : Deduction (truth (Flat.Spell.atom f g)) := by
  have k : both (fun x y => truth (Flat.Spell.atom x y)) Claim.eq ⊆ theory :=
    fun _ i => List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ i)))
  exact .fire (k (.tail _ (.head _))) (fun | 0 => f | _ => g) rfl p

def compute (i : v(x) = v(y)) : Eqn x y := .convert i

def left (x y : Term) : Eqn (first ▹ pack x y) x := by
  apply compute
  rw [pack,Audit.act,Audit.act,Audit.act,Audit.fst_at]

def right (x y : Term) : Eqn (second ▹ pack x y) y := by
  apply compute
  rw [pack,Audit.act,Audit.act,Audit.act,Audit.snd_at]

def traceCongr (i : Eqn a b) (j : Eqn x y) : Eqn (observe a x) (observe b y) :=
  ((i.arg machine).arg C).ap j

def packedStep (p : Eqn (post r ◆ d) (pre r ◆ e)) :
    Eqn ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ e)) := by
  have i := left d e
  have j := right d e
  have m : changeState ∈ theory := List.mem_append_right _ (.head _)
  refine ((i.symm.arg machine).comp (.refl _)).trans
    (Deduction.trans ?_ ((Deduction.refl _).comp (j.arg machine)))
  refine Deduction.fire m (fun | 0 => pack d e | _ => r)
    rfl ?_
  exact ((Deduction.refl _).comp i).trans (p.trans ((Deduction.refl _).comp j.symm))

def selfStep (p : Eqn (post r ◆ d) (pre r ◆ d)) :
    Eqn ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ d)) := by
  have m : sameState ∈ theory := List.mem_append_right _ (.tail _ (.head _))
  exact .fire m (fun | 0 => d | _ => r) rfl p

def transportStep (p : Eqn (post r ◆ d) (pre r ◆ e)) :
    Eqn ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ e)) :=
  if h : d = e then by subst e; exact selfStep p else packedStep p

def outputStep (d z : Term) :
    Eqn (post (observe d z) ◆ B) (pre (observe d z) ◆ relabelOp) := by
  have m : changeOutput ∈ theory := List.mem_append_right _ (.tail _ (.tail _ (.head _)))
  exact .fact m (fun | 0 => d | _ => z) rfl

def evaluateStep (d z f : Term) :
    Eqn (observe d z ◆ (C ▹ f)) (C ▹ evaluateTrace ▹ (observe d z ▹ f)) := by
  have k := (((outputStep d z).comp (.refl (C ▹ I))).arg C).call f
  refine Deduction.trans (compute ?_) (k.trans (compute ?_))
  · apply Audit.open_base.ext
    intro x
    simp only [post,Audit.compose,Audit.act,Algebra.c_apply,Algebra.b_apply]
    apply congrArg
    apply Audit.open_base.ext
    intro y
    simp only [Algebra.b_apply,Algebra.c_apply,Algebra.identity_apply]
  apply Audit.open_base.ext
  intro x
  simp only [evaluateTrace,pre,Audit.compose,Audit.act,Algebra.c_apply,Algebra.b_apply]

def transposeStep (p : Eqn (observe d z ▹ f) (observe d z ▹ g)) :
    Eqn (observe d z ◆ (C ▹ f)) (observe d z ◆ (C ▹ g)) :=
  (evaluateStep d z f).trans ((p.arg _).trans (evaluateStep d z g).symm)

def relabelStep (d z h : Term) :
    Eqn (observe d z ◆ post h) (relabel h ◆ observe d z) := by
  refine Deduction.trans (compute ?_) (((outputStep d z).call h).trans (compute ?_))
  · simp only [post,Audit.compose,Audit.act]
    rfl
  simp only [pre,relabelOp,relabel,Audit.compose,Audit.act,Algebra.c_apply]
  rfl

def fusionStep (p : Eqn (post r ◆ d) (pre r ◆ e)) (z : Term) :
    Eqn (observe d z ▹ r) (machine ▹ e ▹ I ▹ (r ▹ z)) := by
  have k := ((transportStep p).call I).call z
  refine Deduction.trans (compute ?_) (k.trans (compute ?_))
  · simp only [observe,pre,Audit.act,Audit.compose,Algebra.c_apply]
    have i : v(B) ⬝ v(I) ⬝ v(r) = v(r) := by
      apply Audit.open_base.ext
      intro x
      rw [Algebra.b_apply,Algebra.identity_apply]
    rw [i]
  simp only [pre,Audit.act,Audit.compose,Algebra.c_apply,Algebra.b_apply]

/-- Both computations start together and follow the same transition on results. -/
def inductionStep (seed : Eqn (f ▹ z) (g ▹ z))
    (l : Eqn (post f ◆ d) (pre f ◆ e)) (r : Eqn (post g ◆ d) (pre g ◆ e)) :
    Eqn (observe d z ▹ f) (observe d z ▹ g) :=
  (fusionStep l z).trans ((seed.arg _).trans (fusionStep r z).symm)

/-! ## One open presentation for both interpretations

Specialization produces the exact bundle used in the replays. The other
interpretation allows arbitrary completed substitutions in the same clauses.
-/
namespace Schema
open Seeded.Clauses (dot mark)
open Flat.Raw (atom neg)
open Shallow.Basis (concrete)
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ⋆ " => Expr.app
local infixr:60 " ◇ " => dot

inductive Literal where
  | eq (x y : E)
  | le (x y : E)
  | nle (x y : E)
  | valid (x : E)
  | proof (x : E)

def Literal.ground (σ : ℕ → Term) : Literal → Claim
  | .eq x y => .eq (x.eval σ) (y.eval σ)
  | .le x y => .le (x.eval σ) (y.eval σ)
  | .nle x y => .nle (x.eval σ) (y.eval σ)
  | .proof x => .yes .proof (x.eval σ)
  | .valid x => truth (x.eval σ)

def read (σ : ℕ → Completion) : E → Completion
  | .var i => σ i
  | .const t => value t
  | .app x y => read σ x •ₐ read σ y

def Literal.holds (σ : ℕ → Completion) : Literal → Prop
  | .eq x y => read σ x = read σ y
  | .le x y => read σ x ≤ read σ y
  | .nle x y => ¬ read σ x ≤ read σ y
  | .proof x => Flat.Exchange.meaning (read σ x)
  | .valid x => Valid (read σ x)

structure Clause where
  premises : List Literal
  conclusion : Literal

def Clause.family (r : Clause) : Family := fun σ =>
  ⟨r.premises.map (Literal.ground σ), r.conclusion.ground σ⟩

def Clause.holds (σ : ℕ → Completion) (r : Clause) :=
  r.premises.Forall (Literal.holds σ) → r.conclusion.holds σ

def equation (p : E × E) : Clause := ⟨[],.eq p.1 p.2⟩
def equivalence (p q : Literal) : List Clause := [⟨[p],q⟩,⟨[q],p⟩]
def ord (x y : E) := atom (c .j ⋆ x ⋆ y) y

def literals :=
  equivalence (.valid (atom (v 0) (v 1))) (.eq (v 0) (v 1)) ++
  equivalence (.valid (ord (v 0) (v 1))) (.le (v 0) (v 1)) ++
  equivalence (.valid (neg (ord (mark (v 0)) (mark (v 1))))) (.nle (v 0) (v 1))

def watch (d z : E) := c .c ⋆ (c machine ⋆ d) ⋆ z
def traces : List Clause :=
  let d := c first ⋆ v 0
  let e := c second ⋆ v 0
  let u := c .c ⋆ c .b ⋆ v 1
  let t := watch (v 0) (v 1)
  [⟨[.eq ((c .b ⋆ v 1) ◇ d) (u ◇ e)],.eq ((c machine ⋆ d) ◇ u) (u ◇ (c machine ⋆ e))⟩,
   ⟨[.eq ((c .b ⋆ v 1) ◇ v 0) (u ◇ v 0)],
     .eq ((c machine ⋆ v 0) ◇ u) (u ◇ (c machine ⋆ v 0))⟩,
   ⟨[],.eq ((c .b ⋆ t) ◇ c .b) ((c .c ⋆ c .b ⋆ t) ◇ c relabelOp)⟩]

def closed := (List.ofFn Audit.Short.law).map (fun p => equation (UnaryHorn.closedPair p))
def rules := closed ++ UnaryHorn.computation.map equation ++ literals ++ traces

theorem exact : rules.map Clause.family = theory := rfl

private theorem equiv (σ : ℕ → Completion) (p q : Literal) (h : p.holds σ ↔ q.holds σ) :
    (equivalence p q).Forall (Clause.holds σ) :=
  ⟨fun i => h.mp i,fun i => h.mpr i⟩

theorem unc : value Finite.unc = concrete.unc := by
    apply ext_app
    intro f
    apply ext_app
    intro x
    apply ext_app
    intro y
    rw [Finite.unc_at]
    exact (Cut.OpenModel.body_at f x y).symm

theorem literal_sound (σ : ℕ → Completion) : literals.Forall (Clause.holds σ) := by
  have atEq (x y : E) : read σ (atom x y) = concrete.atom (read σ x) (read σ y) := rfl
  have atOrd (x y : E) :
      read σ (ord x y) = concrete.atom (read σ x ⊔ read σ y) (read σ y) := by
    rw [ord,atEq,read,read,read,
      show value Term.j = embed (Algebra.denote Term.j) from rfl,j_apply]
  have atNeg (x : E) : read σ (neg x) = Flat.Semantic.neg (read σ x) := by
    simp only [neg,Flat.Raw.deny,dot,read,unc,second_value]
    rfl
  rw [literals,List.forall_append,List.forall_append]
  refine ⟨⟨equiv _ _ _ ?_,equiv _ _ _ ?_⟩,equiv _ _ _ ?_⟩
  · simp only [Literal.holds,atEq,equal_iff]
  · simp only [Literal.holds,atOrd,order_iff]
  simp only [Literal.holds,atNeg,atOrd]
  exact failure_iff _ _

theorem trace_sound (σ : ℕ → Completion) : traces.Forall (Clause.holds σ) := by
  have w (d z : E) : read σ (watch d z) = test (read σ d) (read σ z) := by
    exact (test_machine _ _).symm
  simp only [traces,Clause.holds,List.Forall,Literal.holds,dot,w,read]
  exact ⟨natural,natural,fun _ => output_eq _ _⟩

theorem sound (σ : ℕ → Completion) : rules.Forall (Clause.holds σ) := by
  rw [rules,List.forall_append,List.forall_append,List.forall_append]
  refine ⟨⟨⟨?_,?_⟩,literal_sound σ⟩,trace_sound σ⟩
  · apply List.forall_iff_forall_mem.mpr
    intro r h
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    have k : raw (Mixed.law (UnaryHorn.closedPair p)) ∈ theory := by
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map_of_mem
      apply List.mem_append_left
      exact List.mem_map_of_mem m
    exact fun _ => certified _ k (fun _ => .k) trivial
  exact ⟨fun _ => subs_apply _ _ _,fun _ => k_apply _ _⟩

def Literal.small : Literal → Bool
  | .proof x | .valid x => Alias.width x ≤ 2
  | .eq x y | .le x y | .nle x y => max (Alias.width x) (Alias.width y) ≤ 2

/-- Only unconditional positive equations or inequalities may exceed two slots. -/
def Clause.allowed (r : Clause) : Bool :=
  match r.premises, r.conclusion with
  | [], .eq .. | [], .le .. => true
  | ps, q => ps.all Literal.small && q.small

theorem allowed : rules.all Clause.allowed = true := by decide

end Schema
end Hstar.Observation.Completion.Projection
