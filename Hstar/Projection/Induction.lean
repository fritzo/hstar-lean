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

theorem transpose_law (d z f g : Completion)
    (h : test d z •ₐ f = test d z •ₐ g) :
    test d z ○ (value C •ₐ f) = test d z ○ (value C •ₐ g) := by
  apply ext_app
  intro x
  rw [comp_apply,comp_apply,test_eq]
  intro l
  rw [show value C = embed (Algebra.denote C) from rfl,tran_apply,tran_apply,test_eq.mp h l]

/-- Pack the two transitions together. Arbitrary programs may fill the pair slot. -/
def changeState := two fun p r =>
  ⟨[.eq (post r ◆ (first ▹ p)) (pre r ◆ (second ▹ p))],
    .eq ((machine ▹ (first ▹ p)) ◆ pre r) (pre r ◆ (machine ▹ (second ▹ p)))⟩

def transposeArgs := two fun p q =>
  let o := observe (first ▹ p) (second ▹ p)
  ⟨[.eq (o ▹ (first ▹ q)) (o ▹ (second ▹ q))],
    .eq (o ◆ (C ▹ (first ▹ q))) (o ◆ (C ▹ (second ▹ q)))⟩

/-- Unconditional three-variable equation, available for abstraction. -/
def changeOutput : Family := fun σ =>
  let o := observe (σ 0) (σ 1)
  ⟨[],.eq (o ◆ post (σ 2)) (relabel (σ 2) ◆ o)⟩

def rows : Bundle := [changeState,transposeArgs,changeOutput]

theorem rows_sound : Certified rows := by
  apply certified_cons
  · intro σ h
    have a := h
    simp only [changeState,two,List.Forall,Claim.True,pre,post,value_comp,value_app] at a ⊢
    exact natural (d := value first •ₐ value (σ 0)) (e := value second •ₐ value (σ 0))
      (r := value (σ 1)) a
  apply certified_cons
  · intro σ h
    have a := h
    simp only [transposeArgs,two,List.Forall,Claim.True,value_comp,value_app,observe_value] at a ⊢
    exact transpose_law _ _ _ _ a
  apply certified_cons _ Work.nil
  intro σ _
  simp only [changeOutput,Claim.True,relabel,post,value_comp,value_app,observe_value]
  exact relabel_law _ _ _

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

def transportStep (p : Eqn (post r ◆ d) (pre r ◆ e)) :
    Eqn ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ e)) := by
  have i := left d e
  have j := right d e
  have m : changeState ∈ theory := List.mem_append_right _ (.head _)
  refine ((i.symm.arg machine).comp (.refl _)).trans
    (Deduction.trans ?_ ((Deduction.refl _).comp (j.arg machine)))
  refine Deduction.fire m (fun | 0 => pack d e | _ => r)
    rfl ?_
  exact ((Deduction.refl _).comp i).trans (p.trans ((Deduction.refl _).comp j.symm))

def transposeStep (p : Eqn (observe d z ▹ f) (observe d z ▹ g)) :
    Eqn (observe d z ◆ (C ▹ f)) (observe d z ◆ (C ▹ g)) := by
  have i := left f g
  have j := right f g
  have o := traceCongr (left d z) (right d z)
  have m : transposeArgs ∈ theory := List.mem_append_right _ (.tail _ (.head _))
  refine (o.symm.comp (i.symm.arg C)).trans (Deduction.trans ?_ (o.comp (j.arg C)))
  refine Deduction.fire m (fun | 0 => pack d z | _ => pack f g)
    rfl ?_
  exact (o.ap i).trans (p.trans (o.symm.ap j.symm))

def relabelStep (d z h : Term) :
    Eqn (observe d z ◆ post h) (relabel h ◆ observe d z) := by
  have m : changeOutput ∈ theory := List.mem_append_right _ (.tail _ (.tail _ (.head _)))
  exact .fact m (fun | 0 => d | 1 => z | _ => h) rfl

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

end Hstar.Observation.Completion.Projection
