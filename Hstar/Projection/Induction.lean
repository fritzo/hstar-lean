module

public import Hstar.Projection.Validity
public import Hstar.Oracle.TraceNaturality
import Hstar.Oracle.AuditPrograms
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

def Eqn (x y : Term) := Proves theory (.eq x y)
variable {a b c d e f g h r x y z : Term}

theorem Eqn.refl (x : Term) : Eqn x x := Proves.refl _
theorem Eqn.symm (p : Eqn a b) : Eqn b a := Proves.symm p
theorem Eqn.trans (p : Eqn a b) (q : Eqn b c) : Eqn a c := Proves.trans p q
instance : Trans Eqn Eqn Eqn := ⟨Eqn.trans⟩

theorem Eqn.ap (p : Eqn f g) (q : Eqn x y) : Eqn (f ▹ x) (g ▹ y) := Proves.ap p q
theorem Eqn.arg (p : Eqn x y) (f : Term) : Eqn (f ▹ x) (f ▹ y) := (Eqn.refl f).ap p
theorem Eqn.call (p : Eqn f g) (x : Term) : Eqn (f ▹ x) (g ▹ x) := p.ap (.refl _)
theorem Eqn.comp (p : Eqn a b) (q : Eqn c d) : Eqn (a ◆ c) (b ◆ d) := (p.arg B).ap q

theorem Eqn.valid (p : Eqn f g) : Proves theory (truth (Flat.Spell.atom f g)) := by
  have k : both (fun x y => truth (Flat.Spell.atom x y)) Claim.eq ⊆ theory :=
    fun _ i => List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ i)))
  apply Proves.fire (k (.tail _ (.head _))) (fun | 0 => f | _ => g)
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact p

open scoped Algebra
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

theorem compute (i : v(x) = v(y)) : Eqn x y := by
  apply Direct.basic (fun _ m => List.mem_append_left _ (List.mem_append_left _ m))
  exact Delta.red.beta i

theorem left (x y : Term) : Eqn (first ▹ pack x y) x := by
  apply compute
  rw [pack,Audit.act,Audit.act,Audit.act,Audit.fst_at]

theorem right (x y : Term) : Eqn (second ▹ pack x y) y := by
  apply compute
  rw [pack,Audit.act,Audit.act,Audit.act,Audit.snd_at]

theorem trace_congr (i : Eqn a b) (j : Eqn x y) : Eqn (observe a x) (observe b y) :=
  ((i.arg machine).arg C).ap j

theorem transport_step (p : Eqn (post r ◆ d) (pre r ◆ e)) :
    Eqn ((machine ▹ d) ◆ pre r) (pre r ◆ (machine ▹ e)) := by
  have i := left d e
  have j := right d e
  have m : changeState ∈ theory := List.mem_append_right _ (.head _)
  refine ((i.symm.arg machine).comp (.refl _)).trans
    (Eqn.trans ?_ ((Eqn.refl _).comp (j.arg machine)))
  apply Proves.fire m (fun | 0 => pack d e | _ => r)
  intro t k
  obtain rfl := List.mem_singleton.mp k
  exact ((Eqn.refl _).comp i).trans (p.trans ((Eqn.refl _).comp j.symm))

theorem transpose_step (p : Eqn (observe d z ▹ f) (observe d z ▹ g)) :
    Eqn (observe d z ◆ (C ▹ f)) (observe d z ◆ (C ▹ g)) := by
  have i := left f g
  have j := right f g
  have o := trace_congr (left d z) (right d z)
  have m : transposeArgs ∈ theory := List.mem_append_right _ (.tail _ (.head _))
  refine (o.symm.comp (i.symm.arg C)).trans (Eqn.trans ?_ (o.comp (j.arg C)))
  apply Proves.fire m (fun | 0 => pack d z | _ => pack f g)
  intro t k
  obtain rfl := List.mem_singleton.mp k
  exact (o.ap i).trans (p.trans (o.symm.ap j.symm))

theorem relabel_step (d z h : Term) :
    Eqn (observe d z ◆ post h) (relabel h ◆ observe d z) := by
  have m : changeOutput ∈ theory := List.mem_append_right _ (.tail _ (.tail _ (.head _)))
  exact .fire m (fun | 0 => d | 1 => z | _ => h) (fun _ k => by cases k)

theorem fusion_step (p : Eqn (post r ◆ d) (pre r ◆ e)) (z : Term) :
    Eqn (observe d z ▹ r) (machine ▹ e ▹ I ▹ (r ▹ z)) := by
  have k := ((transport_step p).call I).call z
  refine Eqn.trans (compute ?_) (k.trans (compute ?_))
  · simp only [observe,pre,Audit.act,Audit.compose,Algebra.c_apply]
    have i : v(B) ⬝ v(I) ⬝ v(r) = v(r) := by
      apply Audit.open_base.ext
      intro x
      rw [Algebra.b_apply,Algebra.identity_apply]
    rw [i]
  simp only [pre,Audit.act,Audit.compose,Algebra.c_apply,Algebra.b_apply]

/-- Both computations start together and follow the same transition on results. -/
theorem induction_step (seed : Eqn (f ▹ z) (g ▹ z))
    (l : Eqn (post f ◆ d) (pre f ◆ e)) (r : Eqn (post g ◆ d) (pre g ◆ e)) :
    Eqn (observe d z ▹ f) (observe d z ▹ g) :=
  (fusion_step l z).trans ((seed.arg _).trans (fusion_step r z).symm)

end Hstar.Observation.Completion.Projection
