module

public import Hstar.ConvergenceUndecidable
public import Hstar.Oracle.GuardedExport
import Hstar.Oracle.Semi
public import Hstar.Oracle.ArithmeticFormula

/-! # First-order formulas over guarded source values -/

@[expose] public noncomputable section

namespace Hstar.GuardedExport

open EffectiveHierarchy PartrecCompiler Observation

instance Ty.primcodable : (a : Ty) → Primcodable a.Value
  | .unit => inferInstanceAs (Primcodable Unit)
  | .nat => inferInstanceAs (Primcodable Nat)
  | .bool => inferInstanceAs (Primcodable Bool)
  | .prod a b => by
    letI := a.primcodable
    letI := b.primcodable
    exact inferInstanceAs (Primcodable (a.Value × b.Value))
  | .list a => by
    letI := a.primcodable
    exact inferInstanceAs (Primcodable (List a.Value))

instance Ty.inhabited : (a : Ty) → Inhabited a.Value
  | .unit => ⟨()⟩
  | .nat => ⟨0⟩
  | .bool => ⟨false⟩
  | .prod a b => ⟨(a.inhabited.default, b.inhabited.default)⟩
  | .list _ => ⟨[]⟩

theorem Expr.primrec_eval {a b : Ty} (e : Expr a b) : Primrec e.eval := by
  induction e with
  | id => exact Primrec.id
  | comp _ _ hf hg => exact hf.comp hg
  | unit => exact Primrec.const ()
  | bool _ b => exact Primrec.const b
  | zero => exact Primrec.const 0
  | succ => exact Primrec.succ
  | first => exact Primrec.fst
  | second => exact Primrec.snd
  | pair _ _ hu hv => exact hu.pair hv
  | nil => exact Primrec.const []
  | cons _ _ hh ht => exact Primrec.list_cons.comp hh ht
  | ite p u v hp hu hv =>
    apply (hp.cond hu hv).of_eq
    intro x
    simp only [eval]
    cases p.eval x <;> rfl
  | recNat z s n hz hs hn =>
    exact Primrec.nat_rec' (h := fun x ir => s.eval (x, ir)) hn hz hs
  | recList z s xs hz hs hx =>
    exact Primrec.list_rec (h := fun x htr => s.eval (x, (htr.1, htr.2.1), htr.2.2)) hx hz
      (hs.comp (Primrec.fst.pair (((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

/-- A binder extends the current environment on the right. -/
inductive Formula : Ty → Type where
  | atom {a} (p : Expr a .bool) : Formula a
  | neg {a} (p : Formula a) : Formula a
  | conj {a} (p q : Formula a) : Formula a
  | disj {a} (p q : Formula a) : Formula a
  | all {a} (b : Ty) (p : Formula (.prod a b)) : Formula a
  | ex {a} (b : Ty) (p : Formula (.prod a b)) : Formula a

namespace Formula

variable {a : Ty}

def holds {a : Ty} : Formula a → a.Value → Prop
  | .atom p, x => p.eval x = true
  | .neg p, x => ¬ p.holds x
  | .conj p q, x => p.holds x ∧ q.holds x
  | .disj p q, x => p.holds x ∨ q.holds x
  | .all _ p, x => ∀ y, p.holds (x, y)
  | .ex _ p, x => ∃ y, p.holds (x, y)

theorem arithmetical (p : Formula a) : Arithmetical fun _ x => p.holds x := by
  induction p with
  | atom e => exact Arithmetical.ofPrimrecPred (Primrec.eq.comp e.primrec_eval (Primrec.const true))
  | neg _ hp => exact hp.neg
  | conj _ _ hp hq => exact hp.conj hq
  | disj _ _ hp hq => exact (hp.neg.imp hq).congr fun _ _ => by simp [holds, imp_iff_not_or]
  | all _ _ hp => exact hp.all
  | ex _ _ hp => exact hp.ex

theorem exists_program (p : Formula a) :
    ∃ t : Term, ∀ x, QLess.sem QLess.qlessTable (.app t (numTerm (Encodable.encode x))) =
      QLess.verdict (p.holds x) := by
  have hd : Primrec fun n => (Encodable.decode n : Option a.Value).getD default :=
    Primrec.option_getD_default.comp Primrec.decode
  have hp := (p.arithmetical.comp hd).allSequences
  obtain ⟨t, ht⟩ := QLess.semidecide hp
  exact ⟨t, fun x => by simpa using ht (Encodable.encode x)⟩

def compile (p : Formula a) : Term := p.exists_program.choose

theorem compile_spec (p : Formula a) (x : a.Value) :
    QLess.sem QLess.qlessTable (.app p.compile (numTerm (Encodable.encode x))) =
      QLess.verdict (p.holds x) := p.exists_program.choose_spec x

/-- Close a formula with no free variables by supplying the unit environment. -/
def sentence (p : Formula .unit) : Term :=
  .app p.compile (numTerm (Encodable.encode ()))

theorem sentence_spec (p : Formula .unit) :
    QLess.sem QLess.qlessTable p.sentence = QLess.verdict (p.holds ()) :=
  p.compile_spec ()

theorem forall_agrees (e : Expr a .bool) :
    QLess.sem QLess.qlessTable (all a (atom (.comp e (.second .unit a)))).sentence =
      Subtesting.meaning (forallOracle e) := by
  rw [sentence_spec, meaning_forallOracle]
  rfl

end Formula

end Hstar.GuardedExport
