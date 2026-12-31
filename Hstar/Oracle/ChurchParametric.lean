module

public import Hstar.Oracle.ChurchRecording
import Hstar.Oracle.PolymorphicIdentity

/-! # One tree works at every code, in every equational interpretation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n} {i : Fin n}

def Generated (o : Ops A) (sig : Signature n) (ops : Fin n → A) (x : A) :=
  ∃ t, Church.Fits sig 0 t ∧ eval o ops t = x

theorem generated_op (o : Ops A) (ops : Fin n → A) {k : ℕ} {t : Church.Tree n}
    (i : Church.Fits sig k t) : ClosedUnder o (Generated o sig ops) k (eval o ops t) := by
  induction k generalizing t with
  | zero => exact ⟨t,i,rfl⟩
  | succ k ih =>
    rw [ClosedUnder]
    rintro _ ⟨z,j,rfl⟩
    exact ih (.app i j)

theorem generates (m : Actions o) (h : Derives (typed [] (Church.typeOf sig) v))
    (e r : A) (j : r ≠ o.const Observer.universeKey) (ops : Fin n → A) :
    Generated o sig ops (run o (o.ap (o.post (term v) e) r) ops) :=
  invariant m h _ _ j ops fun i => generated_op o ops (.symbol i)

variable {B : Type} {p : Ops B}

def both (a : Fin n → A) (b : Fin n → B) (i : Fin n) := (a i,b i)

theorem eval_zip (a : Fin n → A) (b : Fin n → B) (t : Church.Tree n) :
    eval (zip o p) (both a b) t = (eval o a t,eval p b t) := by
  induction t with
  | symbol => rfl
  | app f x ih jh => rw [eval,ih,jh]; rfl

theorem run_zip (a : Fin n → A) (b : Fin n → B) (x : A) (y : B) :
    run (zip o p) (x,y) (both a b) = (run o x a,run p y b) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [run,run,run]
    exact ih (fun i => a i.succ) (fun i => b i.succ) _ _

def marker := concrete.const Term.bottom

theorem laws : Actions concrete :=
  actions (certified_interpretation (Restriction.sound false))
    (Restriction.supports false).collection.base

theorem apart : marker ≠ concrete.const Observer.universeKey :=
  (extremes (Restriction.supports false) (certified_interpretation (Restriction.sound false))).1

def trace (sig : Signature n) (v : X) :=
  run concrete (concrete.ap (concrete.post (term v) marker) marker) (Recording.inputs sig)

/-- All ambient arguments are allowed, including the self code. -/
def Represents (v : X) (t : Church.Tree n) :=
  ∀ {A : Type} {o : Ops A}, Actions o → ∀ (e r : A) (ops : Fin n → A),
    run o (o.ap (o.post (term v) e) r) ops = eval o ops t

theorem uniform (h : Derives (typed [] (Church.typeOf sig) v))
    {t : Church.Tree n} (i : Recording.record t = trace sig v) : Represents v t := by
  intro A o m e r ops
  have j : (marker,r) ≠ (zip concrete o).const Observer.universeKey :=
    fun k => apart (congrArg Prod.fst k)
  obtain ⟨z,k,w⟩ := generates (laws.zip m) h (marker,e) (marker,r) j (both (Recording.inputs sig) ops)
  rw [eval_zip] at w
  change (_,_) = run _ (_,_) _ at w
  rw [run_zip,Recording.exact k] at w
  have l : Recording.record z = trace sig v := congrArg Prod.fst w
  have s := Recording.injective (l.trans i.symm)
  subst z
  exact (congrArg Prod.snd w).symm

theorem canonical (h : Derives (typed [] (Church.typeOf sig) v)) :
    ∃! t, Church.Fits sig 0 t ∧ Represents v t := by
  obtain ⟨t,i,k⟩ := generates laws h marker marker apart (Recording.inputs sig)
  rw [Recording.exact i] at k
  refine ⟨t,⟨i,uniform h k⟩,?_⟩
  rintro y ⟨j,l⟩
  apply Recording.injective
  exact (Recording.exact j).symm.trans ((l laws marker marker (Recording.inputs sig)).symm.trans k.symm)

end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
