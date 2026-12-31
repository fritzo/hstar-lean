module

public import Hstar.Oracle.RestrictionBasis
import Hstar.Oracle.InternalCollection
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramBeta
import Hstar.Oracle.ProgramInduction

/-! # Closing and validating four unconditional laws on at most two variables -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local notation "lo" => o.const BOT
local notation "hi" => o.const Term.top
variable {p : A}

theorem test_of_law (a : Collection.Interp o b s) (d : Model o) (x p : A) :
    Below o (o.post E x ∘ₐ u (guard o x p))
      (o.post E x ⊔ₐ o.post K (o.post D (p •ₐ x))) := by
  have m := a.read
  apply d.lift; intro g
  rw [d.compose,d.distribute,m.eval_at a.base,m.eval_at a.base,m.konst a.base]
  by_cases i : p •ₐ x = lo
  · rw [i,a.obs.zero,a.obs.join_bot]
    apply d.restrict
    intro h
    rw [Four.guard_at a,i,a.obs.bot_join]
    exact d.idem _
  rw [(a.signs _).mpr i]
  exact d.trans (a.greatest _) (d.right ..)

theorem four_model : Four concrete := by
  have a := (Collection.instance_base false).interpret
    (certified_interpretation (Collection.sound _))
  have d : Model concrete := ⟨Ordered.model,Observed.model.ext,model⟩
  refine ⟨fun f => d.join_le ?_ (d.up _),?_,?_,test_of_law a d⟩
  · apply d.lift; intro g
    rw [a.read.point,a.read.identity]
    exact d.rise ..
  · intro f
    apply d.ext; intro g
    rw [d.compose,d.stable]
  intro f g
  change app (app (DataTerms.value U) f) g = Indexed.combine concrete
    (comp (embed Behavior.div) (app (app (DataTerms.value U) f) (DataTerms.value BOT)))
    (comp g (app (app (DataTerms.value U) f) (DataTerms.value I)))
  rw [Ordered.concrete_join,Dependent.Domain.Spell.classifier_value,DataTerms.value_bot,
    (Dependent.Domain.classify_code _).binary]
  have i := Dependent.Domain.classify_code f
  exact (congrArg (fun r => app r g) i.shape.symm).trans (Dependent.Domain.at_arg ..)

namespace Four
open Ordered (join)
local infixl:70 " •ₑ " => Exp.ap
def comp (a b : Exp n) := Exp.ap (.post .b a) b
def bound (l r : Exp n) : Equation := ⟨n,join l r,r⟩

def equations : List Equation :=
  let x := (Exp.var 0 : Exp 2)
  let y := (Exp.var 1 : Exp 2)
  let z := (Exp.var 0 : Exp 1)
  let t := comp (.post .j y) (comp (.lit K) (.post E x))
  let r := Exp.post U x
  [bound (join (.lit I) z) (.post U z),
   ⟨1,comp (.post U z) (.post U z),.post U z⟩,
   ⟨2,r •ₑ y,join (comp (.lit D) (r •ₑ .lit BOT)) (comp y (r •ₑ .lit I))⟩,
   bound (comp (.post E x) (.post U t)) (join (.post E x) (.post K (.post D (y •ₑ x))))]

theorem description : (∀ i ∈ equations, Equation.Valid i o) ↔ Four o := by
  simp only [equations,bound,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨i,j,k,l⟩
    let w (x y : A) : Fin 2 → A := Fin.cases x (fun _ => y)
    exact ⟨fun x => i (fun _ => x),fun x => j (fun _ => x),
      fun x y => k (w x y),fun x y => l (w x y)⟩
  exact fun h => ⟨fun v => h.above (v 0),fun v => h.stable (v 0),
    fun v => h.action (v 0) (v 1),fun v => h.test (v 0) (v 1)⟩

theorem certified : Certified (close equations) :=
  close_ok _ (description.mpr four_model)

theorem recover (m : Interprets o s) (k : close equations ⊆ s) : Four o :=
  description.mp (m.equations k)

end Four
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
