module

public import Hstar.Oracle.InternalNames
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.ObserverOrder

/-! # The greatest vanishing test as a consequence of two annihilator requests -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Collection
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP
variable {f g p x y z : A}

def Zero (o : Ops A) (X : A → Prop) (f : A) := ∀ x, X x → o.ap f x = o.const BOT
def Witness (o : Ops A) (X : A → Prop) (p : A) :=
  ∀ f, o.ap p f = o.const BOT ↔ Zero o X f

def Greatest (o : Ops A) (X : A → Prop) (g : A) := ∀ f, Below o f g ↔ Zero o X f

def evalSet (o : Ops A) (q : Form (n + 1)) (v : Fin n → A) (x : A) :=
  q.holds o (Fin.cases x v)

namespace Interp
variable (a : Interp o b s) {X : A → Prop}
include a

theorem sup_test (q : Form (n + 1)) (v : Fin n → A) :
    ∃ g, ∀ x, (g •ₐ x = lo ↔ ∀ f, evalSet o q v f → f •ₐ x = lo) ∧
      (g •ₐ x = hi ↔ ¬ ∀ f, evalSet o q v f → f •ₐ x = lo) := by
  obtain ⟨p,k⟩ := a.witnesses q v
  refine ⟨o.const D ∘ₐ (p ∘ₐ o.const E),fun x => ?_⟩
  have i : p •ₐ (o.post E x) = lo ↔ ∀ f, evalSet o q v f → f •ₐ x = lo := by
    rw [k]
    exact forall_congr' fun z => by rw [a.read.eval_at a.base]; rfl
  rw [a.obs.compose,a.obs.compose,a.read.point,a.read.point,a.signs,← i]
  refine ⟨⟨fun j => ?_,fun j => by rw [j,a.obs.zero]⟩,Iff.rfl⟩
  by_contra e
  exact a.distinct (j.symm.trans ((a.signs _).mpr e))

theorem polar (k : Witness o X p) : ∃ g, Greatest o X g := by
  let q : Form 2 := .eq (.ap (.var 1) (.var 0)) (.lit BOT)
  obtain ⟨g,z⟩ := a.sup_test q (fun _ => p)
  have j (x : A) : (g •ₐ x = lo ↔ ∀ f, Zero o X f → f •ₐ x = lo) ∧
      (g •ₐ x = hi ↔ ¬ ∀ f, Zero o X f → f •ₐ x = lo) := by
    simp only [← k _]; exact z x
  refine ⟨g,fun f => ⟨fun i x m => ?_,fun i => a.obs.lift fun x => ?_⟩⟩
  · have h := (j x).1.mpr fun _ y => y x m
    have t := a.obs.ap i x
    rw [h] at t
    exact a.obs.bottom_eq t
  by_cases t : ∀ f, Zero o X f → f •ₐ x = lo
  · rw [t f i]; exact a.obs.bottom _
  rw [(j x).2.mpr t]
  exact a.greatest _

theorem strongest (q : Form (n + 1)) (v : Fin n → A) :
    ∃ g, Greatest o (evalSet o q v) g := by
  obtain ⟨p,k⟩ := a.witnesses q v
  exact a.polar (p := p) k

theorem normalized (k : Witness o X p) (l : Greatest o X g) : Name o g (o.const D ∘ₐ p) := by
  intro y
  rw [a.obs.compose,a.read.point,a.signs,l,← k]
  refine ⟨⟨fun j => ?_,fun j => by rw [j,a.obs.zero]⟩,Iff.rfl⟩
  by_contra e
  exact a.distinct (j.symm.trans ((a.signs _).mpr e))

theorem equivalent : (∃ p, Witness o X p) ↔ ∃ g, Greatest o X g := by
  refine ⟨fun ⟨_,k⟩ => a.polar k,fun ⟨g,h⟩ => ?_⟩
  obtain ⟨p,t⟩ := a.principal g
  exact ⟨p,fun f => (t f).1.trans (h f)⟩

end Interp
end Collection
end Hstar.Observation.Completion.Reflection.FirstOrder
