module

public import Hstar.Oracle.IndexedLanguage
public import Hstar.Oracle.FirstOrderAbstraction
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Small equational background for recursive inequalities

All background equations express algebraic laws at finite arities.
Leastness will come from membership stages.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Indexed (combine)
open DataTerms (value value_bot)
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => Term.bottom

local infixl:70 " ⋆ₐ " => Exp.ap
variable {A : Type} {o : Ops A} {s : Bundle} {n : Nat}

namespace Ordered

def join (x y : Exp n) : Exp n := Exp.post .j x ⋆ₐ y

def background : List Equation :=
  [⟨1,join (.lit BOT) ((Exp.var 0)),(Exp.var 0)⟩,
   ⟨1,join ((Exp.var 0)) ((Exp.var 0)),(Exp.var 0)⟩,
   ⟨2,join ((Exp.var 0)) ((Exp.var 1)),join ((Exp.var 1)) ((Exp.var 0))⟩,
   ⟨3,join (join ((Exp.var 0)) ((Exp.var 1))) ((Exp.var 2)),join ((Exp.var 0)) (join ((Exp.var 1)) ((Exp.var 2)))⟩,
   ⟨3,join ((Exp.var 0) ⋆ₐ (Exp.var 1)) ((Exp.var 0) ⋆ₐ join ((Exp.var 1)) ((Exp.var 2))),(Exp.var 0) ⋆ₐ join ((Exp.var 1)) ((Exp.var 2))⟩,
   ⟨3,join ((Exp.var 0)) ((Exp.var 1)) ⋆ₐ (Exp.var 2),join ((Exp.var 0) ⋆ₐ (Exp.var 2)) ((Exp.var 1) ⋆ₐ (Exp.var 2))⟩,
   ⟨3,Exp.post .b ((Exp.var 0)) ⋆ₐ (Exp.var 1) ⋆ₐ (Exp.var 2),(Exp.var 0) ⋆ₐ ((Exp.var 1) ⋆ₐ (Exp.var 2))⟩,
   ⟨1,.post Y ((Exp.var 0)),(Exp.var 0) ⋆ₐ (.post Y ((Exp.var 0)))⟩]

end Ordered

def Below (o : Ops A) (x y : A) := Indexed.combine o x y = y
def product (o : Ops A) (f g : A) := o.ap (o.post .b f) g

structure Ordered (o : Ops A) : Prop where
  bottom : ∀ x, Below o (o.const BOT) x
  idem : ∀ x, Below o x x
  comm : ∀ x y, Indexed.combine o x y = Indexed.combine o y x
  assoc : ∀ x y z, Indexed.combine o (Indexed.combine o x y) z =
    Indexed.combine o x (Indexed.combine o y z)
  mono : ∀ f x y, Below o (o.ap f x) (o.ap f (Indexed.combine o x y))
  distribute : ∀ f g x, o.ap (Indexed.combine o f g) x = Indexed.combine o (o.ap f x) (o.ap g x)
  compose : ∀ f g x, o.ap (product o f g) x = o.ap f (o.ap g x)
  fixed : ∀ f, o.post Y f = o.ap f (o.post Y f)

namespace Ordered
local notation "j" => Indexed.combine
private def x0 (x : A) : Fin 1 → A := fun _ => x
private def x1 (x y : A) : Fin 2 → A := Fin.cases x (fun _ => y)
private def x2 (x y z : A) : Fin 3 → A := Fin.cases x (Fin.cases y (fun _ => z))

theorem iff : (∀ i ∈ background, Equation.Valid i o) ↔ Ordered o := by
  simp only [background,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨fun x => a (x0 x),fun x => b (x0 x),fun x y => c (x1 x y),
      fun x y z => d (x2 x y z),fun x y z => e (x2 x y z),fun x y z => f (x2 x y z),
      fun x y z => g (x2 x y z),fun x => h (x0 x)⟩
  intro k
  exact ⟨fun v => k.bottom (v 0),fun v => k.idem (v 0),fun v => k.comm (v 0) (v 1),
    fun v => k.assoc (v 0) (v 1) (v 2),fun v => k.mono (v 0) (v 1) (v 2),
    fun v => k.distribute (v 0) (v 1) (v 2),fun v => k.compose (v 0) (v 1) (v 2),
    fun v => k.fixed (v 0)⟩

theorem concrete_join (x y : Completion) : j concrete x y = x ⊔ y := j_apply ..

theorem concrete_le (x y : Completion) : Below concrete x y ↔ x ≤ y := by
  rw [Below,concrete_join,sup_eq_right]

theorem model : Ordered concrete := by
  refine ⟨fun x => (concrete_le ..).mpr ?_,fun _ => (concrete_le ..).mpr le_rfl,
    ?_,?_,?_,?_,fun f g x => comp_apply f g x,UniqueFix.unfold⟩
  · change value BOT ≤ _
    rw [value_bot]
    exact embed_bot_le _
  · intro x y
    rw [concrete_join,concrete_join,sup_comm]
  · intro x y z
    simp only [concrete_join,sup_assoc]
  · intro f x y
    rw [concrete_le,concrete_join]
    exact app_mono le_rfl le_sup_left
  intro f g x
  rw [concrete_join,concrete_join]
  exact sup_app ..

theorem certified : Certified (close background) := close_ok _ (iff.mpr model)

end Ordered
end Hstar.Observation.Completion.Reflection.FirstOrder
