module

public import Hstar.Projection.Programs
import Hstar.Oracle.CompletedOrder

/-! # Projection of universally quantified program equations

Each binder specifies a seed and a family of transitions. Compile equality
under a binder by comparing the two traces on the same generated inputs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work TraceTest
open DataTerms (value value_app value_comp)
open ScottData (encode put cons vk vi vb vc vs)
open Cut (numeral num_inj)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "F" => (K ▹ I)
local notation "C" => Term.c
local notation "R" => Term.inr

/-- A telescope of generated inputs ending in program equality. -/
inductive Domain where
  | result
  | bind (step seed : Term) (body : Domain)

namespace Domain

def guard : Domain → Term
  | .result => I
  | .bind d z .result => observe d z
  | .bind d z (.bind a b t) => observe d z ◆ post (guard (.bind a b t))

def agrees : Domain → Completion → Completion → Prop
  | .result, f, g => f = g
  | .bind d z t, f, g => ∀ l,
    let x := run (value d) (value z) l
    t.agrees (f •ₐ x) (g •ₐ x)

theorem exact (t : Domain) (f g : Completion) :
    value t.guard •ₐ f = value t.guard •ₐ g ↔ t.agrees f g := by
  induction t generalizing f g with
  | result => rw [guard,vi,vi,agrees]
  | bind d z t ih =>
    cases t with
    | result => rw [guard,observe_value,test_eq,agrees]; rfl
    | bind a b t =>
      rw [guard,value_comp,comp_apply,comp_apply,observe_value,test_eq,agrees]
      simp only [post,value_app,vb,ih]

/-- Expose the outer observer to avoid an extra composition in the graph. -/
def close : Domain → Term → Term
  | .result, f => f
  | .bind d z .result, f => observe d z ▹ f
  | .bind d z (.bind a b t), f => observe d z ▹ (guard (.bind a b t) ◆ f)

theorem close_value (t : Domain) (f : Term) : value (t.close f) = value t.guard •ₐ value f := by
  cases t with
  | result => rw [close,guard,vi]
  | bind d z t =>
    cases t with
    | result => rw [close,guard,value_app]
    | bind => rw [guard,close,value_app,value_comp,value_comp,comp_apply,post,value_app]; rfl

end Domain

structure Query where
  inputs : Domain
  lhs : Term
  rhs : Term

def Query.project (q : Query) := Flat.Spell.atom (q.inputs.close q.lhs) (q.inputs.close q.rhs)

theorem Query.meaning (q : Query) :
    Valid (value q.project) ↔ q.inputs.agrees (value q.lhs) (value q.rhs) := by
  rw [project,← validity,valid_atom,Domain.close_value,Domain.close_value,Domain.exact]

def Query.trace (q : Query) (p : Eqn (q.inputs.close q.lhs) (q.inputs.close q.rhs)) :
    Deduction (truth q.project) := p.valid

def overLists := Domain.bind cons K .result
def overNumbers := Domain.bind next K (.bind next K .result)

def maps (f g : Term) : Query := ⟨overLists,mapList g ◆ mapList f,mapList (g ◆ f)⟩
def vectors (f : Term) : Query := ⟨overLists,lookup I ◆ mapList f,lookup f⟩
def sums : Query := ⟨overNumbers,addition,C ▹ addition⟩

theorem maps_replay (f g : Term) : Proves theory (truth (maps f g).project) :=
  (maps f g).trace (mapComp f g) |>.proves

theorem vectors_replay (f : Term) : Proves theory (truth (vectors f).project) :=
  (vectors f).trace (getMap f) |>.proves

theorem sums_replay : Proves theory (truth sums.project) := (sums.trace addComm).proves

theorem on_lists (f g : Term) :
    Valid (value (Query.mk overLists f g).project) ↔
      ∀ xs, value f •ₐ encode xs = value g •ₐ encode xs := by
  change Valid (value (Flat.Spell.atom (lists ▹ f) (lists ▹ g))) ↔ _
  rw [← validity,valid_atom,value_app,value_app,lists_iff]

theorem on_numbers (f g : Term) :
    Valid (value (Query.mk overNumbers f g).project) ↔
      ∀ m n, value f •ₐ numeral m •ₐ numeral n = value g •ₐ numeral m •ₐ numeral n := by
  change Valid (value (Flat.Spell.atom (numbers ▹ (numbers ◆ f))
    (numbers ▹ (numbers ◆ g)))) ↔ _
  rw [← validity,valid_atom,value_app,value_app,numbers_iff]
  simp only [value_comp,comp_apply,numbers_iff]

theorem sums_meaning :
    Valid (value sums.project) ↔ ∀ m n : ℕ, m + n = n + m := by
  rw [sums,on_numbers]
  simp only [value_app,vc,read_add]
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨num_inj,congrArg numeral⟩

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
variable {a : α → Completion} {b : β → Completion} {c : γ → Completion}
variable {f : α → β} {g : β → γ}

def Realizer.comp (q : Realizer b c g) (p : Realizer a b f) : Realizer a c (g ∘ f) where
  term := q.term ◆ p.term
  run x := by rw [value_comp,comp_apply,p.run,q.run]; rfl

def Realizer.id (a : α → Completion) : Realizer a a id where
  term := I
  run x := vi (a x)

theorem maps_read (p : Realizer a b f) (q : Realizer b c g) (hc : Function.Injective c)
    (h : Valid (value (maps p.term q.term).project)) (xs : List α) :
    (xs.map f).map g = xs.map (g ∘ f) := by
  have k := (on_lists _ _).mp h (xs.map a)
  change value (q.map.comp p.map).term •ₐ listName a xs =
    value (q.comp p).map.term •ₐ listName a xs at k
  rw [Realizer.run,Realizer.run] at k
  exact ScottData.LeanVec.cancel hc _ _ (by simp) k

theorem vectors_read (p : Realizer a b f) (hb : Function.Injective b)
    (h : Valid (value (vectors p.term).project)) {n : ℕ} (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := by
  have k := (on_lists _ _).mp h (v.toList.map a)
  change value (lookup I ◆ mapList p.term) •ₐ ScottData.LeanVec.name a v =
    value (lookup p.term) •ₐ ScottData.LeanVec.name a v at k
  rw [value_comp,comp_apply,p.vector] at k
  apply hb
  exact ((Realizer.id b).get (v.map f) i).symm.trans
    ((congrArg (app · (numeral i.val)) k).trans (p.get v i))


/-- Compare two Scott numerals, returning the first or second projection. -/
def sameNat := fold (DataTerms.cases K (K ▹ F)) (post (C ▹ (C ▹ I ▹ F)))

theorem read_same (m n : ℕ) :
    value sameNat •ₐ numeral m •ₐ numeral n = if m = n then value K else value F := by
  have test (a b : Term) (x : Completion) :
      value (DataTerms.cases a b) •ₐ x = x •ₐ value a •ₐ value b := by
    simp only [DataTerms.cases,value_comp,value_app,comp_apply,vc,vi]
  have step (r x : Completion) :
      value (C ▹ (C ▹ I ▹ F)) •ₐ r •ₐ x = x •ₐ value F •ₐ r := by
    rw [value_app,vc,value_app,value_app,vc,vi]
  induction m generalizing n with
  | zero =>
    rw [sameNat,read_fold,show numeral 0 = value K from rfl,vk,test]
    cases n with
    | zero => exact vk _ _
    | succ n => rw [select_succ,value_app,vk,ite_eq_right (Nat.zero_ne_add_one n)]
  | succ m ih =>
    rw [sameNat,read_fold,select_succ,← sameNat,post,value_app,vb,step]
    cases n with
    | zero => exact vk _ _
    | succ n => rw [select_succ,ih]; simp

theorem projections_ne : value K ≠ value F := by
  intro h
  have k := congrArg (fun f => f •ₐ numeral 0 •ₐ numeral 1) h
  rw [vk,value_app,vk,vi] at k
  exact Nat.zero_ne_one (num_inj k)

def square := Term.s ▹ multiply ▹ I
def two := R ▹ (R ▹ K)
def doubleSquare := (multiply ▹ two) ◆ square ◆ R

theorem read_square (n : ℕ) : value square •ₐ numeral n = numeral (n*n) := by
  rw [square,value_app,value_app,vs,vi,read_mul]

theorem read_two : value two = numeral 2 := by
  rw [two,value_app,value_app,show value K = numeral 0 from rfl,succ_at,succ_at]

theorem read_double (n : ℕ) :
    value doubleSquare •ₐ numeral n = numeral (2*((n+1)*(n+1))) := by
  rw [doubleSquare,value_comp,value_comp,comp_apply,comp_apply,succ_at,read_square,
    value_app,read_two,read_mul]

/-- Enumerate positive denominators as successors, so zero needs no special test. -/
def irrational : Query :=
  ⟨overNumbers,pre doubleSquare ◆ sameNat ◆ square,K ▹ (K ▹ F)⟩

theorem irrational_meaning :
    Valid (value irrational.project) ↔ ∀ p q : ℕ, q ≠ 0 → p*p ≠ 2*(q*q) := by
  rw [irrational,on_numbers]
  have check (p q : ℕ) :
      value irrational.lhs •ₐ numeral p •ₐ numeral q =
        value irrational.rhs •ₐ numeral p •ₐ numeral q ↔ p*p ≠ 2*((q+1)*(q+1)) := by
    change value (pre doubleSquare ◆ sameNat ◆ square) •ₐ _ •ₐ _ =
      value (K ▹ (K ▹ F)) •ₐ _ •ₐ _ ↔ _
    rw [value_comp,value_comp,comp_apply,comp_apply,read_square,pre,value_app,value_app,
      vc,vb,read_double,value_app,vk,value_app,vk,read_same]
    split <;> simp_all [projections_ne]
  constructor
  · intro h p q hq
    cases q with
    | zero => exact (hq rfl).elim
    | succ q => exact (check p q).mp (h p q)
  · intro h p q
    exact (check p q).mpr (h p (q+1) (Nat.succ_ne_zero q))

end Hstar.Observation.Completion.Projection
