module

public import Hstar.Projection.Programs
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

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

/-- A one-element input domain distinguishes guarded validity from raw equality. -/
theorem singleton_test :
    Valid (value (Query.mk (.bind F I .result) I F).project) ∧
      ¬ Proves theory (.eq I F) := by
  constructor
  · rw [Query.meaning,Domain.agrees]
    intro l
    have h : run (value F) (value I) l = value I := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have step : value F •ₐ a •ₐ value I = value I := by rw [value_app,vk,vi]
        rw [run,step,ih]
    rw [h]
    simp only [Domain.agrees,vi,value_app,vk]
  intro h
  have k : value I = value F := h.sound certified
  have i := congrArg (app · (value K)) k
  rw [vi,value_app,vk] at i
  exact projections_ne (i.trans k)

/-- Halving the numerator and exchanging the two arguments decreases their sum. -/
theorem descent (p q : ℕ) (hq : q ≠ 0) : p*p ≠ 2*(q*q) := by
  intro h
  have parity := congrArg (· % 2) h
  rw [Nat.mul_mod, Nat.mul_mod 2, Nat.mod_self, Nat.zero_mul, Nat.zero_mod] at parity
  have hp : p % 2 = 0 := by
    by_contra h'
    rw [show p % 2 = 1 by omega] at parity
    contradiction
  let r := p / 2
  have e : p = 2*r := by unfold r; omega
  have h' : q*q = 2*(r*r) := by
    rw [e] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← h]
    ac_rfl
  have hr : r ≠ 0 := by
    intro k
    rw [k,Nat.zero_mul,Nat.mul_zero] at h'
    exact (Nat.mul_ne_zero hq hq) h'
  exact descent q r hr h'
termination_by p+q
decreasing_by omega

/-- A semantic check of the statement, independent of Horn derivability. -/
theorem irrational_valid : Valid (value irrational.project) :=
  irrational_meaning.mpr descent

/-! ## Typed input to the projection

A context specifies how to supply one Lean input to a compiled operation.
Its observation can include a dependent elimination after the guarded arguments.
-/

structure Inputs (α : Type u) where
  domain : Domain
  supply : α → Completion → Completion
  respect : ∀ u v, domain.agrees u v → ∀ x, supply x u = supply x v

structure Operation (d : Inputs α) (b : β → Completion) (f : α → β) where
  term : Term
  run : ∀ x, d.supply x (value term) = b (f x)

namespace Operation
variable {d : Inputs α} {h : α → β}

/-- Compile the pointwise equation between two Lean functions at one representation. -/
def compare (p : Operation d b f) (q : Operation d b h) : Query :=
  ⟨d.domain,p.term,q.term⟩

theorem read (p : Operation d b f) (q : Operation d b h) (hb : Function.Injective b)
    (k : Valid (value (p.compare q).project)) (x : α) : f x = h x := by
  have i := d.respect _ _ ((Query.meaning _).mp k) x
  change d.supply x (value p.term) = d.supply x (value q.term) at i
  rw [p.run,q.run] at i
  exact hb i

theorem conclude (p : Operation d b f) (q : Operation d b h) (hb : Function.Injective b)
    (k : Proves theory (truth (p.compare q).project)) : ∀ x, f x = h x :=
  p.read q hb ((validity _).mp (k.sound certified))

end Operation

def listInputs (a : α → Completion) : Inputs (List α) where
  domain := overLists
  supply xs u := u •ₐ listName a xs
  respect u v h _ := (lists_iff u v).mp ((Domain.exact overLists u v).mpr h) _

theorem list_injective (ha : Function.Injective a) : Function.Injective (listName a) := by
  intro xs ys h
  apply ScottData.LeanVec.cancel ha _ _ _ h
  have k := congrArg (app (value ScottData.count)) h
  rw [listName,listName,ScottData.count_at,ScottData.count_at,List.length_map,List.length_map] at k
  exact ScottData.unique_size k

def Realizer.onList {h : List α → β} (p : Realizer (listName a) b h) :
    Operation (listInputs a) b h := ⟨p.term,p.run⟩

/-- The index and vector share their length. At length zero there is no input. -/
abbrev Position (α : Type u) := Σ n, Vector α n × Fin n

def vectorInputs (a : α → Completion) : Inputs (Position α) where
  domain := overLists
  supply x u := u •ₐ ScottData.LeanVec.name a x.2.1 •ₐ numeral x.2.2.val
  respect u v h x := congrArg (app · (numeral x.2.2.val))
    ((lists_iff u v).mp ((Domain.exact overLists u v).mpr h) _)

def Realizer.index (p : Realizer a b f) :
    Operation (vectorInputs a) b (fun x => f (x.2.1.get x.2.2)) where
  term := lookup p.term
  run x := p.get x.2.1 x.2.2

def Operation.mapInput {h : Position β → γ} (q : Operation (vectorInputs b) c h)
    (p : Realizer a b f) : Operation (vectorInputs a) c
      (fun x => h ⟨x.1,x.2.1.map f,x.2.2⟩) where
  term := q.term ◆ mapList p.term
  run x := by
    change value (q.term ◆ mapList p.term) •ₐ _ •ₐ _ = _
    rw [value_comp,comp_apply,p.vector]
    exact q.run ⟨x.1,x.2.1.map f,x.2.2⟩

def numberInputs : Inputs (ℕ × ℕ) where
  domain := overNumbers
  supply x u := u •ₐ numeral x.1 •ₐ numeral x.2
  respect u v h x := by
    have k := (Domain.exact overNumbers u v).mpr h
    change value (numbers ◆ post numbers) •ₐ u = value (numbers ◆ post numbers) •ₐ v at k
    rw [value_comp,comp_apply,comp_apply,numbers_iff] at k
    have m := k x.1
    rw [post,value_app,vb,vb,numbers_iff] at m
    exact m x.2

def binaryNat (op : ℕ → ℕ → ℕ) (t : Term)
    (run : ∀ m n, value t •ₐ numeral m •ₐ numeral n = numeral (op m n)) :
    Operation numberInputs numeral (fun x => op x.1 x.2) := ⟨t,fun x => run x.1 x.2⟩

def Operation.flip {h : ℕ × ℕ → β} (p : Operation numberInputs b h) :
    Operation numberInputs b (fun x => h x.swap) where
  term := C ▹ p.term
  run x := by
    change value (C ▹ p.term) •ₐ _ •ₐ _ = _
    rw [value_app,vc]
    exact p.run x.swap

theorem maps_read (p : Realizer a b f) (q : Realizer b c g) (hc : Function.Injective c)
    (h : Valid (value (maps p.term q.term).project)) (xs : List α) :
    (xs.map f).map g = xs.map (g ∘ f) :=
  (q.map.comp p.map).onList.read (q.comp p).map.onList (list_injective hc) h xs

theorem vectors_read (p : Realizer a b f) (hb : Function.Injective b)
    (h : Valid (value (vectors p.term).project)) {n : ℕ} (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) :=
  ((Realizer.id b).index.mapInput p).read p.index hb h ⟨n,v,i⟩

theorem list_result (p : Realizer a b f) (q : Realizer b c g) (hc : Function.Injective c)
    (xs : List α) : (xs.map f).map g = xs.map (g ∘ f) :=
  (q.map.comp p.map).onList.conclude (q.comp p).map.onList (list_injective hc)
    (maps_replay p.term q.term) xs

theorem vector_result (p : Realizer a b f) (hb : Function.Injective b)
    {n : ℕ} (xs : Vector α n) (i : Fin n) : (xs.map f).get i = f (xs.get i) :=
  ((Realizer.id b).index.mapInput p).conclude p.index hb (vectors_replay p.term) ⟨n,xs,i⟩

theorem sum_result (x y : ℕ) : x + y = y + x :=
  let p := binaryNat (· + ·) addition read_add
  p.conclude p.flip (fun _ _ => num_inj) sums_replay (x,y)

/-! ## Local alternatives for the arithmetic cost comparison

These equations leave the named actions in the membership interpretation
unchanged. Doubling by addition is justified only on numeral inputs.
-/
namespace Compact

def same := fold (Term.pair ▹ K ▹ (K ▹ F)) (post (Term.pair ▹ F))
def sq := Term.w ▹ multiply
def twice := Term.w ▹ addition

/-- Hold the multiplier fixed and iterate addition of it, starting at zero. -/
def product := Term.leastFixedPoint ◆ post (Term.pair ▹ K) ◆ Term.b ◆ addition

theorem read_product (n m : ℕ) : value product •ₐ numeral n •ₐ numeral m = numeral (n*m) := by
  let step := comp (value Term.pair •ₐ value K) (value Term.b •ₐ (value addition •ₐ numeral n))
  let t := value Term.leastFixedPoint •ₐ step
  have u (x : Completion) :
      t •ₐ x = x •ₐ value K •ₐ (value Term.b •ₐ (value addition •ₐ numeral n) •ₐ t) := by
    conv_lhs => rw [show t = step •ₐ t from UniqueFix.unfold step]
    unfold step
    rw [comp_apply]
    exact Horn.pair_at ..
  simp only [product,post,value_comp,value_app,comp_apply]
  change t •ₐ numeral m = _
  induction m with
  | zero =>
    rw [u,show numeral 0 = value K from rfl,vk,Nat.mul_zero]
    rfl
  | succ m ih =>
    rw [u,select_succ,vb,ih,read_add,Nat.mul_succ,Nat.add_comm]

def diagonal := Term.w ▹ product

theorem read_diagonal (n : ℕ) : value diagonal •ₐ numeral n = numeral (n*n) := by
  rw [diagonal,value_app,show value Term.w = embed (Algebra.denote Term.w) by rfl,
    copy_apply,read_product]

def doubled := twice ◆ diagonal ◆ R
def rootTwo : Query := ⟨overNumbers,pre doubled ◆ same ◆ diagonal,K ▹ (K ▹ F)⟩

theorem same_eq : value same = value sameNat := by
  have t : value (Term.pair ▹ K ▹ (K ▹ F)) = value (DataTerms.cases K (K ▹ F)) := by
    apply ext_app
    intro x
    rw [value_app,value_app]
    change pair _ _ •ₐ x = _
    rw [Horn.pair_at]
    simp only [DataTerms.cases,value_comp,value_app,comp_apply,vc,vi]
  have op : value (Term.pair ▹ F) = value (C ▹ (C ▹ I ▹ F)) := by
    apply ext_app
    intro r
    apply ext_app
    intro x
    rw [value_app Term.pair]
    change pair _ _ •ₐ x = _
    rw [Horn.pair_at]
    simp only [value_app,vc,vi]
  unfold same sameNat fold post
  rw [value_app,value_app,value_comp,value_comp,value_app,t,value_app Term.pair,
    value_app Term.b,op,value_app Term.b]

theorem square_eq : value sq = value square := by
  apply ext_app
  intro x
  rw [sq,square,value_app,value_app,value_app,vs,vi]
  exact copy_apply _ _

theorem read_twice (n : ℕ) :
    value twice •ₐ numeral n = numeral (2*n) := by
  rw [twice,value_app,show value Term.w = embed (Algebra.denote Term.w) by rfl,
    copy_apply,read_add,two_mul]

theorem read_doubled (n : ℕ) :
    value doubled •ₐ numeral n = numeral (2*((n+1)*(n+1))) := by
  rw [doubled,value_comp,value_comp,comp_apply,comp_apply,succ_at,read_diagonal,read_twice]

theorem agrees : Valid (value rootTwo.project) ↔ Valid (value irrational.project) := by
  rw [rootTwo,irrational,on_numbers,on_numbers]
  refine forall_congr' fun m => forall_congr' fun n => ?_
  simp only [pre,value_comp,value_app,comp_apply,vc,vb,read_diagonal,read_square,same_eq,read_double,read_doubled]

end Compact

end Hstar.Observation.Completion.Projection
