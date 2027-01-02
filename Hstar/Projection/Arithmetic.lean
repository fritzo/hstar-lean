module

public import Hstar.Projection.Descent
public import Hstar.Oracle.FirstOrderRequest
import Hstar.Oracle.CompletedOrder

/-! # Program arithmetic on the observable number domain

An observer determines its input domain by the kernel of observation.
For the numerical trace this recovers exactly the finite Scott numerals.
Application trees keep the interpretations of compound terms compositional.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Arithmetic
open Reflection Work FirstOrder
open DataTerms (value)
open Cut (numeral num_inj)
open ScottData (vi vb vs vc vk)
variable {A : Type} {k : ℕ}

def Number (o : Ops A) (x : A) :=
  ∀ f g, o.ap (o.const numbers) f = o.ap (o.const numbers) g → o.ap f x = o.ap g x

theorem number_iff (x : Completion) : Number concrete x ↔ ∃ i, x = numeral i := by
  constructor
  · intro h
    apply (Cut.number_iff _).mp
    have j (n : ℕ) := (Cut.number_iff _).mpr (Exists.intro n rfl)
    constructor
    · exact (h (embed DiscreteTestable.nat.cast) (value .identity)
        ((numbers_iff ..).mpr fun n => (j n).1.trans (vi _).symm)).trans (vi _)
    exact (h (embed DiscreteTestable.nat.test) (app (value .k) (value .identity))
      ((numbers_iff ..).mpr fun n => (j n).2.trans (vk _ _).symm)).trans (vk _ _)
  rintro ⟨n,rfl⟩ f g i
  exact (numbers_iff ..).mp i n

def num (i : Fin k) : Form k :=
  .all (.all (.imp (.eq (.ap (.lit numbers) (.var 1)) (.ap (.lit numbers) (.var 0)))
    (.eq (.ap (.var 1) (.var i.succ.succ)) (.ap (.var 0) (.var i.succ.succ)))))

theorem num_iff (o : Ops A) (v : Fin k → A) (i : Fin k) :
    (num i).holds o v ↔ Number o (v i) := by
  simp only [num,Form.holds,Form.holds_imp,Exp.run,Number,Fin.cases_succ,Fin.cases_zero]
  rfl

def each (p : Form (k + 1)) : Form k := .all (.imp (num 0) p)

theorem each_iff (o : Ops A) (v : Fin k → A) (p : Form (k + 1)) :
    (each p).holds o v ↔ ∀ x, Number o x → p.holds o (Fin.cases x v) := by
  simp only [each,Form.holds,Form.holds_imp,num_iff,Fin.cases_zero]

/-- Closed trees with explicitly selected shared leaves. -/
inductive Tree where
  | name (t : Term)
  | ap (f x : Tree)

namespace Tree
def term : Tree → Term
  | .name t => t
  | .ap f x => .app f.term x.term

def expr : Tree → Exp k
  | .name t => .lit t
  | .ap f x => .ap f.expr x.expr

def run (o : Ops A) : Tree → A
  | .name t => o.const t
  | .ap f x => o.ap (f.run o) (x.run o)

theorem run_expr (o : Ops A) (v : Fin k → A) (t : Tree) :
    t.expr.run o v = t.run o := by
  induction t <;> simp_all [expr,Exp.run,run]

theorem actual (t : Tree) : t.run concrete = value t.term := by
  induction t with
  | name => rfl
  | ap f x i j => rw [run,i,j,term,DataTerms.value_app]; rfl

theorem unquote {s : Bundle} (i : core true ⊆ s) (t : Tree) :
    Proves s (.eq (.app (t.expr.run syntaxOps (Fin.elim0 : Fin 0 → Term)) .k) t.term) := by
  induction t with
  | name =>
    apply equations i
    apply Delta.red.beta
    rw [expr,Exp.run,syntaxOps,term,Audit.act,Audit.act,Algebra.k_apply]
  | ap f x a b =>
    refine .trans ?_ (.ap a b)
    apply equations i
    apply Delta.red.beta
    simp only [expr,Exp.run,syntaxOps,Formal.pointwise,Audit.act,Algebra.s_apply]

local infixl:70 " ◇ " => Tree.ap

def watch (f : Tree) := name numbers ◇ (name .b ◇ name numbers ◇ f)

theorem reflect {s : Bundle} (i : core true ⊆ s) {p : Form 0} (d : Proves s (claim p))
    (f g : Tree) (h : ∀ {B : Type} [Nonempty B] (o : Ops B), p.true o → f.run o = g.run o) :
    Proves s (.eq f.term g.term) := by
  have j : Proves s (claim (.eq f.expr g.expr)) := by
    apply FirstOrder.derive i d
    intro B _ o u
    rw [Form.true,Form.holds,run_expr,run_expr]
    exact h o u
  have e := (equality_exchange i (f.expr.run syntaxOps (Fin.elim0 : Fin 0 → Term))
    (g.expr.run syntaxOps Fin.elim0)).mp j
  exact .trans (.symm (unquote i f)) (.trans (.ap e (.refl _)) (unquote i g))

end Tree


def valNum (x : Exp k) : Form k :=
  .ex (.meet (num 0) (.eq (.var 0) (x.rename Fin.succ)))

theorem val_iff (o : Ops A) (v : Fin k → A) (x : Exp k) :
    (valNum x).holds o v ↔ Number o (x.run o v) := by
  simp only [valNum,Form.holds_ex,Form.holds,num_iff,Exp.run_rename,Exp.run,Fin.cases_zero]
  exact ⟨fun ⟨_,i,j⟩ => j ▸ i,fun h => ⟨_,h,rfl⟩⟩

def zero (o : Ops A) := o.const .k
def succ (o : Ops A) := o.ap (o.const .inr)
def add (o : Ops A) (x : A) := o.ap (o.ap (o.const addition) x)
def mul (o : Ops A) (x : A) := o.ap (o.ap (o.const Compact.product) x)
def twice (o : Ops A) (x : A) := add o x x
def test (o : Ops A) (x : A) := o.ap (o.ap (o.const Compact.same) x)
def no (o : Ops A) := o.ap (o.const .k) (o.const .identity)
def watch (o : Ops A) (f : A) :=
  o.ap (o.const numbers) (o.ap (o.ap (o.const .b) (o.const numbers)) f)

local notation "b" => Indexed.build
local notation "v" => Exp.var
local notation "c" => Exp.lit
local infixl:70 " ◇ " => Exp.ap
local infixr:53 " &&&ₚ " => Form.meet
local infix:55 " ≐ " => Form.eq

def actions : Form 0 :=
  .all ((c .identity ◇ v 0) ≐ v 0) &&&ₚ
  .all (.all ((c .k ◇ v 1 ◇ v 0) ≐ v 1)) &&&ₚ
  .all (.all (.all (
    (c .b ◇ v 2 ◇ v 1 ◇ v 0) ≐ (v 2 ◇ (v 1 ◇ v 0)) &&&ₚ
    (c .c ◇ v 2 ◇ v 1 ◇ v 0) ≐ (v 2 ◇ v 0 ◇ v 1) &&&ₚ
    (c .s ◇ v 2 ◇ v 1 ◇ v 0) ≐ (v 2 ◇ v 0 ◇ (v 1 ◇ v 0))))) &&&ₚ
  .all (.all ((c .w ◇ v 1 ◇ v 0) ≐ (v 1 ◇ v 0 ◇ v 0))) &&&ₚ
  .all (.all (.iff (watch (b 2) (v 1) ≐ watch (b 2) (v 0))
    (each (each ((v 3 ◇ v 1 ◇ v 0) ≐ (v 2 ◇ v 1 ◇ v 0))))))

structure Actions (o : Ops A) : Prop where
  ident : ∀ x, o.ap (o.const .identity) x = x
  const : ∀ x y, o.ap (o.ap (o.const .k) x) y = x
  blue : ∀ f g x, o.ap (o.ap (o.ap (o.const .b) f) g) x = o.ap f (o.ap g x)
  flip : ∀ f x y, o.ap (o.ap (o.ap (o.const .c) f) x) y = o.ap (o.ap f y) x
  subst : ∀ f g x, o.ap (o.ap (o.ap (o.const .s) f) g) x = o.ap (o.ap f x) (o.ap g x)
  copy : ∀ f x, o.ap (o.ap (o.const .w) f) x = o.ap (o.ap f x) x
  exact : ∀ f g, watch o f = watch o g ↔
    ∀ x, Number o x → ∀ y, Number o y → o.ap (o.ap f x) y = o.ap (o.ap g x) y

theorem actions_iff (o : Ops A) : actions.true o ↔ Actions o := by
  simp only [actions,Form.true,Form.holds,Form.holds_iff,each_iff,Exp.run]
  exact ⟨fun ⟨i,k,j,w,h⟩ => ⟨i,k,fun f g x => (j f g x).1,fun f g x => (j f g x).2.1,
    fun f g x => (j f g x).2.2,w,h⟩,fun a => ⟨a.ident,a.const,
      fun f g x => ⟨a.blue f g x,a.flip f g x,a.subst f g x⟩,a.copy,a.exact⟩⟩

theorem actions_true : actions.true concrete := by
  refine (actions_iff _).mpr ⟨vi,vk,vb,vc,vs,copy_apply,fun f g => ?_⟩
  change app (value numbers) (comp (value numbers) f) = app (value numbers) (comp (value numbers) g) ↔ _
  rw [Descent.square_iff]
  simp only [number_iff]
  constructor
  · rintro h _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact h m n
  exact fun h m n => h _ ⟨m,rfl⟩ _ ⟨n,rfl⟩


/-- Elementary rules for zero, successor and arithmetic. -/
def unary : Form 1 :=
  let x := v 0
  let s := succ (b 1)
  let d := twice (b 1)
  valNum (s x) &&&ₚ
  .neg (s x ≐ zero (b 1)) &&&ₚ
  (mul (b 1) (s (s (zero (b 1)))) x ≐ d x) &&&ₚ
  (d (s x) ≐ s (s (d x))) &&&ₚ
  .ex (.meet (num 0) (.either (v 1 ≐ twice (b 2) (v 0))
    (v 1 ≐ succ (b 2) (twice (b 2) (v 0)))))

def binary : Form 2 :=
  let x := v 1
  let y := v 0
  let s := succ (b 2)
  let d := twice (b 2)
  let a := add (b 2)
  let m := mul (b 2)
  valNum (a x y) &&&ₚ valNum (m x y) &&&ₚ
  ((a (zero (b 2)) x ≐ x) &&&ₚ (a x (zero (b 2)) ≐ x) &&&ₚ (a (s x) y ≐ s (a x y))) &&&ₚ (m x y ≐ m y x) &&&ₚ
  (m (s x) y ≐ a (m x y) y) &&&ₚ
  (a x (s y) ≐ s (a x y)) &&&ₚ
  (d (a x y) ≐ a (d x) (d y)) &&&ₚ
  .imp (d x ≐ d y) (x ≐ y) &&&ₚ
  .neg (d x ≐ s (d y)) &&&ₚ
  .imp (x ≐ y) (test (b 2) x y ≐ zero (b 2)) &&&ₚ
  .imp (.neg (x ≐ y)) (test (b 2) x y ≐ no (b 2))

def arithmetic : Form 0 :=
  valNum (zero (b 0)) &&&ₚ each unary &&&ₚ each (each binary) &&&ₚ
  each (each (each (mul (b 3) (mul (b 3) (v 2) (v 1)) (v 0) ≐
    mul (b 3) (v 2) (mul (b 3) (v 1) (v 0)))))

def Unary (o : Ops A) (x : A) :=
  Number o (succ o x) ∧ succ o x ≠ zero o ∧ mul o (succ o (succ o (zero o))) x = twice o x ∧
  twice o (succ o x) = succ o (succ o (twice o x)) ∧
  ∃ y, Number o y ∧ (x = twice o y ∨ x = succ o (twice o y))

def Binary (o : Ops A) (x y : A) :=
  Number o (add o x y) ∧ Number o (mul o x y) ∧
  (add o (zero o) x = x ∧ add o x (zero o) = x ∧ add o (succ o x) y = succ o (add o x y)) ∧
  mul o x y = mul o y x ∧
  mul o (succ o x) y = add o (mul o x y) y ∧
  add o x (succ o y) = succ o (add o x y) ∧
  twice o (add o x y) = add o (twice o x) (twice o y) ∧
  (twice o x = twice o y → x = y) ∧
  twice o x ≠ succ o (twice o y) ∧
  (x = y → test o x y = zero o) ∧ (x ≠ y → test o x y = no o)

structure Laws (o : Ops A) : Prop where
  nil : Number o (zero o)
  one : ∀ {x}, Number o x → Unary o x
  two : ∀ {x y}, Number o x → Number o y → Binary o x y
  assoc : ∀ {x y z}, Number o x → Number o y → Number o z →
    mul o (mul o x y) z = mul o x (mul o y z)

theorem arithmetic_iff (o : Ops A) : arithmetic.true o ↔ Laws o := by
  simp only [arithmetic,Form.true,Form.holds,val_iff,each_iff,unary,binary,
    Form.holds_imp,Form.holds_ex,Form.holds_either,num_iff]
  exact ⟨fun ⟨i,j,l,m⟩ => ⟨i,fun h => j _ h,fun h a => l _ h _ a,
    fun h a t => m _ h _ a _ t⟩,fun h => ⟨h.nil,fun _ => h.one,fun _ i _ => h.two i,
      fun _ i _ j _ => h.assoc i j⟩⟩

theorem num_at (n : ℕ) : Number concrete (numeral n) := (number_iff _).mpr ⟨n,rfl⟩
theorem succ_at_num (n : ℕ) : succ concrete (numeral n) = numeral (n + 1) := succ_at n
theorem add_num (m n : ℕ) : add concrete (numeral m) (numeral n) = numeral (m + n) := read_add m n
theorem mul_num (m n : ℕ) : mul concrete (numeral m) (numeral n) = numeral (m * n) := Compact.read_product m n
theorem twice_num (n : ℕ) : twice concrete (numeral n) = numeral (2 * n) := by
  rw [twice,add_num,two_mul]

theorem arithmetic_true : arithmetic.true concrete := by
  apply (arithmetic_iff _).mpr
  refine ⟨num_at 0,?_,?_,?_⟩
  · intro x i
    obtain ⟨n,rfl⟩ := (number_iff _).mp i
    simp only [Unary,succ_at_num,twice_num,mul_num,show zero concrete = numeral 0 from rfl]
    refine ⟨num_at _,fun h => Nat.succ_ne_zero n (num_inj h),trivial,
      congrArg numeral (by omega),numeral (n/2),num_at _,?_⟩
    rw [twice_num,succ_at_num]
    rcases Nat.mod_two_eq_zero_or_one n with a | a
    · exact .inl (congrArg numeral (by omega))
    exact .inr (congrArg numeral (by omega))
  · intro x y i j
    obtain ⟨m,rfl⟩ := (number_iff _).mp i
    obtain ⟨n,rfl⟩ := (number_iff _).mp j
    simp only [Binary,show zero concrete = numeral 0 from rfl,succ_at_num,twice_num,add_num,mul_num]
    have readTest : test concrete (numeral m) (numeral n) =
        if m = n then value .k else value (.app .k .identity) := by
      change app (app (value Compact.same) _) _ = _
      rw [Compact.same_eq,read_same]
    refine ⟨num_at _,num_at _,⟨congrArg numeral (Nat.zero_add _),rfl,congrArg numeral (Nat.succ_add ..)⟩,
      congrArg numeral (Nat.mul_comm ..),
      congrArg numeral (Nat.succ_mul ..),rfl,congrArg numeral (Nat.mul_add ..),?_,?_,?_,?_⟩
    · exact fun h => congrArg numeral (Nat.eq_of_mul_eq_mul_left (by decide) (num_inj h))
    · intro h
      have := num_inj h
      omega
    · intro h
      exact readTest.trans (ite_eq_left (num_inj h))
    intro h
    have a := readTest
    rw [ite_eq_right (fun i => h (congrArg numeral i)),DataTerms.value_app] at a
    exact a
  intro x y z i j l
  obtain ⟨m,rfl⟩ := (number_iff _).mp i
  obtain ⟨n,rfl⟩ := (number_iff _).mp j
  obtain ⟨k,rfl⟩ := (number_iff _).mp l
  simp only [mul_num,Nat.mul_assoc]


namespace Laws
variable {o : Ops A} (l : Laws o) {x y z : A}
include l

theorem next (i : Number o x) : Number o (succ o x) := (l.one i).1
theorem plus (i : Number o x) (j : Number o y) : Number o (add o x y) := (l.two i j).1
theorem times (i : Number o x) (j : Number o y) : Number o (mul o x y) := (l.two i j).2.1
theorem double (i : Number o x) : Number o (twice o x) :=
  l.plus i i
theorem commute (i : Number o x) (j : Number o y) :
    mul o x y = mul o y x := (l.two i j).2.2.2.1
theorem cancel (i : Number o x) (j : Number o y) :
    twice o x = twice o y → x = y := (l.two i j).2.2.2.2.2.2.2.1
theorem separate (i : Number o x) (j : Number o y) :
    twice o x ≠ succ o (twice o y) := (l.two i j).2.2.2.2.2.2.2.2.1
theorem check (i : Number o x) (j : Number o y) :
    (x = y → test o x y = zero o) ∧ (x ≠ y → test o x y = no o) :=
  (l.two i j).2.2.2.2.2.2.2.2.2

theorem evenTimes (i : Number o x) (j : Number o y) :
    mul o (twice o x) y = twice o (mul o x y) := by
  rw [← (l.one i).2.2.1,← (l.one (l.times i j)).2.2.1,l.assoc (l.next (l.next l.nil)) i j]

theorem oddTimes (i : Number o x) (j : Number o y) :
    mul o (succ o (twice o x)) (succ o (twice o y)) =
      succ o (twice o (add o (mul o x (succ o (twice o y))) y)) := by
  have t := l.next (l.double j)
  rw [(l.two (l.double i) t).2.2.2.2.1,l.evenTimes i t,
    (l.two (l.double (l.times i t)) (l.double j)).2.2.2.2.2.1,
    (l.two (l.times i t) j).2.2.2.2.2.2.1]

theorem odd_ne (i : Number o x) (j : Number o y) :
    mul o (succ o (twice o x)) (succ o (twice o x)) ≠ twice o y := by
  rw [l.oddTimes i i]
  exact Ne.symm (l.separate j (l.plus (l.times i (l.next (l.double i))) i))

theorem evenSquare (i : Number o x) :
    mul o (twice o x) (twice o x) = twice o (twice o (mul o x x)) := by
  rw [l.evenTimes i (l.double i),l.commute i (l.double i),l.evenTimes i i]

def Bad (o : Ops A) (x y : A) :=
  mul o x x = twice o (mul o (succ o y) (succ o y))

theorem mixed (i : Number o x) (j : Number o y) :
    ¬ Bad o (twice o x) (twice o y) := by
  rw [Bad,l.evenSquare i]
  intro h
  exact l.odd_ne j (l.times i i)
    (l.cancel (l.double (l.times i i))
      (l.times (l.next (l.double j)) (l.next (l.double j))) h).symm

theorem halve (i : Number o x) (j : Number o y) :
    Bad o (twice o x) (succ o (twice o y)) ↔ Bad o x y := by
  have k := l.times i i
  have a := l.times (l.next j) (l.next j)
  rw [Bad,Bad,l.evenSquare i,← (l.one j).2.2.2.1,l.evenSquare (l.next j)]
  exact ⟨fun h => l.cancel k (l.double a) (l.cancel (l.double k) (l.double (l.double a)) h),
    fun h => by rw [h]⟩

theorem descend (i : Number o x) (j : Number o y) (h : Bad o x y) :
    ∃ u w, Number o u ∧ Number o w ∧ y = succ o (add o w w) ∧ Bad o u w := by
  obtain ⟨u,p,rfl|rfl⟩ := (l.one i).2.2.2.2
  · obtain ⟨w,q,rfl|rfl⟩ := (l.one j).2.2.2.2
    · exact (l.mixed p q h).elim
    exact ⟨u,w,p,q,rfl,(l.halve p q).mp h⟩
  exact (l.odd_ne p (l.times (l.next j) (l.next j)) h).elim

end Laws


/-- The same rules, replacing only the closed premise. -/
def theory (p : Form 0) : Bundle :=
  Key.compact true p ++ (bridges ++ rows) ++ Unified.exchange.map Schema.Clause.family

theorem certified {p : Form 0} (h : p.true concrete) : Certified (theory p) :=
  ((Key.sound true p).mpr h |>.append (bridges_sound.append rows_sound)).append
    (Unified.certified.sub fun _ m => List.mem_append_right _ m)

theorem core_in (p : Form 0) : core true ⊆ theory p :=
  fun _ i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ i))

theorem fact (p : Form 0) : Proves (theory p) (claim p) := by
  have m : assume (Key.query p) ∈ theory p :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  exact (Key.derive_iff (core_in p) p).mp (.fire m (fun _ => .k) (fun _ i => nomatch i))

theorem publish {p : Form 0} {f g : Term} (h : Proves (theory p) (.eq f g)) :
    Proves (theory p) (truth (Flat.Spell.atom f g)) := by
  have m : Unified.exchange.map Schema.Clause.family ⊆ theory p := fun _ i => List.mem_append_right _ i
  have j := (equality_exchange (core_in p) f g).mpr h
  apply Proves.fire (m (.head _)) (fun _ => Flat.Spell.atom f g)
  exact fun _ i => (List.mem_singleton.mp i).symm ▸ j

def Projects (p : Form 0) (q : Query) :=
  Proves (theory p) (truth q.project) ∧
  Proves (theory p) (.eq (q.inputs.close q.lhs) (q.inputs.close q.rhs))

def atPair (o : Ops A) (t : Tree) (x y : A) := o.ap (o.ap (t.run o) x) y

theorem project (p : Form 0) (f g : Tree)
    (h : ∀ {B : Type} [Nonempty B] (o : Ops B), p.true o → watch o (f.run o) = watch o (g.run o)) :
    Projects p ⟨overNumbers,f.term,g.term⟩ := by
  have d := Tree.reflect (core_in p) (fact p) f.watch g.watch (fun o i => h o i)
  exact ⟨publish d,d⟩

namespace Tree
local infixl:70 " ⋄ " => Tree.ap
def comp (f g : Tree) := name .b ⋄ f ⋄ g
def pre (f : Tree) := name .c ⋄ name .b ⋄ f

def sq := name .w ⋄ name Compact.product
def double := name .w ⋄ name addition
def rhs := double.comp (sq.comp (name .inr))
def checker := rhs.pre.comp ((name Compact.same).comp sq)
def reject := name .k ⋄ (name .k ⋄ (name .k ⋄ name .identity))

theorem check_at {o : Ops A} (a : Actions o) (x y : A) :
    atPair o checker x y = test o (mul o x x) (twice o (mul o (succ o y) (succ o y))) := by
  simp only [atPair,checker,rhs,comp,pre,double,sq,run,a.blue,a.flip,a.copy]
  rfl

theorem reject_at {o : Ops A} (a : Actions o) (x y : A) :
    atPair o reject x y = no o := by
  simp only [atPair,reject,run,a.const]
  rfl

end Tree

theorem irr_of (p : Form 0)
    (d : ∀ {B : Type} [Nonempty B] (o : Ops B), p.true o → Actions o ∧ Laws o ∧
      ∀ x, Number o x → ∀ y, Number o y → ¬ Laws.Bad o x y) :
    Projects p irrational := by
  apply project p Tree.checker Tree.reject
  intro B _ o i
  obtain ⟨a,l,h⟩ := d o i
  apply (a.exact ..).mpr
  intro x j y k
  rw [← atPair,← atPair,Tree.check_at a,Tree.reject_at a]
  exact (l.check (l.times j j) (l.double (l.times (l.next k) (l.next k)))).2 (h x j y k)


def smaller (o : Ops A) (x y : A) := ∃ w, Number o w ∧ y = succ o (add o x w)
def hit (o : Ops A) (f x y : A) := o.ap (o.ap f x) y = zero o

def Minima (o : Ops A) := ∀ f x y, Number o x → Number o y → hit o f x y →
  ∃ u w, Number o u ∧ Number o w ∧ hit o f u w ∧
    ∀ i j, Number o i → Number o j → smaller o j w → ¬ hit o f i j

def separated : Form 0 := .neg (zero (b 0) ≐ no (b 0))
def basic := actions &&&ₚ arithmetic &&&ₚ separated

theorem basic_iff (o : Ops A) : basic.true o ↔ Actions o ∧ Laws o ∧ zero o ≠ no o :=
  and_congr (actions_iff o) (and_congr (arithmetic_iff o) Iff.rfl)

theorem basic_true : basic.true concrete := by
  refine (basic_iff _).mpr ⟨(actions_iff _).mp actions_true,(arithmetic_iff _).mp arithmetic_true,?_⟩
  have i := projections_ne
  rw [DataTerms.value_app] at i
  exact i

def found (f x y : Fin k) : Form k := (v f ◇ v x ◇ v y) ≐ c .k
def someNum (p : Form (k + 1)) := Form.ex (.meet (num 0) p)
def prior (i j : Fin k) := someNum (v j.succ ≐ succ (b (k + 1)) (add (b (k + 1)) (v i.succ) (v 0)))

theorem prior_iff (o : Ops A) (w : Fin k → A) (i j : Fin k) :
    (prior i j).holds o w ↔ smaller o (w i) (w j) := by
  simp only [prior,someNum,Form.holds_ex,Form.holds,num_iff,smaller,Fin.cases_zero]
  rfl

def minimal : Form 0 :=
  .all (each (each (.imp (found 2 1 0) (someNum (someNum
    (.meet (found 4 1 0) (each (each (.imp (prior 0 2) (.neg (found 6 1 0)))))))))))

theorem minimal_iff (o : Ops A) : minimal.true o ↔ Minima o := by
  simp only [minimal,Form.true,Form.holds,each_iff,Form.holds_imp,someNum,
    Form.holds_ex,num_iff,prior_iff,Fin.cases_zero]
  constructor
  · intro h f x y i j k
    obtain ⟨u,m,w,n,t,r⟩ := h f x i y j k
    exact ⟨u,w,m,n,t,fun a d e g => r a e d g⟩
  intro h f x i y j k
  obtain ⟨u,w,m,n,t,r⟩ := h f x y i j k
  exact ⟨u,m,w,n,t,fun a e d g => r a d e g⟩

theorem lt_of_smaller {i j : ℕ} (h : smaller concrete (numeral i) (numeral j)) : i < j := by
  obtain ⟨w,t,r⟩ := h
  obtain ⟨k,rfl⟩ := (number_iff _).mp t
  rw [add_num,succ_at_num] at r
  have := num_inj r
  omega

theorem minima : Minima concrete := by
  classical
  intro f x y i j k
  let P (n : ℕ) := ∃ u, Number concrete u ∧ hit concrete f u (numeral n)
  have d : ∃ n, P n := by
    obtain ⟨n,rfl⟩ := (number_iff _).mp j
    exact ⟨n,x,i,k⟩
  obtain ⟨u,m,t⟩ := Nat.find_spec d
  refine ⟨u,numeral (Nat.find d),m,num_at _,t,?_⟩
  intro a w ha hw l g
  obtain ⟨n,rfl⟩ := (number_iff _).mp hw
  exact Nat.find_min d (lt_of_smaller l) ⟨a,ha,g⟩

theorem bad_iff {o : Ops A} (a : Actions o) (l : Laws o) (d : zero o ≠ no o)
    {x y : A} (i : Number o x) (j : Number o y) :
    hit o (Tree.checker.run o) x y ↔ Laws.Bad o x y := by
  change atPair o Tree.checker x y = zero o ↔ _
  rw [Tree.check_at a]
  have h := l.check (l.times i i) (l.double (l.times (l.next j) (l.next j)))
  exact ⟨fun e => Classical.byContradiction (fun ne => d (e.symm.trans (h.2 ne))),h.1⟩

theorem no_bad {o : Ops A} (h : basic.true o) (k : Minima o) :
    ∀ x, Number o x → ∀ y, Number o y → ¬ Laws.Bad o x y := by
  obtain ⟨a,l,d⟩ := (basic_iff o).mp h
  intro x i y j g
  obtain ⟨u,w,m,n,t,r⟩ := k _ _ _ i j ((bad_iff a l d i j).mpr g)
  obtain ⟨p,q,f,s,e,j'⟩ := l.descend m n ((bad_iff a l d m n).mp t)
  exact r p q f s ⟨q,s,e⟩ ((bad_iff a l d f s).mpr j')

/-- A comparison theory without any universe premise. -/
def elementary := basic.meet minimal
theorem elementary_ok : Certified (theory elementary) :=
  certified (show elementary.true concrete from ⟨basic_true,(minimal_iff _).mpr minima⟩)

theorem elementary_irrational : Projects elementary irrational := by
  apply irr_of
  intro B _ o h
  have k := (basic_iff o).mp h.1
  exact ⟨k.1,k.2.1,no_bad h.1 ((minimal_iff o).mp h.2)⟩


namespace Tree
def odd := (name .inr).comp double
def grid (f a t : Tree) := t.pre.comp (f.comp a)

theorem grid_at {o : Ops A} (h : Actions o) (f a t : Tree) (x y : A) :
    atPair o (grid f a t) x y = atPair o f (o.ap (a.run o) x) (o.ap (t.run o) y) := by
  simp only [atPair,grid,comp,pre,run,h.blue,h.flip]

theorem double_at {o : Ops A} (h : Actions o) (x : A) :
    o.ap (double.run o) x = twice o x := by
  simp only [double,run,h.copy]
  rfl

theorem odd_at {o : Ops A} (h : Actions o) (x : A) :
    o.ap (odd.run o) x = succ o (twice o x) := by
  simp only [odd,comp,double,run,h.blue,h.copy]
  rfl

end Tree

open Tree (grid checker reject odd double)

theorem cases_proved :
    ∀ p ∈ (Descent.splitLaw.family Descent.inputs).inputs.take 3, Proves (theory basic) p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · refine (project basic (grid checker odd (.name .identity))
      (grid reject odd (.name .identity)) ?_).2
    intro B _ o h
    obtain ⟨a,l,_⟩ := (basic_iff o).mp h
    apply (a.exact ..).mpr
    intro x i y j
    rw [← atPair,← atPair,Tree.grid_at a,Tree.grid_at a,Tree.odd_at a,
      Tree.run,a.ident,Tree.check_at a,Tree.reject_at a]
    have t := l.next (l.double i)
    have r := l.times (l.next j) (l.next j)
    exact (l.check (l.times t t) (l.double r)).2 (l.odd_ne i r)
  rcases List.mem_cons.mp hp with rfl | hp
  · refine (project basic (grid checker double double) (grid reject double double) ?_).2
    intro B _ o h
    obtain ⟨a,l,_⟩ := (basic_iff o).mp h
    apply (a.exact ..).mpr
    intro x i y j
    rw [← atPair,← atPair,Tree.grid_at a,Tree.grid_at a,Tree.double_at a,Tree.double_at a,Tree.check_at a,Tree.reject_at a]
    have t := l.double i
    have r := l.next (l.double j)
    exact (l.check (l.times t t) (l.double (l.times r r))).2 (l.mixed i j)
  obtain rfl := List.mem_singleton.mp hp
  refine (project basic (grid checker double odd) checker ?_).2
  intro B _ o h
  obtain ⟨a,l,_⟩ := (basic_iff o).mp h
  apply (a.exact ..).mpr
  intro x i y j
  rw [← atPair,← atPair,Tree.grid_at a,Tree.double_at a,Tree.odd_at a,Tree.check_at a,Tree.check_at a]
  have t := l.double i
  have r := l.next (l.next (l.double j))
  have m := l.check (l.times t t) (l.double (l.times r r))
  have n := l.check (l.times i i) (l.double (l.times (l.next j) (l.next j)))
  by_cases k : Laws.Bad o x y
  · exact (m.1 ((l.halve i j).mpr k)).trans (n.1 k).symm
  exact (m.2 (fun e => k ((l.halve i j).mp e))).trans (n.2 k).symm

/-- An alternative test with a single closed descent certificate for arbitrary programs. -/
def splitBundle : Bundle := assume Descent.splitLaw.certificate :: theory basic

theorem split_ok : Certified splitBundle :=
  certified_cons (fun _ _ => Descent.splitLaw.exact_meaning.mpr Descent.sound)
    (certified basic_true)

theorem split_replay :
    Proves splitBundle (truth irrational.project) ∧
    Proves splitBundle (.eq (irrational.inputs.close irrational.lhs)
      (irrational.inputs.close irrational.rhs)) := by
  have inc : theory basic ⊆ splitBundle := fun _ m => .tail _ m
  have i := List.Subset.trans (core_in basic) inc
  have h := Descent.reduceIn i (.fire (.head _) (fun _ => .k) (fun _ j => nomatch j))
    (fun p j => Signed.lift inc (cases_proved p j))
  refine ⟨?_,h⟩
  have m : Unified.exchange.map Schema.Clause.family ⊆ splitBundle :=
    fun _ j => inc (List.mem_append_right _ j)
  apply Proves.fire (m (.head _)) (fun _ => irrational.project)
  exact fun _ j => (List.mem_singleton.mp j).symm ▸ (equality_exchange i _ _).mpr h

end Hstar.Observation.Completion.Projection.Arithmetic
