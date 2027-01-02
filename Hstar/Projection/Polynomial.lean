module

public import Hstar.Projection.Representation
public import Hstar.Projection.Core
import Hstar.Oracle.AppliedChain
import Hstar.Oracle.MembershipSound

/-! # From membership proofs to short arithmetic observations

A polynomial has two input slots. Its internal graph uses only membership
and equality. Its program shares unary subexpressions until the two inputs
meet. Both translations are independent of the proof.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Representation
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Reflection Work FirstOrder FirstOrder.Applying
open Arithmetic
open Arithmetic.Tree (name)
variable {A : Type} {o : Ops A} {k : ℕ}
local infixl:70 " ⋄ " => Tree.ap

inductive Plan where
  | x | y
  | left (f : Tree)
  | right (f : Tree)
  | both (f : Tree)

namespace Plan

def tree : Plan → Tree
  | x => name .k
  | y => name .k ⋄ name .identity
  | left f => (name .k).comp f
  | right f => name .k ⋄ f
  | both f => f

def after (t : Tree) : Plan → Plan
  | x => left t
  | y => right t
  | left f => left (t.comp f)
  | right f => right (t.comp f)
  | both f => both ((name .b ⋄ t).comp f)

def combine (t : Tree) (p q : Plan) : Plan :=
  match p,q with
  | x,y => both t
  | y,x => both (name .c ⋄ t)
  | left f,right g => both (g.pre.comp (t.comp f))
  | _,_ => both (name .s ⋄ ((name .s).comp ((name .b ⋄ t).comp p.tree)) ⋄ q.tree)

theorem unary (a : Actions o) (t : Tree) (p : Plan) (u w : A) :
    atPair o (after t p).tree u w = o.ap (t.run o) (atPair o p.tree u w) := by
  cases p <;> simp only [after,atPair,tree,Tree.comp,Tree.run,a.blue,a.const,a.ident]

theorem binary (a : Actions o) (t : Tree) (p q : Plan) (u w : A) :
    atPair o (combine t p q).tree u w =
      o.ap (o.ap (t.run o) (atPair o p.tree u w)) (atPair o q.tree u w) := by
  unfold combine
  split <;> simp only [atPair,tree,Tree.comp,Tree.pre,Tree.run,a.const,a.ident,a.flip,a.blue,a.subst]

end Plan

inductive Poly where
  | x | y | zero
  | succ (p : Poly)
  | square (p : Poly)
  | twice (p : Poly)
  | add (p q : Poly)
  | mul (p q : Poly)

namespace Poly

def plan : Poly → Plan
  | x => .x
  | y => .y
  | zero => .left (name .k ⋄ name .k)
  | succ p => .after (name .inr) p.plan
  | square p => .after Tree.sq p.plan
  | twice p => .after Tree.double p.plan
  | add p q => .combine (name addition) p.plan q.plan
  | mul p q => .combine (name Compact.product) p.plan q.plan

def eval (o : Ops A) (u w : A) : Poly → A
  | x => u
  | y => w
  | zero => Arithmetic.zero o
  | succ p => Arithmetic.succ o (p.eval o u w)
  | square p => Arithmetic.mul o (p.eval o u w) (p.eval o u w)
  | twice p => Arithmetic.twice o (p.eval o u w)
  | add p q => Arithmetic.add o (p.eval o u w) (q.eval o u w)
  | mul p q => Arithmetic.mul o (p.eval o u w) (q.eval o u w)

theorem run (a : Actions o) (p : Poly) (u w : A) :
    atPair o p.plan.tree u w = p.eval o u w := by
  induction p <;> simp only [plan,Plan.unary a,Plan.binary a,Tree.double_at a, *,eval] <;> try rfl
  all_goals
    simp only [atPair,Plan.tree,Tree.sq,Tree.comp,Tree.run,a.ident,a.const,a.blue,a.copy]
  all_goals rfl

theorem closed (l : Laws o) (p : Poly) {u w : A} (i : Number o u) (j : Number o w) :
    Number o (p.eval o u w) := by
  induction p with
  | x => exact i
  | y => exact j
  | zero => exact l.nil
  | succ _ h => exact l.next h
  | square _ h => exact l.times h h
  | twice _ h => exact l.double h
  | add _ _ h g => exact l.plus h g
  | mul _ _ h g => exact l.times h g

open Classes (someIn every)
open Numerals (next plus times empty)

/-- The arguments are the least inductive set, two inputs, and output. -/
def graph : Poly → {k : ℕ} → Fin k → Fin k → Fin k → Fin k → Formula k
  | x, _, _, i, _, t => .eq i t
  | y, _, _, _, j, t => .eq j t
  | zero, _, _, _, _, t => empty t
  | succ p, _, w, i, j, t => someIn w (.and (p.graph w.succ i.succ j.succ 0)
      (Numerals.next 0 t.succ))
  | square p, _, w, i, j, t => someIn w (.and (p.graph w.succ i.succ j.succ 0)
      (times 0 0 t.succ))
  | twice p, _, w, i, j, t => someIn w (.and (p.graph w.succ i.succ j.succ 0)
      (plus 0 0 t.succ))
  | add p q, _, w, i, j, t => someIn w (.and (p.graph w.succ i.succ j.succ 0)
      (someIn w.succ (.and (q.graph w.succ.succ i.succ.succ j.succ.succ 0)
        (plus 1 0 t.succ.succ))))
  | mul p q, _, w, i, j, t => someIn w (.and (p.graph w.succ i.succ j.succ 0)
      (someIn w.succ (.and (q.graph w.succ.succ i.succ.succ j.succ.succ 0)
        (times 1 0 t.succ.succ))))



variable {z d : A} {w : Data o z}
local notation "D" => decode o d
local notation "E" => edge o z

theorem through (r : Link o z d w) {u : A} (i : Number o u)
    {P Q : Data o z → Prop} {R : Prop}
    (p : ∀ x, E x w → (P x ↔ u = D x))
    (q : ∀ x, E x w → u = D x → (Q x ↔ R)) :
    (∃ x, E x w ∧ P x ∧ Q x) ↔ R := by
  constructor
  · rintro ⟨x,j,k,l⟩
    exact (q x j ((p x j).mp k)).mp l
  intro h
  obtain ⟨x,j,k⟩ := r.onto u i
  exact ⟨x,j,(p x j).mpr k.symm,(q x j k.symm).mpr h⟩

def push {B : Type} (x : B) (u : Fin k → B) : Fin (k + 1) → B := Fin.cases x u

theorem graph_iff (r : Link o z d w) (l : Laws o) (p : Poly)
    (u : Fin k → Data o z) (b i j t : Fin k) (hb : u b = w)
    (hi : E (u i) w) (hj : E (u j) w) (ht : E (u t) w) :
    (p.graph b i j t).trueAt E u ↔ p.eval o (D (u i)) (D (u j)) = D (u t) := by
  induction p generalizing k with
  | x => exact ⟨congrArg D,r.inj _ hi _ ht⟩
  | y => exact ⟨congrArg D,r.inj _ hj _ ht⟩
  | zero => exact (r.empty _ ht).trans eq_comm
  | succ p ih | square p ih | twice p ih =>
    rw [graph,someIn,Formula.trueAt,eval]
    simp only [Formula.trueAt,Fin.cases_succ,Fin.cases_zero,hb]
    apply through r (p.closed l (r.number _ hi) (r.number _ hj))
    · exact fun x jx => ih (push x u) b.succ i.succ j.succ 0 hb hi hj jx
    intro x jx hx
    first
    | exact (r.step _ jx _ ht).trans (by rw [hx])
    | exact (r.times _ jx _ jx _ ht).trans (by rw [hx])
    | exact (r.plus _ jx _ jx _ ht).trans (by rw [hx]; rfl)
  | add p q ih gh | mul p q ih gh =>
    rw [graph,eval]
    simp only [someIn,Formula.trueAt,Fin.cases_succ,Fin.cases_zero,hb]
    apply through r (p.closed l (r.number _ hi) (r.number _ hj))
    · exact fun x jx => ih (push x u) b.succ i.succ j.succ 0 hb hi hj jx
    intro x jx hx
    apply through r (q.closed l (r.number _ hi) (r.number _ hj))
    · exact fun y jy => gh (push y (push x u)) b.succ.succ i.succ.succ
        j.succ.succ 0 hb hi hj jy
    intro y jy hy
    first
    | exact (r.plus _ jx _ jy _ ht).trans (by rw [hx,hy])
    | exact (r.times _ jx _ jy _ ht).trans (by rw [hx,hy])

end Poly


/-- A universal equation (true) or disequation (false). -/
structure Identity where
  equal : Bool
  lhs : Poly
  rhs : Poly

namespace Identity
open Classes (someIn every)
variable {z d : A} {w : Data o z}
local notation "D" => decode o d
local notation "E" => edge o z

def counter (p : Identity) : Formula 2 :=
  someIn 1 (someIn 2 (.and (p.lhs.graph 3 1 2 0) (someIn 3 (.and (p.rhs.graph 4 2 3 0)
    (if p.equal then .neg (.eq 1 0) else .eq 1 0)))))

def sentence (p : Identity) : Sentence :=
  .all (.imp Numerals.least (every 0 (.neg p.counter)))

def bad (p : Identity) (o : Ops A) (x y : A) :=
  let h := p.lhs.eval o x y = p.rhs.eval o x y
  if p.equal then ¬h else h

def pair {B : Type} (x y : B) := Poly.push x (Poly.push y Fin.elim0)

theorem counter_iff (r : Link o z d w) (l : Laws o) (p : Identity)
    (y : Data o z) (j : E y w) :
    p.counter.trueAt E (pair y w) ↔ ∃ x, E x w ∧ p.bad o (D x) (D y) := by
  rw [counter,someIn,Formula.trueAt]
  refine exists_congr fun x => and_congr_right fun i => ?_
  change E x w at i
  let u := Poly.push x (pair y w)
  apply Poly.through r (p.lhs.closed l (r.number x i) (r.number y j))
  · exact fun t g => p.lhs.graph_iff r l (Poly.push t u) 3 1 2 0 rfl i j g
  intro t g a
  apply Poly.through r (p.rhs.closed l (r.number x i) (r.number y j))
  · exact fun s h => p.rhs.graph_iff r l (Poly.push s (Poly.push t u)) 4 2 3 0 rfl i j h
  intro s h b
  have eq : t = s ↔ D t = D s := ⟨congrArg D,r.inj _ g _ h⟩
  unfold bad
  rw [a,b]
  split
  · exact not_congr eq
  exact eq

theorem same_least (h : ZFC (edge o z)) {a b : Data o z}
    (i : Numerals.Least E a) (j : Numerals.Least E b) : a = b :=
  h.ext _ _ (fun x => ⟨i.2 b j.1 x,j.2 a i.1 x⟩)

theorem sentence_iff (m : Witness o z) (r : Link o z d w) (l : Laws o) (p : Identity) :
    holds E p.sentence ↔ ∀ x, Number o x → ∀ y, Number o y → ¬p.bad o x y := by
  change (∀ u, Numerals.Least E u → ∀ y, E y u → ¬p.counter.trueAt E (pair y u)) ↔ _
  constructor
  · intro h x i y j k
    obtain ⟨a,b,rfl⟩ := r.onto x i
    obtain ⟨c,g,rfl⟩ := r.onto y j
    exact h w r.least c g ((p.counter_iff r l c g).mpr ⟨a,b,k⟩)
  intro h u i y j k
  cases same_least m.universeOf.zfc i r.least
  obtain ⟨x,b,g⟩ := (p.counter_iff r l y j).mp k
  exact h _ (r.number x b) _ (r.number y j) g

def query (p : Identity) : Query :=
  let f := p.lhs.plan
  let g := p.rhs.plan
  if p.equal then ⟨overNumbers,f.tree.term,g.tree.term⟩
  else ⟨overNumbers,(Plan.combine (name Compact.same) f g).tree.term,Tree.reject.term⟩

/-- Keep the model and its decoder in scope when asserting a membership sentence. -/
def assertion (p : Sentence) : Form 0 :=
  Arithmetic.basic.meet ((conditions laws).meet
    (link.meet (compile (.ofFormula p)))).ex

theorem assertion_iff (o : Ops A) (p : Sentence) :
    (assertion p).true o ↔ Arithmetic.basic.true o ∧
      ∃ z, Witness o z ∧
        (∃ d w, Link o z d w) ∧ holds (edge o z) p := by
  rw [assertion,Form.true,Form.holds,Form.holds_ex]
  refine and_congr Iff.rfl (exists_congr fun z => ?_)
  change ((conditions laws).meet (link.meet (compile (.ofFormula p)))).holds o (Indexed.single z) ↔ _
  rw [Form.holds,Form.holds,conditions_iff,link_iff,compile_closed,
    Indexed.Rule.ofFormula_iff]
  rfl

def InternalAt (b : Form 0) (p : Sentence) := Proves (Arithmetic.theory b) (claim (assertion p))

abbrev Internal := InternalAt levels

variable {base : Form 0}

theorem introduceLinked (d : Proves (Arithmetic.theory base) (claim linked)) (p : Sentence)
    (h : ∀ {B : Type} [Nonempty B] (o : Ops B), Laws o →
      ∀ z d w, Witness o z → Link o z d w → holds (edge o z) p) : InternalAt base p := by
  apply FirstOrder.derive (Arithmetic.core_in base) d
  intro B _ o i
  obtain ⟨j,z,m,⟨u,w,r⟩,_⟩ := (linked_iff o).mp i
  exact (assertion_iff ..).mpr ⟨j,z,m,⟨u,w,r⟩,h o ((basic_iff o).mp j).2.1 z u w m r⟩

theorem introduce (p : Sentence) (h : ∀ {B : Type} [Nonempty B] (o : Ops B), Laws o →
    ∀ z d w, Witness o z → holds (edge o z) (chain 8) → Link o z d w → holds (edge o z) p) :
    Internal p := by
  apply FirstOrder.derive (Arithmetic.core_in levels) (Arithmetic.fact levels)
  intro B _ o i
  obtain ⟨j,z,m,g,_,⟨d,w,r⟩,_⟩ := (levels_iff o).mp i
  exact (assertion_iff ..).mpr ⟨j,z,m,⟨d,w,r⟩,h o ((basic_iff o).mp j).2.1 z d w m g r⟩

theorem infer {p q : Sentence} (d : InternalAt base p)
    (h : ∀ {B : Type} (e : Rel B), ZFC e → holds e p → holds e q) : InternalAt base q := by
  apply FirstOrder.derive (Arithmetic.core_in base) d
  intro B _ o i
  obtain ⟨j,z,m,r,t⟩ := (assertion_iff ..).mp i
  exact (assertion_iff ..).mpr ⟨j,z,m,r,h _ m.universeOf.zfc t⟩

theorem lower {p : Sentence} (d : InternalAt base p) (f g : Tree)
    (h : ∀ {B : Type} [Nonempty B] (o : Ops B), (assertion p).true o →
      watch o (f.run o) = watch o (g.run o)) : Projects base ⟨overNumbers,f.term,g.term⟩ := by
  have k := Tree.reflect (Arithmetic.core_in base) d f.watch g.watch (fun o i => h o i)
  exact ⟨publish k,k⟩

theorem project (p : Identity) (proof : InternalAt base p.sentence) : Projects base p.query := by
  have ok {B : Type} (o : Ops B) (i : (assertion p.sentence).true o) :
      Actions o ∧ Laws o ∧ ∀ x, Number o x → ∀ y, Number o y → ¬p.bad o x y := by
    obtain ⟨j,z,m,⟨d,w,r⟩,t⟩ := (assertion_iff ..).mp i
    obtain ⟨a,l,_⟩ := (basic_iff o).mp j
    exact ⟨a,l,(p.sentence_iff m r l).mp t⟩
  unfold query
  split
  · rename_i e
    apply lower proof p.lhs.plan.tree p.rhs.plan.tree
    intro B _ o i
    obtain ⟨a,l,k⟩ := ok o i
    apply (a.exact ..).mpr
    intro x j y g
    rw [← atPair,← atPair,Poly.run a,Poly.run a]
    simpa only [bad,e,ite_true,not_not] using k x j y g
  rename_i e
  apply lower proof (Plan.combine (name Compact.same) p.lhs.plan p.rhs.plan).tree Tree.reject
  intro B _ o i
  obtain ⟨a,l,k⟩ := ok o i
  apply (a.exact ..).mpr
  intro x j y g
  rw [← atPair,← atPair,Tree.reject_at a,Plan.binary a,Poly.run a,Poly.run a]
  apply (l.check (p.lhs.closed l j g) (p.rhs.closed l j g)).2
  simpa only [bad,e,Bool.false_eq_true,ite_false] using k x j y g

theorem transfer (p : Identity) {n : ℕ} (i : n ≤ 8)
    (d : Derivation (tower n) p.sentence) : Projects levels p.query :=
  p.project (introduce _ (fun _ _ _ _ _ m g _ => d.valid m.universeOf.zfc (Hierarchy.smaller i g)))

end Identity

def commutes : Identity := ⟨true,.add .x .y,.add .y .x⟩
def rootTwo : Identity := ⟨false,.square .x,.twice (.square (.succ .y))⟩

theorem short_sum : commutes.query = sums := rfl
theorem short_root : rootTwo.query = irrational := rfl


namespace Identity

/-- Every counterexample has another one at a smaller second argument. -/
def decreases (p : Identity) : Sentence :=
  .all (.imp Numerals.least (Classes.every 0 (.imp p.counter
    (Classes.someIn 1 (.and (.mem 0 1) (p.counter.rename (Fin.cases 0 fun _ => 2)))))))

theorem decreases_iff (p : Identity) (e : Rel A) :
    holds e p.decreases ↔ ∀ u, Numerals.Least e u → ∀ y, e y u →
      p.counter.trueAt e (pair y u) → ∃ x, e x u ∧ e x y ∧ p.counter.trueAt e (pair x u) := by
  refine forall_congr' fun u => imp_congr_right fun _ => forall_congr' fun y =>
    imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun x =>
      and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Hstar.Membership.Source.rename_truth]
  apply iff_of_eq
  apply congrArg (fun f => p.counter.trueAt e f)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0

/-- Pure membership inference. There is no decoder or program in this step. -/
theorem foundation (p : Identity) (e : Rel A) (h : ZFC e) (k : holds e p.decreases) :
    holds e p.sentence := by
  intro u i y j g
  obtain ⟨s,b⟩ := h.separation p.counter (Poly.push u Fin.elim0) u
  obtain ⟨x,m,n⟩ := h.foundation s ⟨y,(b y).mpr ⟨j,g⟩⟩
  obtain ⟨r,t⟩ := (b x).mp m
  obtain ⟨a,c,d,f⟩ := (p.decreases_iff e).mp k u i x r t
  exact n a ((b a).mpr ⟨c,f⟩) d

theorem eliminate {base : Form 0} (p : Identity) (h : InternalAt base p.decreases) :
    InternalAt base p.sentence :=
  infer h (fun e => p.foundation e)

end Identity

theorem descent_from {base : Form 0} (fact : Proves (Arithmetic.theory base) (claim linked)) :
    Identity.InternalAt base rootTwo.decreases := by
  apply Identity.introduceLinked fact
  intro B _ o l z d w m r
  apply (rootTwo.decreases_iff _).mpr
  intro u i y j k
  cases Identity.same_least m.universeOf.zfc i r.least
  obtain ⟨x,g,b⟩ := (rootTwo.counter_iff r l y j).mp k
  obtain ⟨a,c,s,t,e,h⟩ := l.descend (r.number x g) (r.number y j) b
  obtain ⟨p,f,rfl⟩ := r.onto _ s
  obtain ⟨q,v,rfl⟩ := r.onto _ t
  exact ⟨q,v,r.lt q v y j ⟨_,t,e⟩,(rootTwo.counter_iff r l q v).mpr ⟨p,f,h⟩⟩

theorem descent_step : Identity.Internal rootTwo.decreases := descent_from derive_linked

theorem internal_root : Identity.Internal rootTwo.sentence :=
  rootTwo.eliminate descent_step

theorem irrational_replay : Projects levels irrational :=
  rootTwo.project internal_root

/-- Addition commutativity uses the same membership descent as irrationality.
The elementary premise contains only the zero and successor equations for addition. -/
theorem sum_from {base : Form 0} (fact : Proves (Arithmetic.theory base) (claim linked)) :
    Identity.InternalAt base commutes.decreases := by
  apply Identity.introduceLinked fact
  intro B _ o l z d w m r
  apply (commutes.decreases_iff _).mpr
  intro u i y j k
  cases Identity.same_least m.universeOf.zfc i r.least
  obtain ⟨x,g,b⟩ := (commutes.counter_iff r l y j).mp k
  change add o (decode o d x) (decode o d y) ≠ add o (decode o d y) (decode o d x) at b
  have a := r.number x g
  rcases Numerals.predecessor m.universeOf.zfc r.least y j with t|⟨q,f,h⟩
  · have e := (l.two a a).2.2.1
    rw [(r.empty y j).mp t,e.1,e.2.1] at b
    exact (b rfl).elim
  refine ⟨q,f,(h q).mpr (.inr rfl),(commutes.counter_iff r l q f).mpr ⟨x,g,?_⟩⟩
  intro e
  have c := r.number q f
  rw [← (r.step q f y j).mp h,(l.two a c).2.2.2.2.2.1,(l.two c a).2.2.1.2.2] at b
  exact b (congrArg (Arithmetic.succ o) e)

theorem sum_step : Identity.Internal commutes.decreases := sum_from derive_linked

theorem internal_sum : Identity.Internal commutes.sentence := commutes.eliminate sum_step

theorem sum_replay : Projects levels sums :=
  commutes.project internal_sum

/-- As a negative control, even with both decoders the two projections
cannot agree on the numerical trace. -/
theorem distinct : ¬ Projects levels (Identity.query ⟨true,.x,.y⟩) := by
  intro d
  have j := d.2.sound sound
  change DataTerms.value (Domain.close overNumbers .k) =
    DataTerms.value (Domain.close overNumbers (.app .k .identity)) at j
  have k := (actions_iff concrete).mp actions_true
  have e : watch concrete (Plan.x.tree.run concrete) = watch concrete (Plan.y.tree.run concrete) := by
    change Plan.x.tree.watch.run concrete = Plan.y.tree.watch.run concrete
    rwa [Tree.actual,Tree.actual]
  have t := (k.exact ..).mp e _ (num_at 0) _ (num_at 1)
  change atPair concrete Poly.x.plan.tree _ _ = atPair concrete Poly.y.plan.tree _ _ at t
  rw [Poly.run k,Poly.run k] at t
  exact Nat.zero_ne_one (Cut.num_inj t)


/-- The unused variable of the shifted sentence names the level family
available to the bounded source proof. -/
theorem Identity.fromCore (p : Identity) {n : Fin 9}
    (d : Core.Derivation n p.sentence.shift) : Projects levels p.query := by
  apply p.project
  apply Identity.introduce
  intro B _ o _ z _ _ m g _
  have j := (Scales.accepts_iff o z 7).mpr ⟨m,g⟩
  rw [Scales.acceptsAt,Form.holds,conditions_iff,compile_closed,
    Indexed.Graded.ask,Indexed.Rule.true_ex] at j
  obtain ⟨⟨a,b⟩,s,t,r⟩ := j
  have h := (Indexed.Graded.test_iff _ _ false _ (Scales.base a b)).mp t
  rw [Indexed.Rule.true_ex] at r
  obtain ⟨x,k⟩ := r
  rw [Indexed.Rule.ofFormula_iff,path_iff] at k
  have : Nonempty (Data o z) := ⟨s⟩
  apply (Hstar.Membership.Source.shift_truth _ p.sentence Fin.elim0 s).mp
  exact Hstar.Membership.Source.sound d.proof fun q i =>
    Core.interpret h ⟨x,k⟩ (d.allowed q i)

end Hstar.Observation.Completion.Projection.Representation
