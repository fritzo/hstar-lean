module

import Hstar.Oracle.UniverseGraph
import Hstar.Oracle.FirstOrderExport
import Hstar.Oracle.MembershipSound
public import Hstar.Projection.Coherence
import Hstar.Projection.Export

/-! # A bounded relational fragment of dependent type theory

Variables denote data. Membership expresses typing and graph cells express
application. Predicate binders range over internal sets. The proof language
uses natural deduction with explicit witnesses for introductions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Core
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Classes (someIn every defines sub)
open Reflection Work
variable {A : Type} {e : Rel A} {ok : Rel A → Prop} {s : A → Prop} {k : ℕ}

def close : (n : ℕ) → Formula (1 + n) → Formula 1
  | 0, p => p
  | n + 1, p => close n (.all p)

theorem generalize (e : Rel A) (n : ℕ) (p : Formula (1 + n))
    (h : ∀ v, p.trueAt e v) (v : Fin 1 → A) : (close n p).trueAt e v := by
  induction n with
  | zero => exact h v
  | succ _ ih => exact ih (.all p) fun w x => h (Fin.cases x w)

/-- In the fiber predicate the first two slots are argument and result.
The output binder is innermost when requesting a witness. -/
def fiber (p : Formula (k + 2)) : Formula (k + 3) :=
  p.rename (Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ.succ))

theorem fiber_at (p : Formula (k + 2)) (v : Fin k → A) (x y f : A) :
    (fiber p).trueAt e (Fin.cases y (Fin.cases x (Fin.cases f v))) ↔
      p.trueAt e (Fin.cases x (Fin.cases y v)) := by
  rw [fiber,Hstar.Membership.Source.rename_truth]
  apply iff_of_eq
  apply congrArg (fun w => p.trueAt e w)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

/-- Dependent product with a propositional fiber, and its graph of witnesses.
For a functional body the selected result is forced by uniqueness. -/
def total (d : Fin k) (p : Formula (k + 2)) : Formula k :=
  every d (.ex (p.rename (Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ))))

def sectionAt (d : Fin k) (p : Formula (k + 2)) : Formula k :=
  .ex (every d.succ (.ex (.and (fiber p) (.and (Rows.cell 2 1 0)
    (.all (.imp (Rows.cell 3 2 0) (.eq 0 1)))))))

theorem dependentChoice (g : SelectionLaws e ok) (d : Fin k) (p : Formula (k + 2))
    (v : Fin k → A) : (Formula.imp (total d p) (sectionAt d p)).trueAt e v := by
  let R (x y : A) := p.trueAt e (Fin.cases x (Fin.cases y v))
  have h := g.universeOf
  have j : ok R := (h.closed_of_limit h.maps h.limit).represents p v
  obtain ⟨q,l,a,_⟩ := g.select j
  obtain ⟨f,b⟩ := graph_set h l a.single (v d)
  intro t
  refine ⟨f,fun x i => ?_⟩
  obtain ⟨y,u⟩ := t x i
  rw [Hstar.Membership.Source.rename_truth] at u
  have r : R x y := by
    unfold R
    convert u using 2
    rename_i z
    cases z using Fin.cases with
    | zero => rfl
    | succ z => cases z using Fin.cases <;> rfl
  obtain ⟨w,m⟩ := a.hit x y r
  refine ⟨w,(fiber_at p v x w f).mpr (a.sub x w m),(b x w).mpr ⟨i,m⟩,fun z c => ?_⟩
  exact a.single x z w ((b x z).mp c).2 m

/-- A proposition is a subset of a singleton. Extensionally equivalent
predicates agree even when the ambient domain has more than one point. -/
def extensionality : Formula 1 :=
  .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

def comprehension (d : Fin k) (p : Formula (k + 1)) : Formula k :=
  .ex (defines 0 (.and (.mem 0 d.succ.succ)
    (p.rename (Fin.cases 0 fun i => i.succ.succ))))

theorem formPredicate (g : SelectionLaws e ok) (d : Fin k) (p : Formula (k + 1))
    (v : Fin k → A) : (comprehension d p).trueAt e v := by
  obtain ⟨a,h⟩ := g.universeOf.zfc.separation p v (v d)
  refine ⟨a,fun x => (h x).trans (and_congr Iff.rfl ?_)⟩
  rw [Hstar.Membership.Source.rename_truth]
  apply iff_of_eq
  apply congrArg (fun w => p.trueAt e w)
  funext i
  cases i using Fin.cases <;> rfl

/-- The same least inductive set is small at every level.
Its elements are also the initial segments representing finite indices. -/
def naturals : Formula 1 :=
  .ex (.and inductiveAt (.and (.all (.imp inductiveAt (sub 1 0))) (every 1 (.mem 1 0))))

theorem natModel {v : Fin 1 → A} (g : Hierarchy.Scales e ok (fun x => e x (v 0))) :
    naturals.trueAt e v := by
  have h := g.ambient.universeOf
  obtain ⟨a,i,m⟩ := common h.zfc
  obtain ⟨b,j,t⟩ := g.infinite
  exact ⟨a,i,m,fun u l => (g.cover l).down h (t u l) (m b j)⟩


/-- Two elements of a carrier agree modulo a relation if every predicate
invariant along its edges agrees on them. No equivalence hypothesis is needed. -/
def related (d r x y : Fin k) : Formula k :=
  let stable := every d.succ (every d.succ.succ
    (.imp (Rows.cell r.succ.succ.succ 1 0) (.iff (.mem 1 2) (.mem 0 2))))
  .all (.imp stable (.iff (.mem x.succ 0) (.mem y.succ 0)))

def classOf (d r x a : Fin k) :=
  defines a (.and (.mem 0 d.succ) (related d.succ r.succ x.succ 0))

def classes : Formula 1 :=
  .all (.all (every 1 (.ex (classOf 3 2 1 0))))

def quotSound : Formula 1 :=
  .all (.all (every 1 (every 2 (.all (.all
    (.imp (classOf 5 4 3 1) (.imp (classOf 5 4 2 0)
      (.iff (.eq 1 0) (related 5 4 3 2)))))))))

def quotEdge : Formula 1 :=
  .all (.all (every 1 (every 2 (.imp (Rows.cell 2 1 0) (related 3 2 1 0)))))

def Stable (e : Rel A) (d r p : A) :=
  ∀ x, e x d → ∀ y, e y d → Rows.Cell e r x y → (e x p ↔ e y p)

def SameClass (e : Rel A) (d r x y : A) :=
  ∀ p, Stable e d r p → (e x p ↔ e y p)

theorem mkClass (h : Universe e ok) (v : Fin 1 → A) : classes.trueAt e v := by
  intro d r x _
  exact h.zfc.separation (related 3 2 1 0) (Fin.cases x (Fin.cases r (Fin.cases d v))) d

theorem soundClass (h : Universe e ok) (v : Fin 1 → A) : quotSound.trueAt e v := by
  change ∀ d r x, e x d → ∀ y, e y d → ∀ a b,
    (∀ z, e z a ↔ e z d ∧ SameClass e d r x z) →
    (∀ z, e z b ↔ e z d ∧ SameClass e d r y z) → (a = b ↔ SameClass e d r x y)
  intro d r x _ y j a b u w
  constructor
  · rintro rfl
    exact ((u y).mp ((w y).mpr ⟨j,fun _ _ => Iff.rfl⟩)).2
  intro t
  apply h.ext
  intro z
  exact (u z).trans ((and_congr Iff.rfl ⟨fun i p l => (t p l).symm.trans (i p l),
    fun i p l => (t p l).trans (i p l)⟩).trans (w z).symm)

theorem edgeClass (e : Rel A) (v : Fin 1 → A) : quotEdge.trueAt e v :=
  fun _ _ x i y j a _ b => b x i y j a

/-- A number codes its family of smaller indices. Elimination at a successor
splits off the last index and preserves every previous index. -/
def finiteCases : Formula 1 :=
  .all (.all (.imp (defines 0 (.or (.mem 0 2) (.eq 0 2)))
    (.all (.iff (every 1 (.mem 0 1)) (.and (every 2 (.mem 0 1)) (.mem 2 0))))))

theorem finModel (e : Rel A) (v : Fin 1 → A) : finiteCases.trueAt e v := by
  change ∀ n m, (∀ z, e z m ↔ e z n ∨ z = n) → ∀ p,
    (∀ i, e i m → e i p) ↔ (∀ i, e i n → e i p) ∧ e n p
  intro n m h p
  exact ⟨fun t => ⟨fun i j => t _ ((h i).mpr (.inl j)),t _ ((h n).mpr (.inr rfl))⟩,
    fun ⟨a,b⟩ i j => ((h i).mp j).elim (a i) (fun k => k.symm ▸ b)⟩

def cumulative : Formula 1 := every 0 (every 0 (sub 0 1))

theorem shortenTrail {n m : ℕ} {x : A} (i : m ≤ n) (h : Trail e s n x) :
    Trail e s m x := by
  induction m generalizing n x with
  | zero => cases n with
    | zero => exact h
    | succ => exact h.1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,y,b,t⟩ := h
      exact ⟨a,y,b,ih (by omega) t⟩


/-- Lists use the empty set and the ordered pair of a head with a tail.
Quantifying over all closed predicates gives induction for internal motives. -/
def listClosed (d l : Fin k) : Formula k :=
  .and (someIn l (.all (.neg (.mem 0 1))))
    (every d (every l.succ (.ex (.and (Classes.pair 0 2 1)
      (someIn l.succ.succ.succ (Classes.pair 0 3 1))))))

def ClosedList (e : Rel A) (d l : A) :=
  (∃ z, e z l ∧ ∀ x, ¬ e x z) ∧ ∀ a, e a d → ∀ t, e t l →
    ∃ b, Classes.Pair e b a t ∧ ∃ y, e y l ∧ Classes.Pair e y a b

def lists : Formula 1 :=
  every 0 (every 0 (.ex (.and (sub 0 2) (.and (listClosed 1 0)
    (.all (.imp (listClosed 2 0) (sub 1 0)))))))

theorem listModel {v : Fin 1 → A} (g : Hierarchy.Scales e ok (fun x => e x (v 0))) :
    lists.trueAt e v := by
  have h := g.ambient.universeOf
  change ∀ u, e u (v 0) → ∀ d, e d u → ∃ l, (∀ x, e x l → e x u) ∧
    ClosedList e d l ∧ ∀ p, ClosedList e d p → ∀ x, e x l → e x p
  intro u j d i
  have c := g.cover j
  obtain ⟨l,m⟩ := h.zfc.separation (Formula.all (.imp (listClosed 2 0) (.mem 1 0)))
    (n := 1) (fun _ => d) u
  change ∀ x, e x l ↔ e x u ∧ ∀ p, ClosedList e d p → e x p at m
  refine ⟨l,fun x a => ((m x).mp a).1,⟨?_,?_⟩,fun p k x a => ((m x).mp a).2 p k⟩
  · obtain ⟨w,k,⟨z,b,r⟩,_⟩ := c.infinite
    refine ⟨z,(m z).mpr ⟨c.trans w k z b,?_⟩,r⟩
    rintro p ⟨⟨y,a,f⟩,_⟩
    exact h.ext y z (fun x => iff_of_false (f x) (r x)) ▸ a
  intro a ha t ht
  have ia := c.trans d i a ha
  obtain ⟨b,k,w⟩ := c.pair h ia ((m t).mp ht).1
  obtain ⟨y,f,r⟩ := c.pair h ia k
  refine ⟨b,w,y,(m y).mpr ⟨f,?_⟩,r⟩
  intro p o
  obtain ⟨b',k',y',f',r'⟩ := o.2 a ha t (((m t).mp ht).2 p o)
  have eq := h.ext b' b fun x => (k' x).trans (w x).symm
  subst b'
  exact h.ext y' y (fun x => (r' x).trans (r x).symm) ▸ f'


/-- A dependent product is bounded by a common codomain. Its inhabitants
are exact graphs. Each cell must satisfy the relation coding the fiber. -/
def piAt (d b r f : Fin k) : Formula k :=
  let valid := every d (someIn b.succ (.and (Rows.cell r.succ.succ 1 0)
    (.and (Rows.cell f.succ.succ 1 0) (.all (.imp (Rows.cell f.succ.succ.succ 2 0) (.eq 0 1))))))
  let exactGraph := every f (someIn d.succ (someIn b.succ.succ (.ex
    (.and (Classes.pair 0 2 1) (Classes.pair 3 2 0)))))
  .and valid exactGraph

def piSpace : Formula 1 :=
  every 0 (every 0 (every 1 (.all (someIn 3
    (.and (defines 0 (piAt 4 3 2 0))
      (.imp (every 3 (someIn 3 (Rows.cell 3 1 0))) (someIn 0 (.eq 0 0))))))))

def Section (e : Rel A) (d b r f : A) :=
  (∀ x, e x d → ∃ y, e y b ∧ Rows.Cell e r x y ∧ Rows.Cell e f x y ∧
    ∀ z, Rows.Cell e f x z → z = y) ∧
  ∀ z, e z f → ∃ x, e x d ∧ ∃ y, e y b ∧ ∃ t, Classes.Pair e t x y ∧ Classes.Pair e z x t

theorem productBound (h : Universe e ok) {u d b : A} (c : Cover e ok u)
    (i : e d u) (j : e b u) :
    ∃ a, e a u ∧ ∀ r f, Section e d b r f → e f a := by
  obtain ⟨w,k,m⟩ := c.pair h i j
  obtain ⟨q,l,n⟩ := c.mix w k
  obtain ⟨v,o,p⟩ := c.pair h i l
  obtain ⟨t,a,g⟩ := c.mix v o
  obtain ⟨y,z,r⟩ := c.power h a
  refine ⟨y,z,fun _ f s => (r f).mpr ?_⟩
  intro u' hu
  obtain ⟨x,hx,y',hy,t',ht,hz⟩ := s.2 u' hu
  apply (g u').mpr
  intro a' ha
  rcases (hz a').mp ha with rfl | rfl
  · exact ⟨d,(p d).mpr (.inl rfl),hx⟩
  refine ⟨q,(p q).mpr (.inr rfl),(n _).mpr ?_⟩
  intro b' hb
  rcases (ht b').mp hb with rfl | rfl
  · exact ⟨d,(m d).mpr (.inl rfl),hx⟩
  exact ⟨b,(m b).mpr (.inr rfl),hy⟩

theorem chooseSection (g : SelectionLaws e ok) (d b r : A)
    (t : ∀ x, e x d → ∃ y, e y b ∧ Rows.Cell e r x y) :
    ∃ f, Section e d b r f := by
  have h := g.universeOf
  have j : ok (Rows.Cell e r) :=
    (h.closed_of_limit h.maps h.limit).represents (n := 1) (Rows.cell 2 0 1) (fun _ => r)
  have k : ok (fun _ x => e x b) := transport (h.comp (h.point b) h.rows) (by simp)
  obtain ⟨q,l,a,_⟩ := g.select (g.meet k j)
  obtain ⟨f,m,n⟩ := canonical_graph h l a.single d
  refine ⟨f,fun x i => ?_,fun z i => ?_⟩
  · obtain ⟨y,u⟩ := t x i
    obtain ⟨w,v⟩ := a.hit x y u
    exact ⟨w,(a.sub x w v).1,(a.sub x w v).2,(m x w).mpr ⟨i,v⟩,
      fun z b' => a.single x z w ((m x z).mp b').2 v⟩
  obtain ⟨x,y,w,u,v,o⟩ := n z i
  exact ⟨x,u,y,(a.sub x y v).1,w,o⟩

theorem piModel {v : Fin 1 → A} (g : Hierarchy.Scales e ok (fun x => e x (v 0))) :
    piSpace.trueAt e v := by
  change ∀ u, e u (v 0) → ∀ d, e d u → ∀ b, e b u → ∀ r, ∃ p, e p u ∧
    (∀ f, e f p ↔ Section e d b r f) ∧
    ((∀ x, e x d → ∃ y, e y b ∧ Rows.Cell e r x y) → ∃ f, e f p ∧ f = f)
  intro u hu d hd b hb r
  have c := g.cover hu
  have h := g.ambient.universeOf
  obtain ⟨a,i,j⟩ := productBound h c hd hb
  obtain ⟨p,k⟩ := h.zfc.separation (piAt 3 2 1 0)
    (Fin.cases r (Fin.cases b (Fin.cases d Fin.elim0))) a
  change ∀ f, e f p ↔ e f a ∧ Section e d b r f at k
  have m (f) : e f p ↔ Section e d b r f :=
    (k f).trans (and_iff_right_of_imp (j r f))
  refine ⟨p,c.down h i (fun x l => ((k x).mp l).1),m,fun t => ?_⟩
  obtain ⟨f,l⟩ := chooseSection g.ambient d b r t
  exact ⟨f,(m f).mpr l,rfl⟩


/-- Source assumptions. The bound counts simultaneously available levels. -/
inductive Principle (n : Fin 9) : Formula 1 → Prop where
  | levels (m : ℕ) (i : m < n.val) : Principle n (.ex (path m 0))
  | lift : Principle n cumulative
  | propExt : Principle n extensionality
  | predicate (j : ℕ) (d : Fin (1 + j)) (p : Formula (1 + j + 1)) :
      Principle n (close j (comprehension d p))
  | choose (j : ℕ) (d : Fin (1 + j)) (p : Formula (1 + j + 2)) :
      Principle n (close j (.imp (total d p) (sectionAt d p)))
  | pi : Principle n piSpace
  | nat : Principle n naturals
  | fin : Principle n finiteCases
  | list : Principle n lists
  | quot : Principle n classes
  | sound : Principle n quotSound
  | edge : Principle n quotEdge

variable {n : Fin 9} {p : Formula 1}

theorem interpret {v : Fin 1 → A} (g : Hierarchy.Scales e ok (fun x => e x (v 0)))
    (l : ∃ x, Trail e (fun y => e y (v 0)) 7 x) (i : Principle n p) : p.trueAt e v := by
  cases i with
  | levels m j =>
    obtain ⟨x,t⟩ := l
    have r := shortenTrail (m := m) (by omega) t
    refine ⟨x,?_⟩
    rw [path_iff]
    exact r
  | lift => exact g.trans
  | propExt => exact g.ext
  | predicate j d q => exact generalize e j _ (formPredicate g.ambient d q) v
  | choose j d q => exact generalize e j _ (dependentChoice g.ambient d q) v
  | pi => exact piModel g
  | nat => exact natModel g
  | fin => exact finModel e v
  | list => exact listModel g
  | quot => exact mkClass g.ambient.universeOf v
  | sound => exact soundClass g.ambient.universeOf v
  | edge => exact edgeClass e v

/-- The sole free variable names the family of levels. Local assumptions
and variables are discharged by natural deduction. -/
structure Derivation (n : Fin 9) (p : Formula 1) where
  assumptions : List (Formula 1)
  allowed : ∀ r ∈ assumptions, Principle n r
  proof : Hstar.Membership.Proof assumptions p

def statement (p : Formula 1) := Unified.assertion (.ofFormula p)

theorem transfer (d : Derivation n p) :
    Proves Unified.bundle (truth (FirstOrder.Key.term (statement p))) := by
  apply Unified.introduceWithPath
  intro A e t v g l
  rw [FirstOrder.Indexed.Rule.ofFormula_iff]
  have : Nonempty A := ⟨v 0⟩
  exact Hstar.Membership.Source.sound d.proof fun r h => interpret g l (d.allowed r h)

/-- Build the identity graph on the level family by abstraction of the
functional body saying that its result equals its argument. -/
def identity : Derivation 8 (sectionAt 0 (.eq 0 1)) where
  assumptions := [.imp (total 0 (.eq 0 1)) (sectionAt 0 (.eq 0 1))]
  allowed := by
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact .choose 0 0 (.eq 0 1)
  proof := .impE .hyp (.allI (.impI (.exI 0 (.refl 0))))

theorem identity_replay :
    Proves Unified.bundle (truth (FirstOrder.Key.term (statement (sectionAt 0 (.eq 0 1))))) :=
  transfer identity


/-! ## Proofs with program observations

At a computational conclusion the source must also describe how programs
act. Logical tests can be composed inside a proof and removed at export.
-/

open FirstOrder (Form)
open Unified (tests bundle)

/-- Derivations with two kinds of leaves. A graph proof records a
membership derivation. A trace proof records the program equations.
Logical inference may use either kind of evidence. -/
inductive Applied (n : Fin 9) : Form 0 → Type where
  | sets {r : Formula 1} : Derivation n r → Applied n (statement r)
  | trace (q : Query) : Eqn (q.inputs.close q.lhs) (q.inputs.close q.rhs) →
      Applied n (tests q)
  | pair {r t : Form 0} : Applied n r → Applied n t → Applied n (.meet r t)
  | consequence {r t : Form 0} : Applied n r →
      (∀ {B : Type} [Nonempty B] (o : FirstOrder.Ops B), r.true o → t.true o) → Applied n t

theorem applied {r : Form 0} (d : Applied n r) :
    Proves bundle (truth (FirstOrder.Key.term r)) := by
  induction d with
  | sets a => exact transfer a
  | trace q a => exact Unified.tests_replay q a
  | pair _ _ a b =>
    exact (Unified.logical _).mpr (FirstOrder.combine Unified.core_in
      ((Unified.logical _).mp a) ((Unified.logical _).mp b))
  | consequence _ h a =>
    exact (Unified.logical _).mpr (FirstOrder.derive Unified.core_in ((Unified.logical _).mp a) h)

theorem project {q : Query} (d : Applied n (tests q)) :
    Proves bundle (truth q.project) ∧
    Proves bundle (.eq (q.inputs.close q.lhs) (q.inputs.close q.rhs)) := by
  have h := (Unified.shorten q).mp (applied d)
  exact ⟨h,(Unified.native_eq _ _).mp h⟩

/-- A second derivation can supply the representation law for a membership
theorem. Both are used as premises in the same logical calculus. -/
theorem projectWith {q : Query} (d : Derivation n p)
    (link : Applied n (.imp (statement p) (tests q))) :
    Proves bundle (truth q.project) := by
  apply (project (q := q) (n := n) _).1
  refine .consequence (.pair (.sets d) link) ?_
  intro B _ o h
  exact (FirstOrder.Form.holds_imp ..).mp h.2 h.1

theorem sum_project : Proves bundle (truth sums.project) :=
  (project (n := 8) (.trace sums addComm)).1


/-! ## Typed abstraction and application

Bound variables are numbered from zero, newest first. Application takes
a named argument. A dependent family is a relation with a common output
bound. Its fiber at an argument consists of the outputs in that row.
-/

namespace Typed

inductive Ty (k : ℕ)
  | set (a : Fin k)
  | pi (d b r : Fin k)
  | fiber (b r x : Fin k)

def Ty.check : Ty k → Formula (k + 1)
  | .set a => .mem 0 a.succ
  | .pi d b r => piAt d.succ b.succ r.succ 0
  | .fiber b r x => .and (.mem 0 b.succ) (Rows.cell r.succ x.succ 0)

inductive Tm : ℕ → Type
  | var {k : ℕ} (x : Fin k) : Tm k
  | lam {k : ℕ} (d : Fin k) (t : Tm (k + 1)) : Tm k
  | app {k : ℕ} (t : Tm k) (x : Fin k) : Tm k

def Tm.graph : {k : ℕ} → Tm k → Formula (k + 1)
  | _, .var x => .eq 0 x.succ
  | _, .app t x => .ex (.and (t.graph.rename (Fin.cases 0 fun i => i.succ.succ))
      (Rows.cell 0 x.succ.succ 1))
  | _, .lam d t => every d.succ (.ex (.and
      (t.graph.rename (Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ)))
      (.and (Rows.cell 2 1 0) (.all (.imp (Rows.cell 3 2 0) (.eq 0 1))))))

def has (t : Tm k) (a : Ty k) := Formula.ex (.and t.graph a.check)

def Eval (e : Rel A) (v : Fin k → A) (t : Tm k) (y : A) :=
  t.graph.trueAt e (Fin.cases y v)

theorem application (v : Fin k → A) (t : Tm k) (x : Fin k) (y : A) :
    Eval e v (.app t x) y ↔ ∃ f, Eval e v t f ∧ Rows.Cell e f (v x) y := by
  apply exists_congr
  intro f
  apply and_congr _ Iff.rfl
  rw [Hstar.Membership.Source.rename_truth,Eval]
  apply iff_of_eq
  apply congrArg (fun w => t.graph.trueAt e w)
  funext i
  cases i using Fin.cases <;> rfl

theorem abstraction (v : Fin k → A) (t : Tm (k + 1)) (d : Fin k) (f : A) :
    Eval e v (.lam d t) f ↔ ∀ x, e x (v d) →
      ∃ y, Eval e (Fin.cases x v) t y ∧ Rows.Cell e f x y ∧ ∀ z, Rows.Cell e f x z → z = y := by
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr _ Iff.rfl
  rw [Hstar.Membership.Source.rename_truth,Eval]
  apply iff_of_eq
  apply congrArg (fun w => t.graph.trueAt e w)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem beta {v : Fin k → A} {d : Fin k} {t : Tm (k + 1)} {x : Fin k} {y : A}
    (i : e (v x) (v d)) (h : Eval e v (.app (.lam d t) x) y) :
    Eval e (Fin.cases (v x) v) t y := by
  obtain ⟨f,l,r⟩ := (application ..).mp h
  obtain ⟨z,u,_,a⟩ := (abstraction ..).mp l _ i
  exact (a y r).symm ▸ u

theorem lambda (g : SelectionLaws e ok) (v : Fin k → A) (d b r : Fin k)
    (t : Tm (k + 1)) (a : ∀ x, e x (v d) →
      (has t (.fiber b.succ r.succ 0)).trueAt e (Fin.cases x v)) :
    (has (.lam d t) (.pi d b r)).trueAt e v := by
  have h := g.universeOf
  have m := h.closed_of_limit h.maps h.limit
  have o : ok (Rows.Cell e (v r)) :=
    m.represents (n := 1) (Rows.cell 2 0 1) (fun _ => v r)
  have l : ok (fun _ x => e x (v b)) := transport (h.comp (h.point (v b)) h.rows) (by simp)
  have j : ok (fun x y => Eval e (Fin.cases x v) t y) := h.converse (m.represents t.graph v)
  obtain ⟨q,u,i,_⟩ := g.select (h.meet j (h.meet l o))
  obtain ⟨f,w,c⟩ := canonical_graph h u i.single (v d)
  have atArg (x) (hx : e x (v d)) : ∃ y, q x y := by
    obtain ⟨y,k⟩ := a x hx
    exact i.hit x y k
  have unique (x y) (hy : q x y) (z) (hz : Rows.Cell e f x z) : z = y :=
    i.single x z y ((w x z).mp hz).2 hy
  change ∃ f, Eval e v (.lam d t) f ∧ Section e (v d) (v b) (v r) f
  refine ⟨f,(abstraction ..).mpr (fun x hx => ?_),fun x hx => ?_,fun z hz => ?_⟩
  · obtain ⟨y,hy⟩ := atArg x hx
    exact ⟨y,(i.sub _ _ hy).1,(w x y).mpr ⟨hx,hy⟩,unique x y hy⟩
  · obtain ⟨y,hy⟩ := atArg x hx
    exact ⟨y,(i.sub _ _ hy).2.1,(i.sub _ _ hy).2.2,(w x y).mpr ⟨hx,hy⟩,unique x y hy⟩
  obtain ⟨x,y,a',hx,hy,k⟩ := c z hz
  exact ⟨x,hx,y,(i.sub _ _ hy).2.1,a',k⟩


/-- A lambda checks its body in the extended context. Application
returns the named fiber. Local side conditions use natural deduction. -/
inductive Typing : {k : ℕ} → Formula k → Tm k → Ty k → Type where
  | var {k : ℕ} {Γ : Formula k} {a : Ty k} {x : Fin k} :
      Hstar.Membership.Proof [Γ] (a.check.fill x) → Typing Γ (.var x) a
  | lam {k : ℕ} {Γ : Formula k} {d b r : Fin k} {t : Tm (k + 1)} :
      Typing (.and (.mem 0 d.succ) Γ.shift) t (.fiber b.succ r.succ 0) →
      Typing Γ (.lam d t) (.pi d b r)
  | app {k : ℕ} {Γ : Formula k} {d b r x : Fin k} {t : Tm k} :
      Typing Γ t (.pi d b r) → Hstar.Membership.Proof [Γ] (.mem x d) →
      Typing Γ (.app t x) (.fiber b r x)

theorem sound [Nonempty A] (g : SelectionLaws e ok)
    {Γ : Formula k} {t : Tm k} {a : Ty k} (d : Typing Γ t a) (v : Fin k → A)
    (h : Γ.trueAt e v) : (has t a).trueAt e v := by
  induction d with
  | @var k Γ a x p =>
    exact ⟨v x,rfl,(Hstar.Membership.Source.fill_truth e a.check v x).mp
      (Hstar.Membership.Source.sound p (fun _ i => (List.mem_singleton.mp i).symm ▸ h))⟩
  | @lam k Γ d b r t _ ih =>
    exact lambda g v d b r t fun x i =>
      ih _ ⟨i,(Hstar.Membership.Source.shift_truth e Γ v x).mpr h⟩
  | @app k Γ d b r x t _ p ih =>
    have j : (Formula.mem x d).trueAt e v :=
      Hstar.Membership.Source.sound p (fun _ i => (List.mem_singleton.mp i).symm ▸ h)
    obtain ⟨f,l,m⟩ := ih v h
    have k : Section e (v d) (v b) (v r) f := m
    obtain ⟨y,i,u,w,_⟩ := k.1 (v x) j
    exact ⟨y,(application ..).mpr ⟨f,l,w⟩,i,u⟩

def conclusion {j : ℕ} (Γ : Formula (1 + j)) (t : Tm (1 + j)) (a : Ty (1 + j)) :=
  statement (close j (.imp Γ (has t a)))

theorem transfer {j : ℕ} {Γ : Formula (1 + j)} {t : Tm (1 + j)} {a : Ty (1 + j)}
    (d : Typing Γ t a) :
    Proves bundle (truth (FirstOrder.Key.term (conclusion Γ t a))) := by
  apply Unified.introduce
  intro A e table v g
  rw [FirstOrder.Indexed.Rule.ofFormula_iff]
  have : Nonempty A := ⟨v 0⟩
  exact generalize e j (.imp Γ (has t a)) (sound g.ambient d) v

/-- On a reflexive family of rows the identity section lands in its
argument's own fiber. The domain, bound and family are independent. -/
def reflexive : Formula 3 := every 0 (.and (.mem 0 2) (Rows.cell 3 0 0))

def identity : Typing reflexive (.lam 0 (.var 0)) (.pi 0 1 2) :=
  .lam (.var (.impE (.allE 0 (.andR .hyp)) (.andL .hyp)))

theorem replay :
    Proves bundle (truth (FirstOrder.Key.term
      (conclusion (j := 2) reflexive (.lam 0 (.var 0)) (.pi 0 1 2)))) :=
  transfer (j := 2) identity

def useIdentity : Typing
    (.and (Formula.mem (n := 4) 3 0) (every 0 (.and (.mem 0 2) (Rows.cell 3 0 0))))
    (.app (.lam 0 (.var 0)) 3) (.fiber 1 2 3) :=
  .app (d := 0) (.lam (.var (.impE (.allE 0 (.andR (.andR .hyp))) (.andL .hyp))))
    (.andL .hyp)

end Typed

end Hstar.Observation.Completion.Projection.Core
