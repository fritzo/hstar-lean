module

public import Hstar.Oracle.CommonInfinity
import Hstar.Oracle.UniverseGraph

/-! # Arithmetic inside the least inductive set

Finite iteration is defined by quantifying over graphs on an initial segment.
The concrete interpretation uses well-foundedness only to exclude nonstandard
members of the least inductive set.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy.Numerals
open Relations
variable {A : Type} {e : Rel A} {ok : Rel A → Prop} {k : ℕ}

def Empty (e : Rel A) (x : A) := ∀ t, ¬e t x
def Next (e : Rel A) (x y : A) := ∀ t, e t y ↔ e t x ∨ t = x
def Least (e : Rel A) (w : A) :=
  InductiveSet e w ∧ ∀ u, InductiveSet e u → ∀ x, e x w → e x u

def empty (i : Fin k) : Formula k := .all (.neg (.mem 0 i.succ))
def next (i j : Fin k) : Formula k :=
  .all (.iff (.mem 0 j.succ) (.or (.mem 0 i.succ) (.eq 0 i.succ)))
def least : Formula (k+1) := .and inductiveAt (.all (.imp inductiveAt (Classes.sub 1 0)))

structure Standard (e : Rel A) (w : A) (a : ℕ → A) : Prop where
  least : Least e w
  zero : Empty e (a 0)
  succ : ∀ n, Next e (a n) (a (n+1))
  all : ∀ x, e x w ↔ ∃ n, x = a n

theorem predecessor (h : ZFC e) {w : A} (k : Least e w) (x : A) (v : e x w) :
    Empty e x ∨ ∃ y, e y w ∧ Next e y x := by
  obtain ⟨i,m⟩ := k
  obtain ⟨z,j,t⟩ := i.1
  obtain ⟨u,p⟩ := h.separation (n := 1)
    (.or (empty 0) (Classes.someIn 1 (next 0 1))) (fun _ => w) w
  change ∀ x, e x u ↔ e x w ∧ (Empty e x ∨ ∃ y, e y w ∧ Next e y x) at p
  have l : InductiveSet e u := by
    refine ⟨⟨z,(p _).mpr ⟨j,.inl t⟩,t⟩,fun x k => ?_⟩
    have r := ((p _).mp k).1
    obtain ⟨y,b,c⟩ := i.2 x r
    exact ⟨y,(p _).mpr ⟨b,.inr ⟨x,r,c⟩⟩,c⟩
  exact ((p _).mp (m u l x v)).2

theorem standard (h : ZFC e) (wf : WellFounded e) : ∃ w a, Standard e w a := by
  obtain ⟨w,i,m⟩ := common h
  obtain ⟨z,j,t⟩ := i.1
  choose f g using fun x : {x // e x w} =>
    show ∃ y : {y // e y w}, Next e x.val y.val by
      obtain ⟨y,u,v⟩ := i.2 x.val x.property
      exact ⟨⟨y,u⟩,v⟩
  let s : ℕ → {x // e x w} := Nat.rec ⟨z,j⟩ (fun _ => f)
  let a := fun n => (s n).val
  refine ⟨w,a,⟨i,m⟩,t,fun n => g (s n),fun x => ⟨?_,?_⟩⟩
  · induction x using wf.induction with
    | h x ih =>
      intro v
      rcases predecessor h ⟨i,m⟩ x v with r | ⟨y,b,c⟩
      · exact ⟨0,h.ext x z fun d => iff_of_false (r d) (t d)⟩
      obtain ⟨n,rfl⟩ := ih y ((c y).mpr (.inr rfl)) b
      exact ⟨n+1,h.ext _ _ fun d => (c d).trans (g (s n) d).symm⟩
  rintro ⟨n,rfl⟩
  exact (s n).property

variable {w : A} {a : ℕ → A}
namespace Standard
variable (r : Standard e w a)
include r

theorem mem (x : A) (n : ℕ) : e x (a n) ↔ ∃ m < n, x = a m := by
  induction n with
  | zero => simp [r.zero x]
  | succ n ih =>
    rw [r.succ,ih]
    constructor
    · rintro (⟨m,i,j⟩|j)
      · exact ⟨m,by omega,j⟩
      exact ⟨n,by omega,j⟩
    rintro ⟨m,i,j⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i) with l|rfl
    · exact .inl ⟨m,l,j⟩
    exact .inr j

theorem inj (h : Universe e ok) : Function.Injective a := by
  have ne (m n : ℕ) (i : m < n) : a m ≠ a n := by
    intro k
    have j := (r.mem _ n).mpr ⟨m,i,k.symm⟩
    exact asymm h j j
  intro m n k
  exact le_antisymm (le_of_not_gt fun i => ne n m i k.symm) (le_of_not_gt fun i => ne m n i k)

/-- A finite evaluation table is an internal set of ordered pairs. -/
theorem graph (h : Universe e ok) (u : ℕ → A) (n : ℕ) :
    ∃ f, ∀ x y, Rows.Cell e f x y ↔ ∃ i ≤ n, a i = x ∧ u i = y := by
  let p := fun n x y => ∃ i ≤ n, a i = x ∧ u i = y
  have j (k : ℕ) := h.meet (h.converse (h.point (a k))) (h.point (u k))
  have l : ok (p n) := by
    induction n with
    | zero => exact transport (j 0) (by simp [p])
    | succ n ih =>
      apply transport (h.join ih (j (n+1)))
      intro x y
      constructor
      · rintro (⟨i,b,c⟩|c)
        · exact ⟨i,by omega,c⟩
        exact ⟨n+1,le_rfl,c⟩
      rintro ⟨i,b,c⟩
      rcases Nat.eq_or_lt_of_le b with rfl|g
      · exact .inr c
      exact .inl ⟨i,by omega,c⟩
  have q : Single (p n) := by
    rintro x y z ⟨i,_,rfl,rfl⟩ ⟨k,_,b,rfl⟩
    rw [r.inj h b]
  obtain ⟨f,c⟩ := graph_set h l q w
  refine ⟨f,fun x y => (c x y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,_,rfl,_⟩
  exact (r.all _).mpr ⟨i,rfl⟩

end Standard


/-- Every graph closed under the step up to the requested index must
contain the result. Restricting closure to earlier indices is essential. -/
def Iter (e step : Rel A) (n x y : A) :=
  ∀ f, (∀ i, Empty e i → Rows.Cell e f i x) →
    (∀ i, e i n → ∀ j, Next e i j → ∀ u v, Rows.Cell e f i u → step u v → Rows.Cell e f j v) →
    Rows.Cell e f n y

def iter (n x y : Fin k) (step : Formula (k + 5)) : Formula k :=
  .all (.imp (.all (.imp (empty 0) (Rows.cell 1 0 x.succ.succ)))
    (.imp (Classes.every n.succ (.all (.imp (next 1 0) (.all (.all
      (.imp (Rows.cell 4 3 1) (.imp step (Rows.cell 4 2 0))))))))
      (Rows.cell 0 n.succ y.succ)))

def Plus (e : Rel A) := Iter e (Next e)
def plus (n x y : Fin k) := iter n x y (next 1 0)

def Times (e : Rel A) (n x y : A) := ∃ z, Empty e z ∧ Iter e (Plus e x) n z y
def times (n x y : Fin k) : Formula k :=
  .ex (.and (empty 0) (iter n.succ 0 y.succ (plus x.succ.succ.succ.succ.succ.succ 1 0)))

theorem plus_iff (v : Fin k → A) (n x y : Fin k) :
    (plus n x y).trueAt e v ↔ Plus e (v n) (v x) (v y) := Iff.rfl

theorem times_iff (v : Fin k → A) (n x y : Fin k) :
    (times n x y).trueAt e v ↔ Times e (v n) (v x) (v y) := Iff.rfl

namespace Standard
variable (r : Standard e w a) (h : Universe e ok)
include r h

theorem empty_iff (x : A) : Empty e x ↔ x = a 0 :=
  ⟨fun i => h.ext _ _ fun t => iff_of_false (i t) (r.zero t),fun i => i.symm ▸ r.zero⟩

theorem next_iff (n : ℕ) (x : A) : Next e (a n) x ↔ x = a (n+1) :=
  ⟨fun i => h.ext _ _ fun t => (i t).trans (r.succ n t).symm,fun i => i.symm ▸ r.succ n⟩

theorem iter_iff (p : Rel A) (u : ℕ → A)
    (step : ∀ i v, p (u i) v ↔ v = u (i + 1)) (n : ℕ) (x : A) :
    Iter e p (a n) (u 0) x ↔ x = u n := by
  constructor
  · intro k
    obtain ⟨f,t⟩ := r.graph h u n
    have base (i) (b : Empty e i) : Rows.Cell e f i (u 0) :=
      (t _ _).mpr ⟨0,Nat.zero_le _,((r.empty_iff h i).mp b).symm,rfl⟩
    have j := k f base (by
      intro i hi j hj x y l m
      obtain ⟨d,q,rfl⟩ := (r.mem _ n).mp hi
      obtain ⟨g,_,v,rfl⟩ := (t _ _).mp l
      cases r.inj h v
      exact (t _ _).mpr ⟨_,q,((r.next_iff h _ _).mp hj).symm,((step _ _).mp m).symm⟩)
    obtain ⟨g,_,v,rfl⟩ := (t _ _).mp j
    rw [r.inj h v]
  rintro rfl f b s
  suffices ∀ i ≤ n, Rows.Cell e f (a i) (u i) from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => b _ r.zero
  | succ i ih =>
    intro j
    exact s _ ((r.mem _ n).mpr ⟨i,j,rfl⟩) _ (r.succ i) _ _ (ih (by omega)) ((step _ _).mpr rfl)

theorem add (m n : ℕ) (x : A) : Plus e (a m) (a n) x ↔ x = a (m+n) := by
  simpa only [Plus,Nat.zero_add] using r.iter_iff h (Next e) (fun i => a (i+n))
    (fun i v => by rw [Nat.succ_add]; exact r.next_iff h _ _) m x

theorem mul (m n : ℕ) (x : A) : Times e (a m) (a n) x ↔ x = a (m*n) := by
  have j := r.iter_iff h (Plus e (a n)) (fun i => a (i*n))
    (fun i v => by rw [Nat.succ_mul,Nat.add_comm (i*n)]; exact r.add h _ _ _) m x
  simp only [Nat.zero_mul] at j
  exact ⟨fun ⟨z,i,k⟩ => j.mp ((r.empty_iff h _).mp i ▸ k),fun i => ⟨_,r.zero,j.mpr i⟩⟩

end Standard

end Hstar.Membership.Hierarchy.Numerals
