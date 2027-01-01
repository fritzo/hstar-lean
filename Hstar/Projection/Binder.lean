module

public import Hstar.Projection.Ordinals
import Hstar.Oracle.UniverseGraph
public import Hstar.Oracle.UniverseCover
import Hstar.Oracle.MembershipSound
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init

/-! # Explicit substitutions for internal sets

Each expression carries its membership formula and a proof of exact
evaluation, including outside typing contexts. Slot zero is the newest.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy

structure Model where
  A : Type
  e : Rel A
  ok : Rel A → Prop
  laws : SelectionLaws e ok

variable {n m : ℕ}
abbrev Env (M : Model) (n : ℕ) := Fin n → M.A

def push {B : Type} (x : B) (v : Fin n → B) : Fin (n + 1) → B := Fin.cases x v

namespace Model
variable (M : Model)
theorem sets : Universe M.e M.ok := M.laws.universeOf
theorem zfc : ZFC M.e := M.sets.zfc
def nil := M.zfc.empty.choose
theorem empty : Numerals.Empty M.e M.nil := M.zfc.empty.choose_spec
theorem empty_eq (x : M.A) (h : Numerals.Empty M.e x) : x = M.nil :=
  M.zfc.ext _ _ fun y => iff_of_false (h y) (M.empty y)

open Classical in
def pick (p : M.A → Prop) : M.A :=
  if h : ∃! x, p x then h.exists.choose else M.nil

theorem picks {p : M.A → Prop} {x : M.A} (h : ∀ y, p y ↔ y = x) : M.pick p = x := by
  have u : ∃! y, p y := ⟨x,(h _).mpr rfl,fun y => (h y).mp⟩
  unfold pick
  rw [dite_eq_left u]
  exact (h _).mp u.exists.choose_spec

theorem hit {p : M.A → Prop} (h : ∃! y, p y) : p (M.pick p) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec

end Model

structure Test (n : ℕ) where
  run : (M : Model) → Env M n → Prop
  code : Formula n
  spec : ∀ M v, code.trueAt M.e v ↔ run M v

structure Exp (n : ℕ) where
  run : (M : Model) → Env M n → M.A
  code : Formula (n + 1)
  spec : ∀ M v x, code.trueAt M.e (push x v) ↔ x = run M v

namespace Test

def ren (p : Test n) (f : Fin n → Fin m) : Test m :=
  ⟨fun M v => p.run M (v ∘ f),p.code.rename f,fun M _ => by
    exact (Hstar.Membership.Source.rename_truth ..).trans (p.spec M _)⟩

def wk (p : Test n) := p.ren Fin.succ

def conj (p q : Test n) : Test n :=
  ⟨fun M v => p.run M v ∧ q.run M v,.and p.code q.code,fun M v => and_congr (p.spec M v) (q.spec M v)⟩
def disj (p q : Test n) : Test n :=
  ⟨fun M v => p.run M v ∨ q.run M v,.or p.code q.code,fun M v => or_congr (p.spec M v) (q.spec M v)⟩
def imp (p q : Test n) : Test n :=
  ⟨fun M v => p.run M v → q.run M v,.imp p.code q.code,fun M v => imp_congr (p.spec M v) (q.spec M v)⟩
def iff (p q : Test n) : Test n :=
  ⟨fun M v => p.run M v ↔ q.run M v,.iff p.code q.code,fun M v => iff_congr (p.spec M v) (q.spec M v)⟩
def neg (p : Test n) : Test n :=
  ⟨fun M v => ¬ p.run M v,.neg p.code,fun M v => not_congr (p.spec M v)⟩
def all (p : Test (n + 1)) : Test n :=
  ⟨fun M v => ∀ x, p.run M (push x v),.all p.code,fun M _ => forall_congr' fun _ => p.spec M _⟩
def ex (p : Test (n + 1)) : Test n :=
  ⟨fun M v => ∃ x, p.run M (push x v),.ex p.code,fun M _ => exists_congr fun _ => p.spec M _⟩

end Test

namespace Exp

def var (i : Fin n) : Exp n := ⟨fun _ v => v i,.eq 0 i.succ,fun _ _ _ => Iff.rfl⟩

def ren (t : Exp n) (f : Fin n → Fin m) : Exp m where
  run M v := t.run M (v ∘ f)
  code := t.code.rename (Hstar.Membership.lift f)
  spec M v x := by
    rw [Hstar.Membership.Source.rename_truth,show push x v ∘ Hstar.Membership.lift f =
      push x (v ∘ f) by funext i; cases i using Fin.cases <;> rfl]
    exact t.spec ..

def wk (t : Exp n) := t.ren Fin.succ

def graph (t : Exp n) : Test (n + 1) :=
  ⟨fun M v => v 0 = t.run M (v ∘ Fin.succ),t.code,fun M v => by
    have h := t.spec M (v ∘ Fin.succ) (v 0)
    rwa [show push (v 0) (v ∘ Fin.succ) = v by funext i; cases i using Fin.cases <;> rfl] at h⟩

def atom (p : Formula 2) (a b : Exp n) : Test n where
  run M v := p.trueAt M.e (push (a.run M v) (push (b.run M v) Fin.elim0))
  code := .ex (.and b.code (.ex (.and a.wk.code
    (p.rename (Fin.cases 0 (fun _ => 1))))))
  spec M v := by
    change (∃ y, b.code.trueAt M.e (push y v) ∧ ∃ x, a.wk.code.trueAt M.e (push x (push y v)) ∧
      (p.rename _).trueAt M.e (push x (push y v))) ↔ _
    simp only [spec,Hstar.Membership.Source.rename_truth,exists_eq_left]
    apply iff_of_eq
    apply congrArg (fun u => p.trueAt M.e u)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0

def equal := atom (n := n) (.eq 0 1)
def mem := atom (n := n) (.mem 0 1)

def inst (t : Exp (n + 1)) (u : Exp n) : Exp n where
  run M v := t.run M (push (u.run M v) v)
  code := .ex (.and u.wk.code (t.code.rename (Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ))))
  spec M v x := by
    change (∃ y, u.wk.code.trueAt M.e (push y (push x v)) ∧ _) ↔ _
    simp only [spec,Hstar.Membership.Source.rename_truth,exists_eq_left]
    have h := t.spec M (push (u.run M v) v) x
    refine Iff.trans ?_ h
    apply iff_of_eq
    apply congrArg (fun w => t.code.trueAt M.e w)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl

end Exp


namespace Test
def unique (p : Test (n + 1)) : Test (n + 1) :=
  p.conj (.all (.imp (p.ren (Hstar.Membership.lift Fin.succ)) (Exp.equal (.var 0) (.var 1))))

theorem unique_iff (p : Test (n + 1)) (M : Model) (v : Env M n) (x : M.A) :
    p.unique.run M (push x v) ↔
      p.run M (push x v) ∧ ∀ y, p.run M (push y v) → y = x := by
  refine and_congr Iff.rfl (forall_congr' fun y => imp_congr ?_ Iff.rfl)
  apply iff_of_eq
  apply congrArg (p.run M)
  funext i
  cases i using Fin.cases <;> rfl

def desc (p : Test (n + 1)) : Exp n where
  run M v := M.pick fun x => p.run M (push x v)
  code := (p.unique.disj (p.unique.ex.neg.wk.conj
    (.all (Exp.mem (.var 0) (.var 1)).neg))).code
  spec M v x := by
    rw [Test.spec]
    change p.unique.run M (push x v) ∨
      (¬∃ y, p.unique.run M (push y v)) ∧ Numerals.Empty M.e x ↔ _
    simp only [unique_iff]
    let P := fun y => p.run M (push y v)
    change (P x ∧ ∀ y, P y → y = x) ∨ (¬∃! y, P y) ∧ Numerals.Empty M.e x ↔ x = M.pick P
    by_cases h : ∃! y, P y
    · simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun k => k.2 _ (M.hit h) |>.symm,by
        rintro rfl
        exact ⟨M.hit h,fun _ i => h.unique i (M.hit h)⟩⟩
    rw [Model.pick,dite_eq_right h]
    exact ⟨fun k => k.elim (fun i => (h ⟨_,i⟩).elim) (fun i => M.empty_eq _ i.2),
      by rintro rfl; exact .inr ⟨h,M.empty⟩⟩

def collect (p : Test (n + 1)) : Exp n :=
  (all (iff (Exp.mem (.var 0) (.var 1)) (p.ren (Hstar.Membership.lift Fin.succ)))).desc

theorem collect_run (p : Test (n + 1)) (M : Model) (v : Env M n) :
    p.collect.run M v = M.pick (fun a => ∀ x, M.e x a ↔ p.run M (push x v)) := by
  apply congrArg M.pick
  funext a
  apply propext
  exact forall_congr' fun x => iff_congr Iff.rfl (by
    apply iff_of_eq
    apply congrArg (p.run M)
    funext i
    cases i using Fin.cases <;> rfl)

end Test

namespace Model
variable (M : Model)
def set (p : M.A → Prop) := M.pick (fun a => ∀ x, M.e x a ↔ p x)

theorem set_mem {p : M.A → Prop} (h : Small M.e p) (x : M.A) :
    M.e x (M.set p) ↔ p x := by
  obtain ⟨a,i⟩ := h
  exact M.hit (p := fun b => ∀ y, M.e y b ↔ p y)
    ⟨a,i,fun b j => M.zfc.ext b a fun y => (j y).trans (i y).symm⟩ x

theorem cuts {p : M.A → Prop} {a} (i : M.ok (fun x _ => p x))
    (j : ∀ x, p x → M.e x a) : Small M.e p := by
  obtain ⟨b,k⟩ := M.sets.maps (M.sets.meet i M.sets.eq)
    (fun _ _ _ g h => g.2.symm.trans h.2) a
  exact ⟨b,fun y => (k y).trans ⟨by rintro ⟨_,_,g,rfl⟩; exact g,fun g => ⟨_,j _ g,g,rfl⟩⟩⟩

theorem closed : Relations.Closed M.e M.ok := M.sets.closed_of_limit M.sets.maps M.sets.limit

end Model

theorem Test.named (p : Test (n + 1)) (M : Model) (v : Env M n) :
    M.ok (fun x _ => p.run M (push x v)) := by
  apply transport (M.closed.represents (p.ren (Hstar.Membership.lift Fin.succ)).code v)
  intro x y
  rw [Test.spec]
  apply iff_of_eq
  apply congrArg (p.run M)
  funext i
  cases i using Fin.cases <;> rfl


theorem Exp.named (t : Exp (n + 1)) (M : Model) (v : Env M n) :
    M.ok (Graph (fun x => t.run M (push x v))) := by
  apply transport (M.sets.converse (M.closed.represents t.code v))
  exact fun x y => (t.spec M (push x v) y).trans eq_comm

namespace Model
variable (M : Model)
def pair (x y : M.A) := M.set (fun z => z = x ∨ z = y)
theorem pair_mem (x y : M.A) : Classes.Pair M.e (M.pair x y) x y :=
  M.set_mem (M.zfc.pair x y)
def cons (x y : M.A) := M.pair x (M.pair x y)

theorem fields (x y i j : M.A) :
    (M.e i (M.cons x y) ∧ ∀ w, M.e w (M.cons x y) → w = i ∨ Classes.Pair M.e w i j) ↔
      x = i ∧ y = j :=
  Hierarchy.fields M.sets (M.pair_mem x y) (M.pair_mem x _) i j

theorem inject {x y i j : M.A} (h : M.cons x y = M.cons i j) : x = i ∧ y = j := by
  apply (M.fields x y i j).mp
  rw [h]
  exact (M.fields i j i j).mpr ⟨rfl,rfl⟩

def lam (a : M.A) (f : M.A → M.A) :=
  M.set fun z => ∃ x, M.e x a ∧ z = M.cons x (f x)

theorem lam_mem (a : M.A) {f : M.A → M.A} (k : M.ok (Graph f)) (z : M.A) :
    M.e z (M.lam a f) ↔ ∃ x, M.e x a ∧ z = M.cons x (f x) := by
  apply M.set_mem
  obtain ⟨g,i,j⟩ := canonical_graph M.sets k (fun _ _ _ r s => r.symm.trans s) a
  refine ⟨g,fun y => ⟨fun b => ?_,?_⟩⟩
  · obtain ⟨x,u,t,r,s,p,q⟩ := j _ b
    change f x = u at s
    subst u
    have eq := M.zfc.ext _ _ fun w => (p w).trans (M.pair_mem x (f x) w).symm
    subst t
    exact ⟨x,r,M.zfc.ext _ _ fun w => (q w).trans (M.pair_mem x _ w).symm⟩
  rintro ⟨x,r,rfl⟩
  obtain ⟨t,b,c⟩ := (i x _).mpr ⟨r,rfl⟩
  obtain ⟨u,w,d,m,l,p,q⟩ := j _ b
  have eq := M.zfc.ext _ _ fun a => (p a).trans (M.pair_mem u w a).symm
  subst d
  have eq : t = M.cons u w := M.zfc.ext _ _ fun a => (q a).trans (M.pair_mem u _ a).symm
  subst t
  obtain ⟨rfl,rfl⟩ := (M.fields u w x (f x)).mp c
  exact b

def app (f x : M.A) := M.pick (Rows.Cell M.e f x)

theorem beta {a : M.A} {f : M.A → M.A} (k : M.ok (Graph f)) {x} (i : M.e x a) :
    M.app (M.lam a f) x = f x := by
  apply M.picks
  intro y
  constructor
  · rintro ⟨t,b,c⟩
    obtain ⟨u,_,rfl⟩ := (M.lam_mem a k _).mp b
    obtain ⟨rfl,rfl⟩ := (M.fields u _ x y).mp c
    rfl
  rintro rfl
  exact ⟨_,(M.lam_mem a k _).mpr ⟨x,i,rfl⟩,(M.fields ..).mpr ⟨rfl,rfl⟩⟩

end Model

namespace Exp

def aliasOf (t : Exp n) (f : (M : Model) → Env M n → M.A)
    (h : ∀ M v, t.run M v = f M v) : Exp n :=
  ⟨f,t.code,fun M v x => (t.spec M v x).trans (by rw [h])⟩

def pair (a b : Exp n) : Exp n :=
  ((equal (.var 0) a.wk).disj (equal (.var 0) b.wk)).collect.aliasOf
    (fun M v => M.pair (a.run M v) (b.run M v)) (by
      intro M v
      rw [Test.collect_run]
      rfl)

def cons (a b : Exp n) := pair a (pair a b)

def cell (f x y : Exp n) : Test n :=
  .ex ((mem (.var 0) f.wk).conj ((mem x.wk (.var 0)).conj
    (.all ((mem (.var 0) (.var 1)).imp ((equal (.var 0) x.wk.wk).disj
      (equal (.var 0) (pair x.wk.wk y.wk.wk)))))))

theorem cell_run (f x y : Exp n) (M : Model) (v : Env M n) :
    (cell f x y).run M v ↔ Rows.Cell M.e (f.run M v) (x.run M v) (y.run M v) := by
  refine exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun w => imp_congr_right fun _ => or_congr Iff.rfl ?_))
  change w = M.pair (x.run M v) (y.run M v) ↔ Classes.Pair M.e w _ _
  exact ⟨by rintro rfl; exact M.pair_mem _ _,fun h =>
    M.zfc.ext _ _ fun i => (h i).trans (M.pair_mem _ _ i).symm⟩

def app (f x : Exp n) : Exp n :=
  (cell f.wk x.wk (.var 0)).desc.aliasOf (fun M v => M.app (f.run M v) (x.run M v)) (by
    intro M v
    apply congrArg M.pick
    funext y
    exact propext (cell_run ..))

def under (t : Exp (n + 1)) := t.ren (Hstar.Membership.lift Fin.succ)

theorem under_run (t : Exp (n + 1)) (M : Model) (v : Env M n) (x y : M.A) :
    t.under.run M (push x (push y v)) = t.run M (push x v) := by
  apply congrArg (t.run M)
  funext i
  cases i using Fin.cases <;> rfl

def lam (a : Exp n) (t : Exp (n + 1)) : Exp n :=
  (Test.ex ((mem (.var 0) a.wk.wk).conj
    (equal (.var 1) (cons (.var 0) t.under)))).collect.aliasOf
    (fun M v => M.lam (a.run M v) (fun x => t.run M (push x v))) (by
      intro M v
      rw [Test.collect_run]
      apply congrArg M.set
      funext z
      apply propext
      refine exists_congr fun x => and_congr Iff.rfl ?_
      change z = M.cons x (t.under.run M (push x (push z v))) ↔ _
      rw [under_run])

end Exp


namespace Model
variable (M : Model)

theorem app_named (f : M.A) : M.ok (Graph (M.app f)) := by
  exact (Exp.app (.var 1) (.var 0)).named M (fun _ : Fin 1 => f)

def Section (a : M.A) (b : M.A → M.A) (f : M.A) :=
  f = M.lam a (M.app f) ∧ ∀ x, M.e x a → M.e (M.app f x) (b x)

def pi (a : M.A) (b : M.A → M.A) := M.set (M.Section a b)

theorem eta {a} {f : M.A → M.A} (j : M.ok (Graph f)) :
    M.lam a f = M.lam a (M.app (M.lam a f)) := by
  apply M.zfc.ext
  intro z
  rw [M.lam_mem _ j,M.lam_mem _ (M.app_named _)]
  exact exists_congr fun x => and_congr_right fun i => by rw [M.beta j i]

theorem pi_bound {u a} (c : Cover M.e M.ok u) (i : M.e a u)
    {b : M.A → M.A} (j : M.ok (Graph b)) (k : ∀ x, M.e x a → M.e (b x) u) :
    ∃ p, M.e p u ∧ ∀ f, M.Section a b f → M.e f p := by
  obtain ⟨l,t,g⟩ := c.collect j a i
  obtain ⟨r,m,n⟩ := (c.closed M.sets).union l t
  have sub (x y) (hx : M.e x a) (hy : M.e y (b x)) : M.e y r := by
    obtain ⟨z,iz,hz⟩ := g _ hx _ (k _ hx) rfl
    exact (n y).mpr ⟨z,iz,(show b x = z from hz) ▸ hy⟩
  obtain ⟨s,d,e⟩ := c.pair M.sets i m
  obtain ⟨q,v,w⟩ := c.mix s d
  obtain ⟨h,o,p⟩ := c.pair M.sets i v
  obtain ⟨z,y,zs⟩ := c.mix h o
  obtain ⟨u',l',u's⟩ := c.power M.sets y
  refine ⟨u',l',fun f hf => (u's f).mpr ?_⟩
  intro t ht
  rw [hf.1,M.lam_mem _ (M.app_named _)] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  apply (zs _).mpr
  intro t ht
  rcases (M.pair_mem _ _ _).mp ht with rfl|rfl
  · exact ⟨_,(p _).mpr (.inl rfl),hx⟩
  refine ⟨_,(p _).mpr (.inr rfl),(w _).mpr ?_⟩
  intro b' hb
  rcases (M.pair_mem _ _ _).mp hb with rfl|rfl
  · exact ⟨_,(e _).mpr (.inl rfl),hx⟩
  exact ⟨_,(e _).mpr (.inr rfl),sub _ _ hx (hf.2 _ hx)⟩

end Model

namespace Exp

def sections (a : Exp n) (b : Exp (n + 1)) : Test (n + 1) :=
  (equal (.var 0) (lam a.wk (app (.var 1) (.var 0)))).conj
    (.all ((mem (.var 0) a.wk.wk).imp (mem (app (.var 1) (.var 0)) b.under)))

theorem sections_iff (a : Exp n) (b : Exp (n + 1)) (M : Model) (v : Env M n) (f : M.A) :
    (sections a b).run M (push f v) ↔
      M.Section (a.run M v) (fun x => b.run M (push x v)) f := by
  refine and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ => ?_)
  exact iff_of_eq (congrArg (M.e _) (b.under_run M v x f))

def pi (a : Exp n) (b : Exp (n + 1)) : Exp n :=
  (sections a b).collect.aliasOf
    (fun M v => M.pi (a.run M v) (fun x => b.run M (push x v))) (by
      intro M v
      rw [Test.collect_run]
      apply congrArg M.set
      exact funext fun x => propext (sections_iff ..))

theorem pi_mem {a : Exp n} {b : Exp (n + 1)} {M : Model} {v : Env M n} {u}
    (c : Cover M.e M.ok u) (i : M.e (a.run M v) u)
    (j : ∀ x, M.e x (a.run M v) → M.e (b.run M (push x v)) u) :
    M.e ((pi a b).run M v) u ∧ ∀ f, M.e f ((pi a b).run M v) ↔
      M.Section (a.run M v) (fun x => b.run M (push x v)) f := by
  obtain ⟨p,h,k⟩ := M.pi_bound c i (b.named M v) j
  have l := M.cuts (transport ((sections a b).named M v) (fun _ _ => sections_iff ..)) k
  exact ⟨c.down M.sets h (fun x hx => k _ ((M.set_mem l x).mp hx)),M.set_mem l⟩

end Exp

end Hstar.Observation.Completion.Projection.CIC
