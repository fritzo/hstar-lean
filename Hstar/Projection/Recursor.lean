module

public import Hstar.Projection.Binder
import Hstar.Oracle.UniverseGraph

/-! # Dependent structural recursion on internal numbers and lists

Evaluation histories need only justify their own entries. Induction on
the least closed set proves existence and agreement of all histories
at each input, even in models without external well-foundedness.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy

inductive Kind where
  | nat | list

variable {n : ℕ}

namespace Model
variable (M : Model)
def succ (x : M.A) := M.set (fun y => M.e y x ∨ y = x)

theorem succ_mem (x : M.A) : Numerals.Next M.e x (M.succ x) := by
  obtain ⟨a,i⟩ := M.zfc.pair x x
  obtain ⟨b,j⟩ := M.zfc.pair x a
  obtain ⟨c,t⟩ := M.zfc.union b
  apply M.set_mem
  exact ⟨c,fun y => by simp [t,j,i,or_and_right,exists_or]⟩

def node : Kind → M.A → M.A → M.A
  | .nat, _, x => M.succ x
  | .list, a, x => M.cons a x

def labels : Kind → M.A → M.A
  | .nat, _ => M.pair M.nil M.nil
  | .list, d => d

def step : Kind → M.A → M.A → M.A → M.A → M.A
  | .nat, s, _, x, y => M.app (M.app s x) y
  | .list, s, a, x, y => M.app (M.app (M.app s a) x) y

theorem ne_nil (k : Kind) (a x : M.A) : M.node k a x ≠ M.nil := by
  intro h
  cases k with
  | nat => exact M.empty x (h ▸ (M.succ_mem x x).mpr (.inr rfl) : M.e x M.nil)
  | list => exact M.empty a (h ▸ (M.pair_mem a (M.pair a x) a).mpr (.inl rfl) : M.e a M.nil)

theorem node_inj (k : Kind) {a b x y d : M.A}
    (i : M.e a (M.labels k d)) (j : M.e b (M.labels k d))
    (h : M.node k a x = M.node k b y) : a = b ∧ x = y := by
  cases k with
  | list => exact M.inject h
  | nat =>
    have f := M.pair_mem M.nil M.nil
    refine ⟨(or_self_iff.mp ((f a).mp i)).trans (or_self_iff.mp ((f b).mp j)).symm,?_⟩
    change M.succ x = M.succ y at h
    by_contra ne
    exact asymm M.sets
      (((M.succ_mem y x).mp (h ▸ (M.succ_mem x x).mpr (.inr rfl) : M.e x (M.succ y))).resolve_right ne)
      (((M.succ_mem x y).mp (h.symm ▸ (M.succ_mem y y).mpr (.inr rfl) :
        M.e y (M.succ x))).resolve_right (Ne.symm ne))

def Closed (k : Kind) (d w : M.A) :=
  M.e M.nil w ∧ ∀ a, M.e a (M.labels k d) → ∀ x, M.e x w → M.e (M.node k a x) w

def Least (k : Kind) (d w : M.A) :=
  M.Closed k d w ∧ ∀ u, M.Closed k d u → ∀ x, M.e x w → M.e x u

def data (k : Kind) (d : M.A) := M.set fun x => ∀ u, M.Closed k d u → M.e x u

end Model

namespace Exp
def nil : Exp n :=
  (Test.all (mem (.var 0) (.var 1)).neg).desc.aliasOf (fun M _ => M.nil)
    (by intro M v; exact M.picks fun x => ⟨M.empty_eq _,by rintro rfl; exact M.empty⟩)

def succ (x : Exp n) : Exp n :=
  ((mem (.var 0) x.wk).disj (equal (.var 0) x.wk)).collect.aliasOf
    (fun M v => M.succ (x.run M v)) (by intro M v; rw [Test.collect_run]; rfl)

def node (k : Kind) (a x : Exp n) : Exp n :=
  match k with
  | .nat => x.succ
  | .list => cons a x

def labels (k : Kind) (d : Exp n) : Exp n :=
  match k with
  | .nat => pair nil nil
  | .list => d

def step (k : Kind) (s a x y : Exp n) : Exp n :=
  match k with
  | .nat => app (app s x) y
  | .list => app (app (app s a) x) y

def closed (k : Kind) (d w : Exp n) : Test n :=
  (mem nil w).conj (.all ((mem (.var 0) (labels k d).wk).imp
    (.all ((mem (.var 0) w.wk.wk).imp (mem (node k (.var 1) (.var 0)) w.wk.wk)))))

theorem closed_iff (k : Kind) (d w : Exp n) (M : Model) (v : Env M n) :
    (closed k d w).run M v ↔ M.Closed k (d.run M v) (w.run M v) := by cases k <;> rfl

def data (k : Kind) (d : Exp n) : Exp n :=
  (Test.all ((closed k d.wk.wk (.var 0)).imp (mem (.var 1) (.var 0)))).collect.aliasOf
    (fun M v => M.data k (d.run M v)) (by intro M v; rw [Test.collect_run]; cases k <;> rfl)

end Exp


namespace Model
variable (M : Model)
theorem least {k d w} (i : M.Closed k d w) : M.Least k d (M.data k d) := by
  let P (x : M.A) := ∀ u, M.Closed k d u → M.e x u
  have h : M.ok (fun x _ => P x) := by
    let p : Test 2 := .all ((Exp.closed k (.var 2) (.var 0)).imp (Exp.mem (.var 1) (.var 0)))
    cases k <;> exact p.named M (fun _ => d)
  have l := M.set_mem (M.cuts h (fun x g => g w i))
  exact ⟨⟨(l _).mpr (fun _ g => g.1),fun a j x g =>
    (l _).mpr fun u h => h.2 _ j _ ((l x).mp g u h)⟩,fun u h x j => (l _).mp j u h⟩

theorem induction {k d w} (i : M.Least k d w) {p : M.A → Prop}
    (j : M.ok (fun x _ => p x)) (z : p M.nil)
    (s : ∀ a, M.e a (M.labels k d) → ∀ x, M.e x w → p x → p (M.node k a x)) :
    ∀ x, M.e x w → p x := by
  have r : M.ok (fun x _ => M.e x w) :=
    M.closed.atom (f := id) (g := fun _ => w) M.sets.eq (M.sets.point w) M.closed.mem
  obtain ⟨u,t⟩ := M.cuts (p := fun x => M.e x w ∧ p x) (M.sets.meet r j) (a := w) (fun _ b => b.1)
  have l : M.Closed k d u := by
    refine ⟨(t _).mpr ⟨i.1.1,z⟩,fun a b x g => ?_⟩
    obtain ⟨f,q⟩ := (t _).mp g
    exact (t _).mpr ⟨i.1.2 _ b _ f,s _ b _ f q⟩
  exact fun x h => ((t _).mp (i.2 u l _ h)).2

theorem nat_iff (d w : M.A) : M.Closed .nat d w ↔ InductiveSet M.e w := by
  constructor
  · rintro ⟨i,j⟩
    exact ⟨⟨_,i,M.empty⟩,fun x b =>
      ⟨_,j _ ((M.pair_mem M.nil M.nil _).mpr (.inl rfl)) x b,M.succ_mem x⟩⟩
  rintro ⟨⟨z,i,j⟩,k⟩
  refine ⟨M.empty_eq z j ▸ i,fun _ _ x g => ?_⟩
  obtain ⟨y,l,t⟩ := k x g
  have h := M.zfc.ext y _ fun v => (t v).trans (M.succ_mem x v).symm
  change M.e (M.succ x) w
  exact h ▸ l

def nat := M.data .nat M.nil
theorem natural : M.Least .nat M.nil M.nat := by
  obtain ⟨a,i⟩ := M.zfc.infinity
  exact M.least ((M.nat_iff ..).mpr i)

theorem numbers : Numerals.Least M.e M.nat :=
  ⟨(M.nat_iff ..).mp M.natural.1,fun _ i => M.natural.2 _ ((M.nat_iff ..).mpr i)⟩

theorem nat_small {u} (c : Cover M.e M.ok u) : M.e M.nat u := by
  obtain ⟨a,i,g⟩ := c.infinite
  exact c.down M.sets i (M.numbers.2 a g)

def History (k : Kind) (d z s f : M.A) := ∀ x y, Rows.Cell M.e f x y →
  (x = M.nil ∧ y = z) ∨ ∃ a t r, M.e a (M.labels k d) ∧ x = M.node k a t ∧
    Rows.Cell M.e f t r ∧ y = M.step k s a t r

def Eval (k : Kind) (d z s x y : M.A) :=
  ∃ f, M.History k d z s f ∧ Rows.Cell M.e f x y

def recur (k : Kind) (d z s x : M.A) := M.pick (M.Eval k d z s x)

theorem insert (f x y : M.A) :
    ∃ g, ∀ i j, Rows.Cell M.e g i j ↔ Rows.Cell M.e f i j ∨ x = i ∧ y = j := by
  obtain ⟨a,h⟩ := M.zfc.pair (M.cons x y) (M.cons x y)
  obtain ⟨b,t⟩ := M.zfc.pair f a
  obtain ⟨g,l⟩ := M.zfc.union b
  have e (u) : M.e u g ↔ M.e u f ∨ u = M.cons x y := by
    simp [l,t,h,or_and_right,exists_or]
  refine ⟨g,fun i j => ?_⟩
  unfold Rows.Cell
  simp only [e,or_and_right,exists_or,exists_eq_left,M.fields]

theorem base (k : Kind) (d z s : M.A) (y : M.A) :
    M.Eval k d z s M.nil y ↔ y = z := by
  constructor
  · rintro ⟨f,h,i⟩
    rcases h _ _ i with p|⟨a,t,_,_,u,_⟩
    · exact p.2
    exact (M.ne_nil k a t u.symm).elim
  rintro rfl
  obtain ⟨f,p⟩ := M.insert M.nil M.nil y
  refine ⟨f,fun x r i => ?_,(p _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (p _ _).mp i with ⟨_,m,_⟩|⟨a,b⟩
  · exact (M.empty _ m).elim
  exact .inl ⟨a.symm,b.symm⟩

theorem more {k : Kind} {d z s a x r : M.A} (i : M.e a (M.labels k d))
    (h : ∀ y, M.Eval k d z s x y ↔ y = r) (y : M.A) :
    M.Eval k d z s (M.node k a x) y ↔ y = M.step k s a x r := by
  constructor
  · rintro ⟨f,g,t⟩
    rcases g _ _ t with l|⟨b,u,v,j,c,q,rfl⟩
    · exact (M.ne_nil k _ _ l.1).elim
    obtain ⟨rfl,rfl⟩ := M.node_inj k i j c
    rw [(h _).mp ⟨f,g,q⟩]
  rintro rfl
  obtain ⟨f,g,t⟩ := (h r).mpr rfl
  obtain ⟨u,p⟩ := M.insert f (M.node k a x) (M.step k s a x r)
  refine ⟨u,fun b v j => ?_,(p _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (p _ _).mp j with j|⟨rfl,rfl⟩
  · rcases g _ _ j with l|⟨c,w,q,l,m,n,e⟩
    · exact .inl l
    exact .inr ⟨c,w,q,l,m,(p _ _).mpr (.inl n),e⟩
  exact .inr ⟨a,x,r,i,rfl,(p _ _).mpr (.inl t),rfl⟩

end Model


namespace Exp

def row (f x y : Exp n) : Test n :=
  ⟨fun M v => Rows.Cell M.e (f.run M v) (x.run M v) (y.run M v),
    (cell f x y).code,fun M v => by exact ((cell f x y).spec M v).trans (cell_run ..)⟩

local notation "V" => Exp.var

def history (k : Kind) (d z s f : Exp n) : Test n :=
  let base := (equal (V 1) nil).conj (equal (V 0) z.wk.wk)
  let more := (mem (V 2) (labels k d).wk.wk.wk.wk.wk).conj
    ((equal (V 4) (node k (V 2) (V 1))).conj
      ((row f.wk.wk.wk.wk.wk (V 1) (V 0)).conj
        (equal (V 3) (step k s.wk.wk.wk.wk.wk (V 2) (V 1) (V 0)))))
  .all (.all ((row f.wk.wk (V 1) (V 0)).imp (base.disj more.ex.ex.ex)))

def eval (k : Kind) (d z s x y : Exp n) : Test n :=
  .ex ((history k d.wk z.wk s.wk (V 0)).conj (row (V 0) x.wk y.wk))

theorem eval_iff (k : Kind) (d z s x y : Exp n) (M : Model) (v : Env M n) :
    (eval k d z s x y).run M v ↔
      M.Eval k (d.run M v) (z.run M v) (s.run M v) (x.run M v) (y.run M v) := by
  cases k <;> rfl

def recur (k : Kind) (d z s x : Exp n) : Exp n :=
  (eval k d.wk z.wk s.wk x.wk (V 0)).desc.aliasOf
    (fun M v => M.recur k (d.run M v) (z.run M v) (s.run M v) (x.run M v))
    (by intro M v; cases k <;> rfl)

end Exp

namespace Model
variable (M : Model) {k : Kind} {d w : M.A}

theorem total (j : M.Least k d w) (z s : M.A) :
    ∀ x, M.e x w → ∀ y, M.Eval k d z s x y ↔ y = M.recur k d z s x := by
  refine M.induction j (p := fun x => ∀ y, M.Eval k d z s x y ↔ y = M.recur k d z s x) ?_ ?_ ?_
  · let p : Test 4 := .all ((Exp.eval k (.var 2) (.var 3) (.var 4) (.var 1) (.var 0)).iff
      (Exp.equal (.var 0) (Exp.recur k (.var 2) (.var 3) (.var 4) (.var 1))))
    cases k <;> exact p.named M (push d (push z (push s Fin.elim0)))
  · exact fun y => (M.base k d z s y).trans (by rw [recur,M.picks (M.base k d z s)])
  intro a i x _ h y
  exact (M.more i h y).trans (by
    change _ ↔ y = M.pick _
    rw [M.picks (M.more i h)])

theorem iota_nil (k : Kind) (d z s : M.A) : M.recur k d z s M.nil = z :=
  M.picks (M.base k d z s)

theorem iota_node (j : M.Least k d w) (z s : M.A) {a x}
    (i : M.e a (M.labels k d)) (h : M.e x w) :
    M.recur k d z s (M.node k a x) = M.step k s a x (M.recur k d z s x) :=
  M.picks (M.more i (M.total j z s _ h))

theorem recursor (j : M.Least k d w) {b : M.A → M.A} (named : M.ok (Graph b))
    {z s : M.A} (base : M.e z (b M.nil))
    (more : ∀ a, M.e a (M.labels k d) → ∀ x, M.e x w → ∀ y, M.e y (b x) →
      M.e (M.step k s a x y) (b (M.node k a x))) :
    ∀ x, M.e x w → M.e (M.recur k d z s x) (b x) := by
  refine M.induction j (p := fun x => M.e (M.recur k d z s x) (b x)) ?_ ?_ ?_
  · have r : M.ok (Graph (M.recur k d z s)) :=
      (Exp.recur k (.var 1) (.var 2) (.var 3) (.var 0)).named M
        (push d (push z (push s Fin.elim0)))
    exact M.closed.atom r named M.closed.mem
  · rwa [M.iota_nil]
  intro a i x h u
  rw [M.iota_node j z s i h]
  exact more a i x h _ u

end Model


namespace Model
variable (M : Model)
def mix (a : M.A) := M.set (fun z => ∀ w, M.e w z → ∃ x, M.e x a ∧ M.e w x)
theorem mix_spec (a : M.A) : ∀ z, M.e z (M.mix a) ↔
    ∀ w, M.e w z → ∃ x, M.e x a ∧ M.e w x :=
  M.set_mem (M.laws.mix a)

theorem mix_small {u a} (c : Cover M.e M.ok u) (i : M.e a u) : M.e (M.mix a) u := by
  obtain ⟨b,j,t⟩ := c.mix _ i
  exact c.down M.sets j (fun x h => (t x).mpr ((M.mix_spec _ x).mp h))

theorem pair_small {u x y} (c : Cover M.e M.ok u) (i : M.e x u) (j : M.e y u) :
    M.e (M.pair x y) u := by
  obtain ⟨a,k,t⟩ := c.pair M.sets i j
  exact c.down M.sets k (fun z h => (t z).mpr ((M.pair_mem _ _ _).mp h))

theorem nil_small {u} (c : Cover M.e M.ok u) : M.e M.nil u :=
  c.down M.sets (M.nat_small c) fun _ i => (M.empty _ i).elim

theorem pair_bound {x y a b} (i : M.e x a) (j : M.e y b) :
    M.e (M.pair x y) (M.mix (M.pair a b)) := by
  apply (M.mix_spec ..).mpr
  intro t h
  rcases (M.pair_mem _ _ _).mp h with rfl|rfl
  · exact ⟨_,(M.pair_mem _ _ _).mpr (.inl rfl),i⟩
  exact ⟨_,(M.pair_mem _ _ _).mpr (.inr rfl),j⟩

theorem range_small {u a} (c : Cover M.e M.ok u) (i : M.e a u) {f : M.A → M.A}
    (j : M.ok (Graph f)) (k : ∀ x, M.e x a → M.e (f x) u) :
    ∃ b, M.e b u ∧ ∀ y, M.e y b ↔ ∃ x, M.e x a ∧ f x = y := by
  obtain ⟨b,l⟩ := M.sets.maps j (fun _ _ _ p q => p.symm.trans q) a
  obtain ⟨d,t,h⟩ := c.collect j a i
  refine ⟨b,c.down M.sets t (fun y m => ?_),l⟩
  obtain ⟨x,p,rfl⟩ := (l _).mp m
  obtain ⟨z,g,r⟩ := h x p _ (k x p) rfl
  exact r.symm ▸ g

end Model

def Exp.mix (a : Exp n) : Exp n :=
  (Test.all ((Exp.mem (.var 0) (.var 1)).imp (.ex
    ((Exp.mem (.var 0) a.wk.wk.wk).conj (Exp.mem (.var 1) (.var 0)))))).collect.aliasOf
      (fun M v => M.mix (a.run M v)) (by intro M v; rw [Test.collect_run]; rfl)

namespace Model
variable (M : Model)

/-- Bound the lists of each length by iterating two mixtures. The union
of the exact range is closed and belongs to the element universe. -/
theorem list_bound {u d} (c : Cover M.e M.ok u) (i : M.e d u) :
    ∃ b, M.e b u ∧ M.Closed .list d b := by
  let f := fun x => M.mix (M.pair d (M.mix (M.pair d x)))
  have h : M.ok (Graph f) :=
    (Exp.pair (.var 1) (Exp.pair (.var 1) (.var 0)).mix).mix.named M (fun _ : Fin 1 => d)
  let z := M.pair M.nil M.nil
  let s := M.lam M.nat (fun _ => M.lam u f)
  have step (x) (hx : M.e x M.nat) (y) (hy : M.e y u) :
      M.app (M.app s x) y = f y := by
    unfold s
    rw [M.beta (f := fun _ => M.lam u f) (M.sets.point _) hx,M.beta h hy]
  let g := M.recur .nat M.nil z s
  have j : M.ok (Graph g) := (Exp.recur .nat .nil (.var 1) (.var 2) (.var 0)).named
    M (push z (push s Fin.elim0))
  have t : ∀ x, M.e x M.nat → M.e (g x) u := by
    apply M.recursor M.natural (b := fun _ => u) (M.sets.point u)
      (M.pair_small c (M.nil_small c) (M.nil_small c))
    intro _ _ x hx y hy
    change M.e (M.app (M.app s x) y) u
    rw [step x hx y hy]
    exact M.mix_small c (M.pair_small c i (M.mix_small c (M.pair_small c i hy)))
  obtain ⟨a,p,q⟩ := M.range_small c (M.nat_small c) j t
  obtain ⟨b,l,m⟩ := (c.closed M.sets).union a p
  have label : M.e M.nil (M.labels .nat M.nil) := (M.pair_mem _ _ _).mpr (.inl rfl)
  refine ⟨b,l,(m _).mpr ⟨g M.nil,(q _).mpr ⟨_,M.natural.1.1,rfl⟩,?_⟩,?_⟩
  · unfold g
    rw [M.iota_nil]
    exact (M.pair_mem _ _ _).mpr (.inl rfl)
  intro x hx y hy
  obtain ⟨r,hr,yr⟩ := (m y).mp hy
  obtain ⟨n,hn,rfl⟩ := (q r).mp hr
  refine (m _).mpr ⟨_,(q _).mpr ⟨_,M.natural.1.2 _ label _ hn,rfl⟩,?_⟩
  change M.e (M.cons x y) (M.recur .nat M.nil z s (M.node .nat M.nil n))
  rw [M.iota_node M.natural z s label hn]
  change M.e _ (M.app (M.app s n) (g n))
  rw [step _ hn _ (t n hn)]
  exact M.pair_bound hx (M.pair_bound hx yr)

theorem list_small {u d} (c : Cover M.e M.ok u) (i : M.e d u) :
    M.e (M.data .list d) u ∧ M.Least .list d (M.data .list d) := by
  obtain ⟨_,k,l⟩ := M.list_bound c i
  have j := M.least l
  exact ⟨c.down M.sets k (j.2 _ l),j⟩

end Model

end Hstar.Observation.Completion.Projection.CIC
