module

public import Hstar.Projection.Ordinals
public import Hstar.Projection.Arithmetic
import Hstar.Oracle.AppliedChain
import Hstar.Oracle.UniverseGraph
public import Hstar.Oracle.AppliedModel
import Hstar.Oracle.AppliedStageModel

/-! # One decoder for the least inductive set and the numerical trace

The membership functions, recursion stages and numerical decoder use the
same data vertices. The decoder is required to be bijective only on the
least inductive set.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Representation
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Numerals
open Reflection Work FirstOrder FirstOrder.Applying
open Arithmetic
open Indexed (single build)
open Cut (numeral num_inj)
variable {A : Type} {k n : ℕ}
local notation "v" => Exp.var
local infixl:70 " ◇ " => Exp.ap
local infix:55 " ≐ " => Form.eq
local infixr:53 " ⋏ₚ " => Form.meet

def inside (p : Formula n) (z : Fin k) (i : Fin n → Fin k) : Form k :=
  (compile (.ofFormula p)).rename (Fin.snoc (α := fun _ => Fin k) i z)

theorem inside_iff (o : Ops A) (u : Fin k → A) (p : Formula n) (z : Fin k)
    (i : Fin n → Fin k) (x : Fin n → Data o (u z)) (h : ∀ j, u (i j) = (x j).val) :
    (inside p z i).holds o u ↔ p.trueAt (edge o (u z)) x := by
  rw [inside,Form.holds_rename,← Indexed.Rule.ofFormula_iff _ (table o (u z)),← compile_iff]
  apply iff_of_eq
  apply congrArg (fun f => (compile (.ofFormula p)).holds o f)
  funext j
  cases j using Fin.lastCases <;> simp [env,h]

def triple {B : Type} (x y z : B) : Fin 3 → B := Fin.cases x (Fin.cases y fun _ => z)

theorem read_three (o : Ops A) (u : Fin k → A) (p : Formula 3) (z i j l : Fin k)
    (x y t : Data o (u z)) (a : u i = x.val) (b : u j = y.val) (c : u l = t.val) :
    (inside p z (triple i j l)).holds o u ↔ p.trueAt (edge o (u z)) (triple x y t) := by
  apply inside_iff
  intro q
  cases q using Fin.cases with
  | zero => exact a
  | succ r => cases r using Fin.cases
              · exact b
              · exact c

def over (z : Fin k) (p : Form (k + 1)) := Form.all (.imp (guard (v z.succ) (v 0)) p)
def member (z w : Fin k) (p : Form (k + 1)) := over z (.imp (Recursion.mem z.succ 0 w.succ) p)

theorem member_iff (o : Ops A) (u : Fin k → A) (z w : Fin k) (p : Form (k + 1))
    (a : Data o (u z)) (i : u w = a.val) :
    (member z w p).holds o u ↔
      ∀ x : Data o (u z), edge o (u z) x a → p.holds o (Fin.cases x.val u) := by
  simp only [member,over,Form.holds,Form.holds_imp,Subtype.forall]
  unfold Recursion.mem Applying.test
  simp only [Form.holds,Exp.run,Fin.cases_succ,i]
  rfl

def decode (o : Ops A) (d : A) {z : A} (x : Data o z) := o.ap d x.val

structure Link (o : Ops A) (z d : A) (w : Data o z) : Prop where
  least : Least (edge o z) w
  onto : ∀ t, Number o t → ∃ x, edge o z x w ∧ decode o d x = t
  number : ∀ x, edge o z x w → Number o (decode o d x)
  empty : ∀ x, edge o z x w → (Empty (edge o z) x ↔ decode o d x = Arithmetic.zero o)
  inj : ∀ x, edge o z x w → ∀ y, edge o z y w → decode o d x = decode o d y → x = y
  step : ∀ x, edge o z x w → ∀ y, edge o z y w →
    (Next (edge o z) x y ↔ succ o (decode o d x) = decode o d y)
  lt : ∀ x, edge o z x w → ∀ y, edge o z y w →
    smaller o (decode o d x) (decode o d y) → edge o z x y
  plus : ∀ x, edge o z x w → ∀ y, edge o z y w → ∀ t, edge o z t w →
    (Plus (edge o z) x y t ↔ add o (decode o d x) (decode o d y) = decode o d t)
  times : ∀ x, edge o z x w → ∀ y, edge o z y w → ∀ t, edge o z t w →
    (Times (edge o z) x y t ↔ mul o (decode o d x) (decode o d y) = decode o d t)

theorem realize {z : Completion} (m : Witness concrete z) (a : Addresses z)
    (wf : WellFounded (edge concrete z)) : ∃ d w, Link concrete z d w := by
  have h := m.universeOf
  obtain ⟨w,f,r⟩ := standard h.zfc wf
  obtain ⟨d,u⟩ := a (Function.extend f numeral (fun _ => numeral 0))
  have k (n : ℕ) : decode concrete d (f n) = numeral n :=
    (u _).trans ((r.inj h).extend_apply ..)
  refine ⟨d,w,r.least,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t i
    obtain ⟨n,rfl⟩ := (number_iff _).mp i
    exact ⟨_,(r.all _).mpr ⟨n,rfl⟩,k n⟩
  all_goals
    have on (P : Data concrete z → Prop) :
        (∀ x, edge concrete z x w → P x) ↔ ∀ n, P (f n) := by
      refine ⟨fun b n => b _ ((r.all _).mpr ⟨n,rfl⟩),fun b x i => ?_⟩
      obtain ⟨n,rfl⟩ := (r.all _).mp i
      exact b n
    simp only [on,k]
  · exact num_at
  · intro i
    rw [r.empty_iff h]
    exact ⟨fun j => congrArg numeral (r.inj h j),fun j => congrArg f (num_inj j)⟩
  · exact fun _ _ j => congrArg f (num_inj j)
  · intro i j
    rw [r.next_iff h,succ_at_num]
    exact ⟨fun l => congrArg numeral (r.inj h l.symm),fun l => congrArg f (num_inj l.symm)⟩
  · exact fun i j l => (r.mem _ _).mpr ⟨i,lt_of_smaller l,rfl⟩
  · intro i j l
    rw [r.add h,add_num]
    exact ⟨fun g => congrArg numeral (r.inj h g.symm),fun g => congrArg f (num_inj g.symm)⟩
  intro i j l
  rw [r.mul h,mul_num]
  exact ⟨fun g => congrArg numeral (r.inj h g.symm),fun g => congrArg f (num_inj g.symm)⟩


def column (i : Fin k) (z : Fin k) := v z ◇ v i

def tripleLaw : Form 6 :=
  let x := column 2 4
  let y := column 1 4
  let t := column 0 4
  .iff (inside (Numerals.plus 0 1 2) 5 (triple 2 1 0)) (add (build 6) x y ≐ t) ⋏ₚ
  .iff (inside (Numerals.times 0 1 2) 5 (triple 2 1 0)) (mul (build 6) x y ≐ t)

def pairLaw : Form 5 :=
  let x := column 1 3
  let y := column 0 3
  .imp (x ≐ y) (v 1 ≐ v 0) ⋏ₚ
  .iff (inside (Numerals.next 0 1) 4 (triple 1 0 0)) (succ (build 5) x ≐ y) ⋏ₚ
  .imp (someNum (column 1 4 ≐ succ (build 6) (add (build 6) (column 2 4) (v 0))))
    (Recursion.mem 4 1 0) ⋏ₚ member 4 2 tripleLaw

def domainLaw : Form 3 :=
  inside (least (k := 0)) 2 (fun _ => 0) ⋏ₚ
  each (.ex (.meet (guard (v 4) (v 0)) (.meet (Recursion.mem 4 0 2) (column 0 3 ≐ v 1)))) ⋏ₚ
  member 2 0 (valNum (column 0 2) ⋏ₚ
    .iff (inside (Numerals.empty 0) 3 (triple 0 0 0)) (column 0 2 ≐ .lit .k) ⋏ₚ
    member 3 1 pairLaw)

def args {o : Ops A} {z : A} (d : A) (w : Data o z) : Fin 3 → A :=
  Fin.cases w.val (Fin.cases d (single z))

theorem triple_iff (o : Ops A) (z d : A) (w x y u : Data o z) :
    tripleLaw.holds o (Fin.cases u.val (Fin.cases y.val (Fin.cases x.val (args d w)))) ↔
      (Plus (edge o z) x y u ↔ add o (decode o d x) (decode o d y) = decode o d u) ∧
      (Times (edge o z) x y u ↔ mul o (decode o d x) (decode o d y) = decode o d u) := by
  rw [tripleLaw,Form.holds,Form.holds_iff,Form.holds_iff,
    read_three _ _ _ _ _ _ _ x y u rfl rfl rfl,read_three _ _ _ _ _ _ _ x y u rfl rfl rfl]
  rfl

theorem pair_iff (o : Ops A) (z d : A) (w x y : Data o z) :
    pairLaw.holds o (Fin.cases y.val (Fin.cases x.val (args d w))) ↔
      (decode o d x = decode o d y → x = y) ∧
      (Next (edge o z) x y ↔ succ o (decode o d x) = decode o d y) ∧
      (smaller o (decode o d x) (decode o d y) → edge o z x y) ∧
      ∀ t, edge o z t w →
      (Plus (edge o z) x y t ↔ add o (decode o d x) (decode o d y) = decode o d t) ∧
      (Times (edge o z) x y t ↔ mul o (decode o d x) (decode o d y) = decode o d t) := by
  rw [pairLaw,Form.holds,Form.holds,Form.holds,Form.holds_iff,
    read_three _ _ _ _ _ _ _ x y y rfl rfl rfl,member_iff _ _ _ _ _ w rfl]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ (forall_congr' fun u =>
    imp_congr_right fun _ => triple_iff o z d w x y u)))
  · rw [Form.holds_imp]
    exact imp_congr_right fun _ => Subtype.val_inj
  simp only [Form.holds_imp,someNum,Form.holds_ex,num_iff,Form.holds]
  rfl

def link : Form 1 := .ex (.ex (.meet (guard (v 2) (v 0)) domainLaw))

theorem link_iff (o : Ops A) (z : A) : link.holds o (single z) ↔ ∃ d w, Link o z d w := by
  rw [link,Form.holds_ex]
  apply exists_congr
  intro d
  rw [Form.holds_ex]
  change (∃ x, accepts o z x ∧ domainLaw.holds o (Fin.cases x (Fin.cases d (single z)))) ↔ _
  refine Iff.trans (b := ∃ w : Data o z, domainLaw.holds o (args d w))
    ⟨fun ⟨x,i,j⟩ => ⟨⟨x,i⟩,j⟩,fun ⟨w,i⟩ => ⟨w.val,w.property,i⟩⟩ ?_
  apply exists_congr
  intro w
  rw [domainLaw,Form.holds,Form.holds,inside_iff _ _ _ _ _ (fun _ => w) (fun _ => rfl),
    each_iff,member_iff _ _ _ _ _ w rfl]
  let ctx (x : Data o z) : Fin 4 → A := Fin.cases x.val (args d w)
  have j (x : Data o z) := member_iff o (ctx x) 3 1 pairLaw w rfl
  have p (x : Data o z) := read_three o (ctx x) (Numerals.empty 0)
    3 0 0 0 x x x rfl rfl rfl
  have body (x : Data o z) :
      (valNum (column 0 2) ⋏ₚ
        .iff (inside (Numerals.empty 0) 3 (triple 0 0 0)) (column 0 2 ≐ .lit .k) ⋏ₚ
        member 3 1 pairLaw).holds o (ctx x) ↔
        Number o (decode o d x) ∧ (Empty (edge o z) x ↔ decode o d x = Arithmetic.zero o) ∧
        ∀ y, edge o z y w →
          (decode o d x = decode o d y → x = y) ∧
          (Next (edge o z) x y ↔ succ o (decode o d x) = decode o d y) ∧
          (smaller o (decode o d x) (decode o d y) → edge o z x y) ∧
          ∀ t, edge o z t w →
          (Plus (edge o z) x y t ↔ add o (decode o d x) (decode o d y) = decode o d t) ∧
          (Times (edge o z) x y t ↔ mul o (decode o d x) (decode o d y) = decode o d t) := by
    rw [Form.holds,Form.holds,Form.holds_iff,val_iff,p x,j x]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun y =>
      imp_congr_right fun _ => pair_iff o z d w x y))
  refine Iff.trans (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun x => imp_congr_right fun _ => body x))) ?_
  simp only [Form.holds_ex,Form.holds]
  constructor
  · rintro ⟨l,t,m⟩
    refine ⟨l,?_,fun x i => (m x i).1,fun x i => (m x i).2.1,
      fun x i y b => ((m x i).2.2 y b).1,fun x i y b => ((m x i).2.2 y b).2.1,
      fun x i y b => ((m x i).2.2 y b).2.2.1,fun x i y b u c => ?_,fun x i y b u c => ?_⟩
    · intro x i
      obtain ⟨y,b,g⟩ := t _ i
      exact ⟨⟨y,b⟩,g⟩
    · exact (((m x i).2.2 y b).2.2.2 u c).1
    exact (((m x i).2.2 y b).2.2.2 u c).2
  intro l
  refine ⟨l.least,?_,fun x i => ⟨l.number x i,l.empty x i,fun y b =>
    ⟨l.inj x i y b,l.step x i y b,l.lt x i y b,fun u c =>
      ⟨l.plus x i y b u c,l.times x i y b u c⟩⟩⟩⟩
  intro t i
  obtain ⟨x,b,g⟩ := l.onto t i
  exact ⟨x.val,x.property,b,g⟩


namespace Lists
open ScottData (encode cons put)
open DataTerms (value)
variable {e : Rel A} {ok : Rel A → Prop}

def Cell (e : Rel A) (x y z : A) :=
  ∃ t, Classes.Pair e t x y ∧ Classes.Pair e z x t

theorem cell_inj (h : Universe e ok) {x y z a b : A} (i : Cell e x y z) (j : Cell e a b z) :
    x = a ∧ y = b := by
  obtain ⟨_,m,n⟩ := i
  obtain ⟨_,p,q⟩ := j
  exact (fields h m n _ _).mp ((fields h p q _ _).mpr ⟨rfl,rfl⟩)

theorem cell_lt {x y z : A} (i : Cell e x y z) : Relation.TransGen e y z := by
  obtain ⟨_,m,n⟩ := i
  exact .tail (.single ((m _).mpr (.inr rfl))) ((n _).mpr (.inr rfl))

theorem reader (h : Universe e ok) (wf : WellFounded e) :
    ∃ r : A → List A, (∀ z, Empty e z → r z = []) ∧
      ∀ x y z, Cell e x y z → r z = x :: r y := by
  classical
  let step (z : A) (g : (y : A) → Relation.TransGen e y z → List A) :=
    if p : ∃ a : A × A, Cell e a.1 a.2 z then
      p.choose.1 :: g _ (cell_lt p.choose_spec)
    else []
  let r := wf.transGen.fix step
  refine ⟨r,?_,?_⟩
  · intro z i
    have j : ¬∃ a : A × A, Cell e a.1 a.2 z := by
      rintro ⟨a,t,_,n⟩
      exact i t ((n _).mpr (.inr rfl))
    rw [show r z = _ from WellFounded.fix_eq wf.transGen step z]
    simp only [step,dite_eq_right j]
  intro x y z i
  have j : ∃ a : A × A, Cell e a.1 a.2 z := ⟨(x,y),i⟩
  have t := cell_inj h j.choose_spec i
  rw [show r z = _ from WellFounded.fix_eq wf.transGen step z]
  simp only [step,dite_eq_left j,t.1]
  exact congrArg (fun u => x :: r u) t.2

def mapper : List Completion → Completion
  | [] => app (value .k) (value .k)
  | x :: xs => app (app (value .s)
      (app (app (value .b) (value cons)) (app (app (value .c) (value .identity)) x))) (mapper xs)

theorem mapper_at (xs : List Completion) (f : Completion) :
    app (mapper xs) f = encode (xs.map (app f)) := by
  induction xs with
  | nil => exact ScottData.vk ..
  | cons x xs ih =>
    rw [mapper,ScottData.vs,ScottData.vb,ScottData.vc,ScottData.vi,ih]
    rfl

def read (o : Ops A) (l f x : A) := o.ap (o.ap l x) f

structure Link (o : Ops A) (z l : A) : Prop where
  nil : ∀ x : Data o z, Empty (edge o z) x → ∀ f, read o l f x.val = Arithmetic.zero o
  cell : ∀ x y t : Data o z, Cell (edge o z) x y t → ∀ f,
    read o l f t.val = o.ap (o.ap (o.const cons) (o.ap f x.val)) (read o l f y.val)
  trace : ∀ p q, o.ap (o.const lists) p = o.ap (o.const lists) q ↔
    ∀ (x : Data o z) f, o.ap p (read o l f x.val) = o.ap q (read o l f x.val)

theorem realize {z : Completion} (m : Witness concrete z) (a : Addresses z)
    (wf : WellFounded (edge concrete z)) : ∃ l, Link concrete z l := by
  have h := m.universeOf
  obtain ⟨r,nil,cell⟩ := reader h wf
  obtain ⟨l,b⟩ := a (fun x => mapper ((r x).map Subtype.val))
  have k (x : Data concrete z) (f : Completion) :
      read concrete l f x.val = encode ((r x).map fun y => app f y.val) := by
    change app (app l x.val) f = _
    rw [b,mapper_at,List.map_map]
    rfl
  refine ⟨l,fun x i f => ?_,fun x y t i f => ?_,fun p q => ?_⟩
  · rw [k,nil _ i]; rfl
  · rw [k,k,cell _ _ _ i]; rfl
  refine (lists_iff p q).trans ⟨fun i x f => ?_,?_⟩
  · rw [k]; exact i _
  intro i xs
  obtain ⟨_,d,std⟩ := standard h.zfc wf
  have j := std.inj h
  have surj (ys : List (Data concrete z)) : ∃ x, r x = ys := by
    induction ys with
    | nil =>
      obtain ⟨u,g⟩ := h.zfc.empty
      exact ⟨u,nil u g⟩
    | cons x xs ih =>
      obtain ⟨y,rfl⟩ := ih
      obtain ⟨t,c⟩ := h.zfc.pair x y
      obtain ⟨u,g⟩ := h.zfc.pair x t
      exact ⟨u,cell _ _ _ ⟨t,c,g⟩⟩
  obtain ⟨x,t⟩ := surj ((List.range xs.length).map d)
  let g (n : ℕ) := xs[n]?.getD (value .k)
  obtain ⟨f,u⟩ := a (Function.extend d g (fun _ => value .k))
  have e : (r x).map (fun y => app f y.val) = xs := by
    rw [t,List.map_map]
    apply List.ext_getElem
    · simp
    intro n hn h'
    simp [Function.comp_apply,u,j.extend_apply,g,h']
  have eq := i x f
  rw [k,e] at eq
  exact eq



def cellFormula : Formula 3 :=
  .ex (.and (Classes.pair 0 1 2) (Classes.pair 3 1 0))

def clause : Form 2 :=
  over 1 (.imp (inside (Numerals.empty 0) 2 (triple 0 0 0)) (.all ((v 2 ◇ v 1 ◇ v 0) ≐ .lit .k))) ⋏ₚ
  over 1 (over 2 (over 3 (.imp (inside cellFormula 4 (triple 2 1 0))
    (.all ((v 4 ◇ v 1 ◇ v 0) ≐ (.lit cons ◇ (v 0 ◇ v 3) ◇ (v 4 ◇ v 2 ◇ v 0))))))) ⋏ₚ
  .all (.all (.iff ((.lit lists ◇ v 1) ≐ (.lit lists ◇ v 0))
    (over 3 (.all ((v 3 ◇ (v 4 ◇ v 1 ◇ v 0)) ≐ (v 2 ◇ (v 4 ◇ v 1 ◇ v 0)))))))

theorem over_iff (o : Ops A) (u : Fin k → A) (z : Fin k) (p : Form (k + 1)) :
    (over z p).holds o u ↔ ∀ x : Data o (u z), p.holds o (Fin.cases x.val u) := by
  simp only [over,Form.holds,Form.holds_imp,Subtype.forall]
  rfl

theorem clause_iff (o : Ops A) (z l : A) :
    clause.holds o (Fin.cases l (single z)) ↔ Link o z l := by
  rw [clause,Form.holds,Form.holds]
  refine Iff.trans (and_congr ?_ (and_congr ?_ ?_))
    (show (_ ∧ _ ∧ _) ↔ Link o z l from
      ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun g => ⟨g.nil,g.cell,g.trace⟩⟩)
  · rw [over_iff]
    refine forall_congr' fun x => ?_
    rw [Form.holds_imp]
    exact imp_congr (read_three o (args l x) (Numerals.empty 0) 2 0 0 0 x x x rfl rfl rfl) Iff.rfl
  · rw [over_iff]
    refine forall_congr' fun x => ?_
    rw [over_iff]
    refine forall_congr' fun y => ?_
    rw [over_iff]
    refine forall_congr' fun t => ?_
    rw [Form.holds_imp]
    let u : Fin 5 → A := Fin.cases t.val (Fin.cases y.val (args l x))
    exact imp_congr (read_three o u cellFormula 4 2 1 0 x y t rfl rfl rfl) Iff.rfl
  simp only [Form.holds,Form.holds_iff,over_iff]
  rfl

end Lists

/-- Both decoders share the membership relation selected by the outer binder. -/
def links : Form 1 := link ⋏ₚ Lists.clause.ex

/-- Callable sets with Selection and Mixing. No stage or universe premise. -/
def linked : Form 0 := Arithmetic.basic ⋏ₚ (conditions laws ⋏ₚ links).ex

theorem linked_iff (o : Ops A) : linked.true o ↔ Arithmetic.basic.true o ∧
    ∃ z, Witness o z ∧ (∃ d w, Link o z d w) ∧ ∃ l, Lists.Link o z l := by
  rw [linked,Form.true,Form.holds,Form.holds_ex]
  refine and_congr Iff.rfl (exists_congr fun z => ?_)
  change (conditions laws ⋏ₚ links).holds o (single z) ↔ _
  rw [links,Form.holds,Form.holds,conditions_iff,Form.holds_ex,link_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => Lists.clause_iff ..))

def levels : Form 0 :=
  Arithmetic.basic ⋏ₚ ((Scales.acceptsAt 7) ⋏ₚ Recursion.stages.ex ⋏ₚ links).ex

theorem levels_iff (o : Ops A) : levels.true o ↔ Arithmetic.basic.true o ∧
    ∃ z, Witness o z ∧ holds (edge o z) (chain 8) ∧ (∃ t, Stages o z t) ∧
      (∃ d w, Link o z d w) ∧ ∃ l, Lists.Link o z l := by
  rw [levels,Form.true,Form.holds,Form.holds_ex]
  refine and_congr Iff.rfl (exists_congr fun z => ?_)
  change ((Scales.acceptsAt 7) ⋏ₚ Recursion.stages.ex ⋏ₚ link ⋏ₚ Lists.clause.ex).holds o
    (single z) ↔ _
  rw [Form.holds,Form.holds,Form.holds,Scales.accepts_iff,Form.holds_ex,
    Form.holds_ex,link_iff,and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (exists_congr fun _ => Recursion.stages_iff ..)
      (and_congr Iff.rfl (exists_congr fun _ => Lists.clause_iff ..))))

theorem levels_true : levels.true concrete := by
  obtain ⟨z,m,a,wf,k⟩ := wellFoundedModel.{8}
  exact (levels_iff _).mpr ⟨basic_true,z,m,(k _).mpr ((Hierarchy.ground _).mpr chain_eight),
    Recursion.realize m a,realize m a wf,Lists.realize m a wf⟩

theorem forget_levels (o : Ops A) (h : levels.true o) : linked.true o := by
  obtain ⟨j,z,m,_,_,r⟩ := (levels_iff o).mp h
  exact (linked_iff o).mpr ⟨j,z,m,r⟩

theorem linked_true : linked.true concrete := forget_levels _ levels_true

abbrev bundle := Arithmetic.theory levels

theorem sound : Certified bundle := Arithmetic.certified levels_true

theorem derive_linked : Proves bundle (claim linked) :=
  FirstOrder.derive (Arithmetic.core_in levels) (Arithmetic.fact levels) fun o => forget_levels o

theorem local_in (p : Form 0) : Projection.theory ⊆ Arithmetic.theory p := by
  intro t i
  rcases List.mem_append.mp i with j | j
  · rcases List.mem_append.mp j with h | h
    · apply Arithmetic.core_in
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
      apply List.mem_map_of_mem
      exact (List.mem_append.mp m).elim (List.mem_append_left _)
        (fun u => List.mem_append_right _ (.tail _ (List.mem_append_left _ u)))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ j))

theorem extends_levels (o : Ops A) (i : levels.true o) : Unified.premise.true o := by
  obtain ⟨_,z,m,g,t,_⟩ := (levels_iff o).mp i
  rw [Unified.premise,Scales.premise,Form.true,Form.holds_ex]
  obtain ⟨u,l⟩ := t
  refine ⟨z,(Scales.accepts_iff ..).mpr ⟨m,g⟩,?_⟩
  rw [Form.holds_ex]
  exact ⟨u,(Recursion.stages_iff ..).mpr l⟩


open Schema in
def draftFor (p : Form 0) : List Clause :=
  let closed : Clause := ⟨[],.proof (.const (Formal.push Flat.Spell.top (Key.term p)))⟩
  Unified.basis ++ [closed] ++ (literals ++ traces) ++ Unified.exchange

theorem exact_for (p : Form 0) :
    (draftFor p).map Schema.Clause.family = Arithmetic.theory p := by
  rw [draftFor,List.map_append,List.map_append,List.map_append,Unified.exact_basis]
  rfl

theorem allowed_for (p : Form 0) : (draftFor p).length = 33 ∧
    (draftFor p).all Schema.Clause.allowed = true := by
  exact ⟨rfl,rfl⟩

theorem holds_for {p : Form 0} (h₀ : p.true concrete) (σ : ℕ → Completion) :
    (draftFor p).Forall (Schema.Clause.holds σ) := by
  have h := Unified.sound σ
  rw [Unified.draft,List.forall_append,List.forall_append,List.forall_append] at h
  rw [draftFor,List.forall_append,List.forall_append,List.forall_append]
  exact ⟨⟨⟨h.1.1.1,fun _ => (Key.valid p).mpr h₀⟩,h.1.2⟩,h.2⟩

def draft := draftFor levels

theorem exact_rules : draft.map Schema.Clause.family = bundle := exact_for levels

theorem allowed : draft.length = 33 ∧ draft.all Schema.Clause.allowed = true := allowed_for levels

theorem holds_all (σ : ℕ → Completion) : draft.Forall (Schema.Clause.holds σ) :=
  holds_for levels_true σ

end Hstar.Observation.Completion.Projection.Representation
