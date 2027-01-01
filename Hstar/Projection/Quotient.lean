module

public import Hstar.Projection.Recursor
import Hstar.Oracle.UniverseGraph

/-! # Truth values, uniform choice and quotients

Propositions are subsets of the singleton of the empty set. Two inputs
have the same class when all functions respecting the relation agree
on them. The generating relation need not be transitive or symmetric.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
variable {n : ℕ}

namespace Model
variable (M : Model)
def proof (p : Prop) := M.set (fun x => x = M.nil ∧ p)
def prop := M.set (fun a => ∀ x, M.e x a → x = M.nil)
def Chooses (u f : M.A) :=
  ∀ a, M.e a u → (∃ x, M.e x a) → M.e (M.app f a) a

theorem proof_mem (p : Prop) (x : M.A) : M.e x (M.proof p) ↔ x = M.nil ∧ p := by
  apply M.set_mem
  by_cases h : p
  · exact ⟨M.pair M.nil M.nil,fun x => by rw [M.pair_mem]; simp [h]⟩
  exact ⟨M.nil,fun x => iff_of_false (M.empty _) (fun i => h i.2)⟩

theorem prop_mem (a : M.A) : M.e a M.prop ↔ ∀ x, M.e x a → x = M.nil := by
  apply M.set_mem
  obtain ⟨b,i⟩ := M.zfc.power (M.pair M.nil M.nil)
  exact ⟨b,fun y => (i _).trans (forall_congr' fun x =>
    imp_congr_right fun _ => (M.pair_mem ..).trans or_self_iff)⟩

theorem prop_small {u} (c : Cover M.e M.ok u) : M.e M.prop u := by
  obtain ⟨b,i,j⟩ := c.power M.sets (M.pair_small c (M.nil_small c) (M.nil_small c))
  exact c.down M.sets i fun a h =>
    (j a).mpr fun x t => (M.pair_mem ..).mpr (.inl ((M.prop_mem a).mp h _ t))

theorem proof_type (p : Prop) : M.e (M.proof p) M.prop :=
  (M.prop_mem _).mpr fun _ i => ((M.proof_mem ..).mp i).1

theorem choice (u : M.A) : ∃ f, M.Chooses u f := by
  obtain ⟨q,i,j,_⟩ := M.laws.select M.sets.rows
  obtain ⟨f,k⟩ := graph_set M.sets i j.single u
  refine ⟨f,fun a h => ?_⟩
  rintro ⟨x,l⟩
  obtain ⟨y,t⟩ := j.hit a x l
  have e : M.app f a = y := M.picks fun b =>
    (k a b).trans ⟨fun g => j.single _ _ _ g.2 t,by rintro rfl; exact ⟨h,t⟩⟩
  rw [e]
  exact j.sub _ _ t

def Respects (d r f : M.A) := ∀ x, M.e x d → ∀ y, M.e y d →
  M.e M.nil (M.app (M.app r x) y) → M.app f x = M.app f y

def Class (d r x : M.A) := M.set fun y =>
  M.e y d ∧ ∀ f, M.Respects d r f → M.app f x = M.app f y

def quot (d r : M.A) := M.set fun a => ∃ x, M.e x d ∧ M.Class d r x = a

end Model

namespace Exp
local notation "V" => Exp.var
local infixl:72 " ⋆ " => Exp.app
local infix:55 " ∈ₑ " => Exp.mem
local infix:55 " ≐ " => Exp.equal

def prop : Exp n :=
  (Test.all ((V 0 ∈ₑ V 1).imp (V 0 ≐ nil))).collect.aliasOf (fun M _ => M.prop)
    (by intro M v; rw [Test.collect_run]; rfl)

def proof (p : Test n) : Exp n :=
  ((V 0 ≐ nil).conj p.wk).collect.aliasOf (fun M v => M.proof (p.run M v))
    (by intro M v; rw [Test.collect_run]; rfl)

def eq (t u : Exp n) := proof (equal t u)

def all (a : Exp n) (p : Exp (n + 1)) := proof (.all ((V 0 ∈ₑ a.wk).imp (nil ∈ₑ p)))

def nonempty (a : Exp n) := proof (.ex (V 0 ∈ₑ a.wk))

def respects (d r f : Exp n) : Test n :=
  .all ((V 0 ∈ₑ d.wk).imp (.all ((V 0 ∈ₑ d.wk.wk).imp
    ((nil ∈ₑ r.wk.wk ⋆ V 1 ⋆ V 0).imp (f.wk.wk ⋆ V 1 ≐ f.wk.wk ⋆ V 0)))))

def related (d r x y : Exp n) : Test n :=
  .all ((respects d.wk r.wk (V 0)).imp (V 0 ⋆ x.wk ≐ V 0 ⋆ y.wk))

def classOf (d r x : Exp n) : Exp n :=
  ((V 0 ∈ₑ d.wk).conj (related d.wk r.wk x.wk (V 0))).collect.aliasOf
    (fun M v => M.Class (d.run M v) (r.run M v) (x.run M v))
    (by intro M v; rw [Test.collect_run]; rfl)

def quot (d r : Exp n) : Exp n :=
  (Test.ex ((V 0 ∈ₑ d.wk.wk).conj (classOf d.wk.wk r.wk.wk (V 0) ≐ V 1))).collect.aliasOf
    (fun M v => M.quot (d.run M v) (r.run M v))
    (by intro M v; rw [Test.collect_run]; rfl)

def lift (c f y : Exp n) := f ⋆ (c ⋆ y)

end Exp

namespace Model
variable (M : Model) {d r u f x y c : M.A}

theorem class_mem (d r x y : M.A) : M.e y (M.Class d r x) ↔
    M.e y d ∧ ∀ f, M.Respects d r f → M.app f x = M.app f y := by
  let p : Test 4 := (Exp.mem (.var 0) (.var 1)).conj
    (Exp.related (.var 1) (.var 2) (.var 3) (.var 0))
  have h := p.named M (push d (push r (push x Fin.elim0)))
  apply M.set_mem
  exact M.cuts h (a := d) fun _ i => i.1

theorem self (r : M.A) (h : M.e x d) : M.e x (M.Class d r x) :=
  (M.class_mem ..).mpr ⟨h,fun _ _ => rfl⟩

theorem sound (i : M.e x d) (j : M.e y d) (k : M.e M.nil (M.app (M.app r x) y)) :
    M.Class d r x = M.Class d r y := by
  apply M.zfc.ext
  intro a
  rw [M.class_mem,M.class_mem]
  exact and_congr Iff.rfl (forall_congr' fun f => imp_congr_right fun h =>
    by rw [h x i y j k])

theorem class_named (d r : M.A) : M.ok (Graph (M.Class d r)) :=
  (Exp.classOf (.var 1) (.var 2) (.var 0)).named M (push d (push r Fin.elim0))

theorem quot_mem (d r a : M.A) :
    M.e a (M.quot d r) ↔ ∃ x, M.e x d ∧ M.Class d r x = a :=
  M.set_mem (M.sets.maps (M.class_named d r) (fun _ _ _ p q => p.symm.trans q) d) a

theorem class_small (h : Cover M.e M.ok u) (i : M.e d u) (r x : M.A) :
    M.e (M.Class d r x) u :=
  h.down M.sets i fun _ j => ((M.class_mem ..).mp j).1

theorem quot_small (h : Cover M.e M.ok u) (i : M.e d u) (r : M.A) :
    M.e (M.quot d r) u := by
  obtain ⟨b,j,k⟩ := M.range_small h i (M.class_named d r) (fun x _ => M.class_small h i r x)
  exact h.down M.sets j fun y t => (k _).mpr ((M.quot_mem ..).mp t)

theorem lift_mk (h : Cover M.e M.ok u) (i : M.e d u) (a : M.Chooses u c)
    (j : M.e x d) (l : M.Respects d r f) :
    M.app f (M.app c (M.Class d r x)) = M.app f x :=
  (((M.class_mem ..).mp (a _ (M.class_small h i r x) ⟨_,M.self r j⟩)).2 f l).symm

end Model

end Hstar.Observation.Completion.Projection.CIC
