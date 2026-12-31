module

public import Hstar.Oracle.DependentProgram

/-! # Equality of families and substitution under a binder -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc

variable {g a c h : Ty} {v w z : Term}
open Formation (r t pairE)

theorem eq_at (g a c : Ty) : (equivalence g a c).true o ↔
    ∀ e, Rel o g e e → ∀ x y, At o a e x y ↔ At o c e x y := by
  simp only [equivalence,Form.true,Form.holds,Form.holds_imp,Form.holds_iff,r,t,
    Ty.check_at,pairE,Exp.run]
  exact ⟨fun i e k x y => i y x e k,fun i y x e k => i e k x y⟩

variable (d : Restriction.Base b s)
include d

theorem translates (j : Judgment) : Read s j ↔ Proves s (target j) := by
  have k := d.collection.base
  have l := d.collection.wires
  cases j with
  | context => exact Family.context_iff k l _
  | forms => exact well_iff k l ..
  | states => exact stable_iff k l ..
  | conv =>
    exact ⟨fun i => by_models k l fun m => (eq_at ..).mpr (i m),
      fun i _ _ _ m => (eq_at ..).mp (m.proof i)⟩
  | maps | eq | proves => exact Iff.rfl

theorem cast (i : Family.Context s g) (k : Related s g a v w) (q : Equivalent s g a c) :
    Related s g c v w := by
  have j := related_iff (g := g) (a := a) (t := v) (u := w)
    d.collection.base d.collection.wires
  apply (related_iff d.collection.base d.collection.wires).mpr
  intro A _ o m e f l
  exact (q m e ((i m).left l) ..).mp (j.mp k m _ _ l)

theorem decode (k : Related s g Observer.codes v w) :
    Equivalent s g (Observer.el v) (Observer.el w) := by
  intro A _ o m e i x y
  have j := (related_iff d.collection.base d.collection.wires).mp k m _ _ i
  rw [Observer.el_iff d m,Observer.el_iff d m,((Observer.has_codes d m ..).mp j).1]

theorem codes_pull (g : Ty) (v : Term) :
    Equivalent s g (reindex Observer.codes v) Observer.codes := by
  intro A _ o m e _ x y
  rw [reindex_at m d.collection.base,Observer.has_codes d m,Observer.has_codes d m]

theorem el_pull (g : Ty) (v w : Term) :
    Equivalent s g (reindex (Observer.el v) w) (Observer.el (v ◆ w)) := by
  intro A _ o m e _ x y
  rw [reindex_at m d.collection.base,Observer.el_iff d m,Observer.el_iff d m,m.dot]

def under (v : Term) := push first (v ◆ second)

theorem lift (a : Ty) (i : Sub s g h v v) :
    Sub s (Family.extend g (reindex a v)) (Family.extend h a) (under v) (under v) := by
  have k := d.collection.base
  have j := d.collection.wires
  apply (sub_iff k j).mpr
  intro A _ o m e f p
  rw [under,m.push_at,m.push_at,m.dot,m.dot,extended m k]
  have z := (extend_iff m k ..).mp p
  exact ⟨(sub_iff k j).mp i m _ _ z.1,(reindex_at m k ..).mp z.2⟩

theorem pi_pull (g a c : Ty) (v : Term) : Equivalent s g (reindex (pi a c) v)
    (pi (reindex a v) (reindex c (under v))) := by
  intro A _ o m e _ x y
  have k := d.collection.base
  simp only [reindex_at m k,pi_at m k,under,m.push_at,m.dot,m.couple_first k,m.couple_second k]

theorem sigma_pull (g a c : Ty) (v : Term) : Equivalent s g (reindex (sigma a c) v)
    (sigma (reindex a v) (reindex c (under v))) := by
  intro A _ o m e _ x y
  have k := d.collection.base
  simp only [reindex_at m k,sigma_at m k,under,m.push_at,m.dot,m.couple_first k,m.couple_second k]

theorem compose (i : Sub s g h v v) (k : Sub s h a w w) : Sub s g a (w ◆ v) (w ◆ v) := by
  apply (sub_iff d.collection.base d.collection.wires).mpr
  intro A _ o m e f z
  rw [m.dot,m.dot]
  exact (sub_iff d.collection.base d.collection.wires).mp k m _ _
    ((sub_iff d.collection.base d.collection.wires).mp i m _ _ z)

theorem ident (g : Ty) : Sub s g g I I := by
  apply (sub_iff d.collection.base d.collection.wires).mpr
  intro A _ o m e f z
  rwa [m.identity,m.identity]

theorem star (g : Ty) : Typed s g one (K ▹ I) := by
  apply (related_iff d.collection.base d.collection.wires).mpr
  intro A _ o m e f _
  rw [one_iff m d.collection.base,m.const,m.const]
  exact ⟨rfl,rfl⟩

theorem pull (i : Stable s h a) (k : Sub s g h v v) : Stable s g (a.pull v) := by
  intro A _ o m e f l j
  exact i m ((sub_iff d.collection.base d.collection.wires).mp k m _ _ l) j

theorem specialize (i : Stable s (Family.extend g a) c)
    (p : Valid s g (all a c)) (k : Typed s g a v) : Valid s g (c.pull (graph v)) := by
  have j := d.collection.base
  have l := d.collection.wires
  apply (valid_iff j l).mpr
  intro A _ o m e r
  exact (valid_iff j l).mp ((forall_iff j l i).mp p) m _ ((sub_iff j l).mp
    (Related.graph j l k) m _ _ r)

theorem select (i : Typed s g a v) (w : Term) : Related s g a (first ◆ push v w) v := by
  have k := d.collection.base
  apply (related_iff k d.collection.wires).mpr
  intro A _ o m e f l
  rw [m.dot,m.push_at,m.couple_first k]
  exact (related_iff k d.collection.wires).mp i m e f l

theorem next (i : Typed s g a v) (w : Term) : Related s g a (second ◆ push w v) v := by
  have k := d.collection.base
  apply (related_iff k d.collection.wires).mpr
  intro A _ o m e f l
  rw [m.dot,m.push_at,m.couple_second k]
  exact (related_iff k d.collection.wires).mp i m e f l

def arr (a c : Ty) := pi a (reindex c second)

theorem arr_pull (g a c : Ty) (v : Term) :
    Equivalent s g (reindex (arr a c) v) (arr (reindex a v) (reindex c v)) := by
  intro A _ o m e _ x y
  have k := d.collection.base
  simp only [arr,reindex_at m k,pi_at m k,m.couple_second k]

theorem arr_conv {l : Ty} (a : Ty) (i : Equivalent s g c l) :
    Equivalent s g (arr a c) (arr a l) := by
  intro A _ o m e r x y
  have k := d.collection.base
  simp only [arr,pi_at m k,reindex_at m k,m.couple_second k,i m e r]

theorem cancel (g c : Ty) (v : Term) : Equivalent s g (inst (reindex c second) v) c := by
  intro A _ o m e _ x y
  have k := d.collection.base
  rw [inst_at m k,reindex_at m k,m.couple_second k]

end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
