module

public import Hstar.Oracle.AppliedTheory
public import Hstar.Oracle.StageInduction

/-! # Name the changes of an arbitrary observation as one set

The stage operator is shared across all recursions and all observations.
The witness for failure is an ordinary set of vertices.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

open Indexed (unchanged valueAt Induction)
local notation "Y" => Term.leastFixedPoint

structure Stages (o : Ops A) (z t : A) : Prop where
  limit : ∀ f r, (∀ x : Data o z, unchanged o r (valueAt o t f x.val)) →
    unchanged o r (o.post Y f)
  step : ∀ f r (x : Data o z), (∀ y : Data o z, edge o z y x →
    unchanged o r (o.ap f (valueAt o t f y.val))) → unchanged o r (valueAt o t f x.val)
  named : ∀ f r, ∃ a : Data o z, ∀ x : Data o z,
    edge o z x a ↔ ¬ unchanged o r (valueAt o t f x.val)

theorem Stages.induction {o : Ops A} {z t : A} (k : Stages o z t) (h : Witness o z) :
    Induction o := by
  intro f r j
  apply k.limit
  intro x
  by_contra i
  obtain ⟨a,l⟩ := k.named f r
  obtain ⟨y,p,m⟩ := h.universeOf.foundation a ⟨x,(l _).mpr i⟩
  apply (l _).mp p
  apply k.step
  intro u g
  exact j _ (Classical.byContradiction fun d => m u ((l u).mpr d) g)

namespace Recursion
local notation "v" i => Exp.var i
def check (r : Fin n) (x : Exp n) : Form n := .eq (.ap (v r) x) (.ap (v r) (.lit BOT))
def run (t f x : Fin n) : Exp n := .ap (.ap (v t) (v x)) (v f)
def mem (z i j : Fin n) : Form n := test (.post first (v z)) (v j) (v i)

/-- The first four slots are observer, recursion, stages and universe. -/
def total : Form 4 := .imp
  (.all (.imp (guard (v 4) (v 0)) (check 1 (run 3 2 0))))
  (check 0 (.post Y (v 1)))

def prior : Form 6 := .imp (guard (v 5) (v 0))
  (.imp (mem 5 0 1) (check 2 (.ap (v 3) (run 4 3 0))))

def step : Form 4 := .all (.imp (guard (v 4) (v 0)) (.imp (.all prior) (check 1 (run 3 2 0))))

def name : Form 4 := .ex (.meet (guard (v 4) (v 0))
  (.all (.imp (guard (v 5) (v 0)) (.iff (mem 5 0 1) (.neg (check 2 (run 4 3 0)))))))

def stages : Form 2 := .all (.all (.meet total (.meet step name)))
def premise := ((conditions laws).meet stages.ex).ex

variable (o : Ops A) (z t f r : A)

def args (z t f r : A) : Fin 4 → A := Fin.cases r (Fin.cases f (Fin.cases t (single z)))

theorem total_iff : total.holds o (args z t f r) ↔
    ((∀ x : Data o z, unchanged o r (valueAt o t f x.val)) → unchanged o r (o.post Y f)) := by
  simp only [total,Form.holds_imp,Form.holds,Subtype.forall]
  rfl

theorem step_iff : step.holds o (args z t f r) ↔
    ∀ x : Data o z, (∀ y : Data o z, edge o z y x →
      unchanged o r (o.ap f (valueAt o t f y.val))) → unchanged o r (valueAt o t f x.val) := by
  simp only [step,prior,Form.holds_imp,Form.holds,Subtype.forall]
  rfl

theorem name_iff : name.holds o (args z t f r) ↔
    ∃ a : Data o z, ∀ x : Data o z, edge o z x a ↔ ¬ unchanged o r (valueAt o t f x.val) := by
  simp only [name,Form.holds_ex,Form.holds_iff,Form.holds_imp,Form.holds,
    Subtype.forall,Subtype.exists]
  exact ⟨fun ⟨a,i,k⟩ => ⟨a,i,k⟩,fun ⟨a,i,k⟩ => ⟨a,i,k⟩⟩

theorem stages_iff : stages.holds o (Fin.cases t (single z)) ↔ Stages o z t := by
  constructor
  · intro k
    exact ⟨fun f r => (total_iff ..).mp (k f r).1,fun f r => (step_iff ..).mp (k f r).2.1,
      fun f r => (name_iff ..).mp (k f r).2.2⟩
  intro h f r
  exact ⟨(total_iff ..).mpr (h.limit f r),(step_iff ..).mpr (h.step f r),
    (name_iff ..).mpr (h.named f r)⟩

theorem iff : premise.true o ↔ ∃ z, Witness o z ∧ ∃ t, Stages o z t := by
  rw [premise,Form.true,Form.holds_ex]
  apply exists_congr
  intro z
  rw [Form.holds,Form.holds_ex]
  exact and_congr (conditions_iff ..) (exists_congr fun _ => stages_iff ..)

theorem induction (h : premise.true o) : Induction o := by
  obtain ⟨_,m,_,k⟩ := (iff o).mp h
  exact k.induction m

end Recursion
end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
