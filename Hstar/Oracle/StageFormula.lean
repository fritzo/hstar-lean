module

public import Hstar.Oracle.StageInduction

/-! # Finite program assertion for membership stages -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership
namespace Clock
variable {A : Type} {n : Nat}
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => Term.bottom
local notation "v" i => Exp.var i

def mem (z i j : Fin n) : Form n := test (sets (build n) (v z)) (v j) (v i)
def holdsAt (r : Fin n) (x : Exp n) : Form n := .eq (.ap (v r) x) (.ap (v r) (.lit BOT))
def run (t f x : Fin n) : Exp n := .ap (.ap (v t) (v x)) (v f)

/-- The five arguments from the head are observer, recursion,
stage map, supporting set and model. -/
def total : Form 5 := .iff (holdsAt 0 (.post Y (v 1)))
  (.all (.imp (guard (v 5) (v 0)) (.imp (mem 5 0 4) (holdsAt 1 (run 3 2 0)))))

def prior : Form 7 :=
  .imp (guard (v 6) (v 0)) (.imp (mem 6 0 5) (.imp (mem 6 0 1)
    (holdsAt 2 (.ap (v 3) (run 4 3 0)))))

def step : Form 5 :=
  .all (.imp (guard (v 5) (v 0)) (.imp (mem 5 0 4)
    (.imp (.all prior) (holdsAt 1 (run 3 2 0)))))

def name : Form 5 :=
  .ex (.meet (guard (v 5) (v 0))
    (.all (.imp (guard (v 6) (v 0)) (.imp (mem 6 0 5)
      (.iff (test (stock (build _) (v 6) (v 1)) (v 0) (v 0))
        (.neg (holdsAt 2 (run 4 3 0))))))))

def stages : Form 3 := .all (.all (.meet total (.meet step name)))

def existsStages : Form 1 := .ex (.meet (guard (v 1) (v 0)) (.ex stages))

def premise := ((conditions laws).meet existsStages).ex

variable (o : Ops A) (z : A)
def env (a : Carrier o z) (t f r : A) : Fin 5 → A :=
  Fin.cases r (Fin.cases f (Fin.cases t (Fin.cases a.val (single z))))

theorem total_iff (a : Carrier o z) (t f r : A) :
    total.holds o (env o z a t f r) ↔
      (unchanged o r (o.post Y f) ↔ ∀ x : Carrier o z,
        edge o z x a → unchanged o r (valueAt o t f x.val)) := by
  simp only [total,Form.holds_iff,Form.holds,Form.holds_imp,Subtype.forall]
  rfl

theorem step_iff (a : Carrier o z) (t f r : A) :
    step.holds o (env o z a t f r) ↔
      ∀ x : Carrier o z, edge o z x a →
        (∀ y : Carrier o z, edge o z y a → edge o z y x →
          unchanged o r (o.ap f (valueAt o t f y.val))) →
        unchanged o r (valueAt o t f x.val) := by
  simp only [step,prior,Form.holds,Form.holds_imp,Subtype.forall]
  rfl

theorem name_iff (a : Carrier o z) (t f r : A) :
    name.holds o (env o z a t f r) ↔
      ∃ i : Carrier o z, ∀ x : Carrier o z, edge o z x a →
        (table o z i x x ↔ ¬unchanged o r (valueAt o t f x.val)) := by
  simp only [name,Form.holds_ex,Form.holds,Form.holds_imp,Form.holds_iff,
    Subtype.forall,Subtype.exists]
  exact ⟨fun ⟨i,j,k⟩ => ⟨i,j,k⟩,fun ⟨i,j,k⟩ => ⟨i,j,k⟩⟩

theorem stages_iff (a : Carrier o z) (t : A) :
    stages.holds o (Fin.cases t (Fin.cases a.val (single z))) ↔ Stages o z a t := by
  rw [stages,Form.holds]
  constructor
  · intro h
    have k (f r : A) := h f r
    refine ⟨fun f r => (total_iff o z a t f r).mp (k f r).1,
      fun f r => (step_iff o z a t f r).mp (k f r).2.1,
      fun f r => (name_iff o z a t f r).mp (k f r).2.2⟩
  intro s f r
  exact ⟨(total_iff o z a t f r).mpr (s.limit f r),
    (step_iff o z a t f r).mpr (s.step f r),(name_iff o z a t f r).mpr (s.named f r)⟩

theorem exists_iff : existsStages.holds o (single z) ↔
    ∃ (a : Carrier o z) (t : A), Stages o z a t := by
  simp only [existsStages,Form.holds_ex,Form.holds]
  constructor
  · rintro ⟨a,i,t,k⟩
    exact ⟨⟨a,i⟩,t,(stages_iff ..).mp k⟩
  rintro ⟨a,t,k⟩
  exact ⟨a.val,a.property,t,(stages_iff ..).mpr k⟩

theorem premise_iff : premise.true o ↔
    ∃ z, Witness o z ∧ ∃ (a : Carrier o z) (t : A), Stages o z a t := by
  rw [Form.true,premise,Form.holds_ex]
  exact exists_congr fun z => and_congr (conditions_iff o z laws) (exists_iff o z)

theorem induction (h : premise.true o) : Induction o := by
  obtain ⟨_,m,_,_,k⟩ := (premise_iff o).mp h
  exact k.induction m

end Clock
end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
