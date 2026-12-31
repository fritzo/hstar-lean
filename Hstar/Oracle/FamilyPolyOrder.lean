module

public import Hstar.Oracle.FamilyPolymorphism
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Every polymorphic endomorphism is decreasing on its domain -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
namespace Observer
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "L" => (Term.c ▹ Term.b)
local notation "E" => (Term.c ▹ Term.identity)
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
variable {r t v w : Term} {g a c : Ty} {x y z : A}

variable (d : Restriction.Base b s)
include d

theorem min_at (m : Interprets o s) {r x : A}
    (c : u r = r) (i : Restriction.At o r x) :
    Restriction.At o r (r •ₐ o.const I •ₐ o.const BOT) ∧
      Below o (r •ₐ o.const I •ₐ o.const BOT) x := by
  have h := d.model m
  have a := d.collection.interpret m
  have k := h.apply i
  rw [c] at k
  have j := h.argument (r •ₐ o.const BOT) (h.bottom x)
  rw [k,a.obs.bot_app] at j
  have v := h.argument (r •ₐ o.const I) (h.bottom x)
  rw [k,m.point,m.identity] at v
  refine ⟨?_,v⟩
  have p := Restriction.Four.active a (Restriction.Four.recover m d.equations)
    (f := r) (x := o.const BOT) (by rw [c]; exact h.bottom_eq j)
  rwa [c] at p

def Endo (o : Ops A) (f : A) := ∀ r, o.post U r = r → ∀ x, Restriction.At o r x →
    Restriction.At o r (o.ap (o.ap f r) x)

theorem decrease (m : Interprets o s) {r f x : A} (l : Endo o f)
    (i : Restriction.At o r x) : Below o (f •ₐ r •ₐ x) x := by
  have h := d.model m
  have a := d.collection.interpret m
  obtain ⟨p,n⟩ := a.principal x
  let q := Restriction.guard o x p
  have j : Below o r (u q) := h.trans (Restriction.Four.limit a i n) (h.up _)
  have b : Restriction.At o (u q) x := by
    apply h.at_iff.mpr
    intro g
    dsimp only [q]
    rw [Restriction.Four.guard_at a,(n _).1.mpr (h.idem _),a.obs.bot_join]
    exact h.idem _
  have k := (h.at_iff.mp (l _ (h.idempotent _) _ b)) (o.const BOT)
  dsimp only [q] at k
  rw [Restriction.Four.guard_at a,a.obs.bot_app,a.obs.join_bot,a.obs.bot_app] at k
  have z := (n _).1.mp (h.bottom_eq k)
  exact h.trans (h.ap (h.argument f j) _) z

theorem poly_at (m : Interprets o s) (e f h : A) : At o poly e f h ↔
    ∀ r, u r = r → ∀ x, Restriction.At o r x →
      f •ₐ r •ₐ x = h •ₐ r •ₐ x ∧ Restriction.At o r (f •ₐ r •ₐ x) := by
  have k := d.collection.base
  simp only [poly,pi_at m k,has_codes d m,el_iff d m,m.couple_first k,m.dot,
    m.couple_second k,and_imp]
  constructor
  · exact fun p r c x i => p _ _ rfl c _ _ rfl i
  rintro p r _ rfl c x _ rfl i
  exact p _ c _ i

theorem endo_iff (t : Term) :
    Typed s Ty.any poly (K ▹ t) ↔
      ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Endo o (o.const t) := by
  have k := d.collection.base
  rw [Typed,related_iff k d.collection.wires]
  constructor
  · intro i A _ o m r l x j
    have p := i m (o.const I) (o.const I) (Ty.universal m k _)
    rw [m.const,poly_at d m] at p
    exact (p r l x j).2
  intro i A _ o m e f _
  rw [m.const,m.const,poly_at d m]
  exact fun r l x j => ⟨rfl,i m r l x j⟩

def minimum := K ◆ (E ▹ BOT) ◆ (E ▹ I)

theorem minimum_at (m : Interprets o s) (r x : A) : o.post minimum r •ₐ x =
    r •ₐ o.const I •ₐ o.const BOT := by
  have k := d.collection.base
  rw [minimum,m.dot,m.konst k,m.dot,m.post,m.ap,m.point,m.eval_at k,m.post,m.ap,m.point,
    m.eval_at k]

theorem poly_minimum : Typed s Ty.any poly (K ▹ minimum) := by
  apply (endo_iff d _).mpr
  intro A _ o m r l x j
  rw [m.point,minimum_at d m]
  exact (min_at d m l j).1

end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
