module

public import Hstar.Oracle.SectionProgram
import Hstar.Oracle.FamilyObserverPi
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Recovering the domain and its dual by two constant-family queries -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local notation "lo" => o.const BOT
local notation "hi" => o.const Term.top
variable {p : A}
local notation "S" => Term.s
local notation "L" => (Term.c ▹ Term.b)
namespace Sections
variable (d : Base b s) (m : Interprets o s) {w : A}
include d m

theorem free : SectionAt o r lo f := by
  have a := d.model m
  have j := d.collection.interpret m
  intro x _ g
  simp only [j.obs.bot_app]
  exact a.bottom _

theorem domain (i : Builds o r w) : w •ₐ lo •ₐ idA = u r := by
  have a := d.model m
  have b := i lo
  have e (f : A) : At o (w •ₐ lo) (u r •ₐ f) :=
    (intro_iff d m i).mpr (free d m)
  apply a.antisymm
  · apply a.lift; intro f
    have k := a.argument (w •ₐ lo •ₐ idA) (a.rise r f)
    have p := a.apply (e f) idA
    rw [b.1,m.point,m.identity] at p
    rwa [p] at k
  have k : Below o (u r) (u (w •ₐ lo) •ₐ idA) := by
    apply (a.law ..).mpr
    intro f h
    rw [((b.2 f).mp h).1,m.point,m.identity]
    exact a.idem _
  rwa [b.1] at k

def zero (o : Ops A) := o.post K (o.post K (o.const I))

theorem pinned : SectionAt o r (zero o) f ↔ ∀ x, At o r x → f •ₐ x = lo := by
  have a := d.model m
  have j := d.collection.interpret m
  constructor
  · intro h x k
    have i := h x k lo
    rw [zero,m.konst j.base,m.konst j.base,m.point,m.identity,j.obs.bot_app] at i
    exact a.bottom_eq i
  intro h x k g
  rw [zero,m.konst j.base,m.konst j.base,m.point,m.identity,h _ k]
  exact a.bottom _

theorem singleton (i : Builds o r w) :
    At o (w •ₐ zero o) f ↔ f = u r •ₐ lo := by
  have a := d.model m
  have j := d.collection.interpret m
  rw [(i _).2,Canonical,pinned d m]
  constructor
  · rintro ⟨h,k⟩
    exact h.symm.trans ((Family.Observer.same a ..).mpr fun x l => by rw [k x l,j.obs.bot_app])
  intro h; rw [h]
  exact ⟨a.stable ..,fun x k => by rw [a.apply k,j.obs.bot_app]⟩

theorem inverse (i : Builds o r w) :
    Collection.Name o (u r •ₐ lo) (w •ₐ zero o •ₐ lo) := by
  have a := d.model m
  have j := d.collection.interpret m
  have e := Four.recover m d.equations
  have b := (i (zero o)).1
  have l := a.apply ((singleton d m i).mpr rfl) lo
  rw [b,j.obs.bot_app] at l
  intro y
  have q : w •ₐ zero o •ₐ lo •ₐ y = lo ↔ Below o y (u r •ₐ lo) := by
    constructor
    · intro h
      rw [← b] at h
      have k := (singleton d m i).mp (Four.active j e h)
      have v := a.ap (a.rise (w •ₐ zero o) idA) y
      rwa [m.point,m.identity,k] at v
    exact fun h => a.bottom_eq (by have k := a.argument (w •ₐ zero o •ₐ lo) h; rwa [l] at k)
  refine ⟨q,fun h l => j.distinct ((q.mpr l).symm.trans h),fun h => ?_⟩
  have k := Four.eval j e (w •ₐ zero o) lo y
  rw [b,j.obs.bot_app,j.obs.join_bot] at k
  exact k.trans ((j.signs _).mpr (mt q.mp h))

theorem injective (i : Builds o r w) (j : Builds o t w) : u r = u t :=
  (domain d m i).symm.trans (domain d m j)

theorem rebuild (i : Builds o r w) :
    assemble o r (w •ₐ zero o •ₐ lo) = w :=
  unique d m (builds d m (inverse d m i)) i

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
