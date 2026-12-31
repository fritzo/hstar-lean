module

public import Hstar.Oracle.RestrictionCap
import Hstar.Oracle.FamilyObserverPi
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Canonical dependent functions over arbitrary observer domains -/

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

def SectionAt (o : Ops A) (r t f : A) :=
  ∀ x, At o r x → At o (o.ap t x) (o.ap f x)

def Canonical (o : Ops A) (r t f : A) :=
  o.ap (o.post U r) f = f ∧ SectionAt o r t f

/-- Read the same column of each observer after substitution. -/
def column (o : Ops A) (t k : A) :=
  o.post S (o.ap (o.post S (product o (o.const U) t)) (o.post K k))

def check (o : Ops A) (r p t : A) :=
  cap o (product o p (column o t (o.const BOT))) (product o (o.post U r) (column o t (o.const I)))

variable (d : Base b s) (m : Interprets o s)
include d m

theorem read (t k f x : A) :
    column o t k •ₐ f •ₐ x = u (t •ₐ x) •ₐ k •ₐ (f •ₐ x) := by
  have h := d.collection.base
  rw [column,m.subs h,m.subs h,m.konst h,(d.model m).compose,m.point]

theorem member : At o r x ↔ u r •ₐ lo •ₐ x = lo ∧ Below o (u r •ₐ idA •ₐ x) x := by
  have a := d.model m
  have j := d.collection.interpret m
  constructor
  · intro i
    rw [a.apply i,a.apply i,j.obs.bot_app,m.point,m.identity]
    exact ⟨rfl,a.idem _⟩
  rintro ⟨k,l⟩
  have v := Four.active j (Four.recover m d.equations) k
  have w := a.ap (a.rise r idA) x
  rw [m.point,m.identity] at w
  rwa [a.antisymm l w] at v

theorem bounded (i : Collection.Name o (u r •ₐ lo) p) :
    (p ∘ₐ column o t lo) •ₐ f = lo ↔
      ∀ x, At o r x → u (t •ₐ x) •ₐ lo •ₐ (f •ₐ x) = lo := by
  have a := d.model m
  rw [a.compose,(i _).1,a.law]
  simp only [read d m,(d.collection.interpret m).obs.bot_app]
  exact ⟨fun k x j => a.bottom_eq (k x j),fun k x j => by rw [k x j]; exact a.idem _⟩

theorem extensive (r t f : A) :
    Below o (u r •ₐ f) ((u r ∘ₐ column o t idA) •ₐ f) := by
  have a := d.model m
  rw [a.compose,a.law]
  intro x i
  rw [a.apply i,read d m]
  have w := a.ap (a.rise (t •ₐ x) idA) (f •ₐ x)
  rwa [m.point,m.identity] at w

theorem by_section (i : SectionAt o r t f) :
    (u r ∘ₐ column o t idA) •ₐ f = u r •ₐ f := by
  have a := d.model m
  rw [a.compose,Family.Observer.same a]
  intro x k
  rw [read d m,a.apply (i x k),m.point,m.identity]

theorem check_at (i : Collection.Name o (u r •ₐ lo) p) :
    At o (check o r p t) f ↔ Canonical o r t f := by
  have a := d.model m
  rw [check,d.has_cap m,bounded d m i]
  constructor
  · rintro ⟨k,l⟩
    refine ⟨a.antisymm (a.trans (extensive d m ..) l) (a.rise ..),fun x j => ?_⟩
    have z := a.ap l x
    rw [a.compose,a.apply j,read d m] at z
    exact (member d m).mpr ⟨k x j,z⟩
  rintro ⟨e,k⟩
  rw [by_section d m k,e]
  exact ⟨fun x j => ((member d m).mp (k x j)).1,a.idem _⟩

theorem canonical : Canonical o r t (u r •ₐ f) ↔ SectionAt o r t f := by
  have a := d.model m
  exact ⟨fun i x j => by have k := i.2 x j; rwa [a.apply j] at k,
    fun i => ⟨a.stable ..,fun x j => by rw [a.apply j]; exact i x j⟩⟩

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
