module

public import Hstar.Oracle.SectionProgram
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.SectionInverse

/-! # Order of dependent product constructors -/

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
variable (d : Base b s) (m : Interprets o s) {w v : A}
include d m

theorem restrict (i : Below o (u r) (u t)) (e : u r •ₐ lo = u t •ₐ lo)
    (a : Canonical o t h f) : Canonical o r h f := by
  have c := d.model m
  have j := d.collection.interpret m
  have b := Four.recover m d.equations
  refine ⟨c.antisymm (by have z := c.ap i f; rwa [a.1] at z) (c.rise ..),?_⟩
  intro y k
  have l : u t •ₐ lo •ₐ y = lo := by rw [← e,c.apply k,j.obs.bot_app]
  have z := a.2 _ (Four.active j b l)
  have q := Four.eval j b t f y
  rw [a.1,l,j.obs.zero,j.obs.bot_join] at q
  rw [← q] at z
  have v := c.ap (c.rise t idA) y
  rw [m.point,m.identity] at v
  exact fun g => c.trans (c.ap (c.ap (c.argument h v) g) _) (z g)

theorem order (i : Builds o r w) (j : Builds o t v) :
    Below o w v ↔ Below o (u r) (u t) ∧ u r •ₐ lo = u t •ₐ lo := by
  have c := d.model m
  constructor
  · intro l
    have k := c.ap (c.ap l lo) idA
    rw [domain d m i,domain d m j] at k
    refine ⟨k,c.antisymm (c.ap k _) ?_⟩
    have z := c.ap (c.ap (c.ap l (zero o)) lo) (u t •ₐ lo)
    rw [((inverse d m j) _).1.mpr (c.idem _)] at z
    exact ((inverse d m i) _).1.mp (c.bottom_eq z)
  rintro ⟨l,e⟩
  apply c.lift; intro g
  have z : Below o (w •ₐ g) (u (v •ₐ g)) := by
    apply c.included.mpr; intro f k
    exact ((i g).2 _).mpr (restrict d m l e (((j g).2 _).mp k))
  rwa [(j g).1] at z

theorem no_uniform : ¬ ∃ k, ∀ r, Builds o r (k •ₐ r) := by
  rintro ⟨k,j⟩
  have a := d.model m
  have h := d.collection.interpret m
  have e := ((order d m (j lo) (j hi)).mp (a.argument k (a.bottom _))).2
  have z : At o lo lo := by
    intro g; rw [h.obs.bot_app,h.obs.bot_app]; exact a.bottom _
  have l := a.apply z lo
  rw [e] at l
  have v := a.ap (a.ap (a.up hi) lo) lo
  rw [l,h.obs.top_app,h.obs.top_app,h.obs.bot_app] at v
  exact h.distinct (a.bottom_eq v).symm

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
