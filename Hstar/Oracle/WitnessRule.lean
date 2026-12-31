module

public import Hstar.Oracle.WorkCover
public import Hstar.Oracle.WorkAvailable
import Hstar.Oracle.WitnessCut
import Hstar.Oracle.AuditPrograms

/-! # Turning a proved instance of an equation into the existential key -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Witness
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k

open Flat Sequent
open Delta (Program code)
open Formal (push first)
open Spell (atom deny)
local notation "D" => Sequent.basis Program

variable {s : Bundle} {x y a c w : Term}

structure Supports (s : Bundle) : Prop where
  beta : ∀ {u v}, code u = code v → Proves s (.eq u v)
  logic : Steps (Raw.relation (available s))

theorem reference {b : Bool} (h : core b ⊆ s) : Supports s :=
  ⟨equations h,(reads h).toSteps⟩

theorem Supports.seq_iff (h : Supports s) (u v : Term) :
    Proves s (seq u v) ↔ Raw.relation (available s) (code u) (code v) := by
  refine ⟨fun p => ⟨push u v,rfl,p⟩,?_⟩
  rintro ⟨z,e,t⟩
  exact .yes t (h.beta e)

theorem instance_eq (p : Term) (e : Proves s (.eq x y))
    (u : Proves s (seq p (atom x x))) : Proves s (seq p (atom x y)) := by
  exact .yes u (.ap (.refl _) (.ap (.refl _) (.ap (.refl _) e)))

theorem program (h : Supports s)
    (e : Proves s (.eq (a ◆ push w I) (c ◆ push w I))) :
    Proves s (Cover.hit (atom a c)) := by
  let p := atom a c
  let l := h.logic
  have k := l.test (code a) (code c)
  have base := (h.seq_iff (deny p) (atom (a ◆ push w I) (a ◆ push w I))).mpr
    (l.identity (l.form k) (code (a ◆ push w I)))
  have j := instance_eq _ e base
  have t := (h.seq_iff _ _).mp j
  have v : Raw.relation (available s) ((D).all (code p))
      ((D).dot (code p) ((D).push (code w) (D).i)) := by
    change Raw.relation _ _ ((D).dot ((D).atom (code a) (code c)) _)
    rw [(D).atom_dot]
    exact t
  have u : Proves s (seq (deny p) absurd) :=
    (h.seq_iff _ _).mpr (l.supply (code w) k v)
  exact .yes u (.symm (h.beta (Cover.expand p)))

def root (a c : Term) := Cover.hit (atom (a ◆ first) (c ◆ first))

theorem plug (a w : Term) :
    code ((a ◆ first) ◆ push (K ▹ w) I) = code (K ▹ (a ▹ w)) := by
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro x
  rw [Audit.compose,Audit.compose,Audit.pushed,Audit.fst_at,Audit.act,Audit.act]
  simp only [Algebra.k_apply,Audit.act]

theorem introduce (h : Supports s) (e : Proves s (.eq (a ▹ w) (c ▹ w))) :
    Proves s (root a c) := by
  apply program (w := K ▹ w) h
  exact .trans (h.beta (plug a w))
    (.trans (.ap (.refl _) e) (.symm (h.beta (plug c w))))

end Hstar.Observation.Completion.Reflection.Work.Witness
