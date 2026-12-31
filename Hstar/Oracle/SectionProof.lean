module

public import Hstar.Oracle.FamilyPolyCode
public import Hstar.Oracle.SectionProgram
import Hstar.Oracle.SectionOrder
import Hstar.Oracle.SectionUniform
import Hstar.Oracle.SparseDensity

/-! # Internal proof of dependent product formation and the uniformity criterion -/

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

open Family.Observer.Normal (mem mem_iff)
local infixl:70 " •ₑ " => Exp.ap

def sectionForm (r t f : Exp n) : Form n :=
  .all (.imp (mem (r.rename Fin.succ) (.var 0))
    (mem (t.rename Fin.succ •ₑ .var 0) (f.rename Fin.succ •ₑ .var 0)))

def canon (r t f : Exp n) : Form n := .meet (.eq (.post U r •ₑ f) f) (sectionForm r t f)

def graph (r w : Exp n) : Form n :=
  let z := w.rename Fin.succ •ₑ .var 0
  .all (.meet (.eq (.post U z) z) (.all
    (.iff (mem (z.rename Fin.succ) (.var 0))
      (canon (r.rename (fun i => i.succ.succ)) (.var 1) (.var 0)))))

def formation : Form 0 := .all (.ex (.meet (graph (.var 1) (.var 0))
  (.all (.imp (graph (.var 2) (.var 0)) (.eq (.var 0) (.var 1))))))

def uniform : Form 0 :=
  .all (.iff (.ex (.all (graph (.var 2 •ₑ .var 0) (.var 1 •ₑ .var 0))))
    (.all (.eq (.post U (.var 1 •ₑ .var 0) •ₑ .lit BOT)
      (.post U (.var 1 •ₑ .lit BOT) •ₑ .lit BOT))))

def nonuniform : Form 0 := .neg (.ex (.all (graph (.var 0) (.var 1 •ₑ .var 0))))

variable (d : Base b s) (m : Interprets o s)
include d m

theorem graph_at (r w : Exp n) (v : Fin n → A) :
    (graph r w).holds o v ↔ Builds o (r.run o v) (w.run o v) := by
  simp only [graph,canon,sectionForm,Form.holds,Form.holds_imp,Form.holds_iff,mem_iff d m,
    Exp.run,Exp.run_rename]
  rfl

theorem density (t : Finset A) (w : Finset (A × A))
    (k : ∀ z ∈ w, z.1 ∈ t ∧ Builds o z.1 z.2) (h : 50 < t.card) :
    50 * w.card < t.card * t.card :=
  Dependent.Sparse.two_percent (Dependent.Sparse.sparse t w (fun z i => (k z i).1)
    (fun i j => unique d m (k _ i).2 (k _ j).2)) h

omit m

theorem proof : Proves s (claim formation) := by
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  simp only [Form.true,formation,Form.holds,Form.holds_ex,Form.holds_imp,graph_at d m,Exp.run]
  intro r
  obtain ⟨w,i⟩ := exists_builder d m r
  exact ⟨w,i,fun _ j => unique d m j i⟩

theorem criterion : Proves s (claim uniform) := by
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  simp only [Form.true,uniform,Form.holds,Form.holds_iff,Form.holds_ex,graph_at d m,Exp.run]
  exact fun _ => uniform_iff d m

theorem obstruction : Proves s (claim nonuniform) := by
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  simp only [Form.true,nonuniform,Form.holds,Form.holds_ex,graph_at d m,Exp.run]
  exact no_uniform d m

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
