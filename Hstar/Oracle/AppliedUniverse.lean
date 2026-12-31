module

public import Hstar.Oracle.UniverseIteration
public import Hstar.Oracle.AppliedStages
public import Hstar.Oracle.CompactSelection
import Hstar.Oracle.AppliedAcceleration
public import Hstar.Oracle.UniverseSource
import Hstar.Oracle.AppliedStageModel

/-! # Add one arbitrary set sentence to the callable theory

The same membership program supplies the set axioms, the extra
sentence and induction on recursive programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Stronger
open Hstar.Membership Hstar.Membership.Hierarchy
open Work (Proves Certified)
open Indexed (Rule single)
universe u
variable {p q : Sentence} {A : Type} {o : Ops A}

def accepts (q : Sentence) : Form 1 :=
  (conditions laws).meet (compile (Rule.ofFormula q))

def premise (q : Sentence) : Form 0 := ((accepts q).meet Recursion.stages.ex).ex

def conclusion (q p : Sentence) : Form 0 :=
  (premise q).meet (.all ((accepts q).imp (compile (Rule.ofFormula p))))

def theory (b : Bool) (q : Sentence) := Presents.full b (premise q)
def goal (b : Bool) (q p : Sentence) := Proves (theory b q) (Key.query (conclusion q p))

theorem accepts_iff (o : Ops A) (z : A) (q : Sentence) :
    (accepts q).holds o (single z) ↔ Witness o z ∧ holds (edge o z) q :=
  and_congr (conditions_iff ..) ((compile_closed ..).trans (Rule.ofFormula_iff ..))

theorem premise_iff (o : Ops A) (q : Sentence) :
    (premise q).true o ↔
      ∃ z, (Witness o z ∧ holds (edge o z) q) ∧ ∃ t, Stages o z t := by
  rw [premise,Form.true,Form.holds_ex]
  apply exists_congr
  intro z
  rw [Form.holds,Form.holds_ex]
  exact and_congr (accepts_iff ..) (exists_congr fun _ => Recursion.stages_iff ..)

theorem conclusion_iff (o : Ops A) (q p : Sentence) :
    (conclusion q p).true o ↔ (premise q).true o ∧
      ∀ z, Witness o z ∧ holds (edge o z) q → holds (edge o z) p := by
  rw [Form.true,conclusion,Form.holds,Form.holds]
  apply and_congr Iff.rfl
  exact forall_congr' fun z => (Form.holds_imp ..).trans
    (imp_congr (accepts_iff ..) ((compile_closed ..).trans (Rule.ofFormula_iff ..)))

theorem induction (q : Sentence) (o : Ops A) (i : (premise q).true o) : Indexed.Induction o := by
  obtain ⟨_,⟨m,_⟩,_,k⟩ := (premise_iff o _).mp i
  exact k.induction m

theorem conservative (b : Bool) (q : Sentence) : Work.Signed.Conservative (theory b q)
    (Detector.shortcuts ++ Work.Support.signs) := Presents.accelerates b (induction q)

theorem translate (b : Bool) (d : Derivation q p) : goal b q p := by
  have r := Presents.supports b (induction q)
  have a : Work.assume (Key.query (premise q)) ∈ theory b q :=
    List.mem_append_right _ (.head _)
  have j := (Key.derive_iff r.core _).mp (.fire a (fun _ => .k) (fun _ k => nomatch k))
  apply (Key.derive_iff r.core _).mpr
  apply derive r.core j
  intro A _ o k
  exact (conclusion_iff ..).mpr ⟨k,fun _ h => d.valid h.1.universeOf.zfc h.2⟩

theorem collapse (b : Bool) (d : Derivation q p) (k : Derivation q (.neg p)) (x y : Term) :
    Proves (theory b q) (.eq x y) := by
  have r := Presents.supports b (induction q)
  apply exportEq r.core ((Key.derive_iff r.core _).mp (translate b d))
  intro A _ o h
  obtain ⟨g,u⟩ := (conclusion_iff ..).mp h
  obtain ⟨z,w,_⟩ := (premise_iff ..).mp g
  exact (k.valid w.1.universeOf.zfc w.2 (u z w)).elim

theorem sound (h : holds Hierarchy.relation.{u} q) (b : Bool) : Certified (theory b q) := by
  obtain ⟨z,m,a,k⟩ := intended.{u}
  exact Presents.full_ok ((premise_iff ..).mpr
    ⟨z,⟨m,(k q).mpr ((ground q).mpr h)⟩,Recursion.realize m a⟩) b

theorem transfer (h : holds Hierarchy.relation.{u} q) (b : Bool) (p : Sentence) :
    (Derivation q p → goal b q p) ∧ (goal b q p → holds Hierarchy.relation.{u} p) := by
  refine ⟨translate b,fun j => ?_⟩
  obtain ⟨z,m,_,k⟩ := intended.{u}
  have l := (conclusion_iff ..).mp ((Key.valid _).mp (j.sound (sound h b)))
  exact (ground p).mp ((k p).mp (l.2 z ⟨m,(k q).mpr ((ground q).mpr h)⟩))

theorem three (b : Bool) (p : Sentence) :
    (Derivation (tower 3) p → goal b (tower 3) p) ∧
    (goal b (tower 3) p → holds Hierarchy.relation.{3} p) :=
  transfer three_model b p

end Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Stronger
