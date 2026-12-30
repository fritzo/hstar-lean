module

public import Hstar.Oracle.GuardedFormation
public import Hstar.Oracle.SequentSorts
import Hstar.Oracle.QueryTranslation

/-! # Translation of full second-order arithmetic using only local successor decoding
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Guarded
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "comp" => (Basis.dot B)
local notation "Q" => Cell U

namespace Iteration
open Power (Ctx Pred)
variable {r : Cell U → Cell U → Prop} {d : Cell U} {m : Machine U}
variable (c : Iteration r d m)
include c

theorem numeral {Γ : Ctx} (x : Power.Term Γ .num) :
    r (context d Γ) (d.pull (transNum B x)) := c.forms (datumTerm m.iter x)

theorem addNext {p : Q} (x : U) {y : U} (b : r p (d.pull y)) :
    r p (Cell.eq ((B).addT x ((B).succT y)) ((B).succT ((B).addT x y))) := by
  have h := Machine.foldNext c.toLogic c.reads I (comp K (B).inr) x b
  have e (u v) : (B).bin (comp K (B).inr) u v = (B).succT u := by
    rw [Basis.bin, (B).assoc, Frame.drop]
    rfl
  dsimp only at h
  rw [← m.iter.first,e] at h
  exact h

theorem mulNext {p : Q} (x : U) {y : U} (b : r p (d.pull y)) :
    r p (Cell.eq ((B).mulT x ((B).succT y)) ((B).addT ((B).mulT x y) x)) := by
  have h := Machine.foldNext c.toLogic c.reads (B).zeroT (B).add x b
  dsimp only [Basis.zeroT] at h
  rw [← m.iter.second] at h
  exact h

end Iteration

namespace Iteration
open Power (Ctx Pred)
variable {r : Cell U → Cell U → Prop} {m : Machine U}

/-- Translate directly so that every successor elimination retains
the formation certificate of the predecessor. -/
theorem full {s : Sorts U} (c : Iteration r s.data m)
    (collect : ∀ q, r (trivialQ U) (s.lang.collect q)) {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    r (s.env Γ) (s.lang.translate p) := by
  have numProof {Δ : Ctx} (x : Power.Term Δ .num) :
      r (s.env Δ) (s.data.pull (transNum B x)) :=
    c.trans (s.weaken c.toLogic Δ) (c.numeral x)
  induction a with
  | k =>
    simp only [Language.translate]
    exact c.introArrow (c.introArrow (c.trans (c.left _ _) (c.right _ _)))
  | dist =>
    simp only [Language.translate]
    apply c.introArrow
    apply c.introArrow
    apply c.introArrow
    exact c.useArrow (c.useArrow (c.trans (c.left _ _) (c.trans (c.left _ _) (c.right _ _)))
      (c.right _ _)) (c.useArrow (c.trans (c.left _ _) (c.right _ _)) (c.right _ _))
  | dne p =>
    simp only [Power.neg,Language.translate]
    apply c.introArrow
    let q := s.lang.translate p
    have e := (c.negate q.neg q).mpr (c.refl _)
    exact c.trans (c.right _ _) (c.trans ((c.negate _ _).mp (c.refl _))
      (c.trans (c.contra e) (c.stable _)))
  | pair =>
    simp only [Language.translate]
    exact c.introArrow (c.introArrow (c.pair (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | left =>
    simp only [Language.translate]
    exact c.introArrow (c.trans (c.right _ _) (c.left _ _))
  | right =>
    simp only [Language.translate]
    exact c.introArrow (c.trans (c.right _ _) (c.right _ _))
  | mp _ _ u v =>
    rw [Language.translate] at u
    exact c.useArrow u v
  | instN p x =>
    rw [Language.translate,Language.translate, Power.atTerm,
      s.lang.translate_sub (matchesSub_plugNum B x)]
    exact c.introArrow (c.specializeBound (c.right _ _) (c.trans (c.left _ _) (numProof x)))
  | instS p i =>
    rw [Language.translate,Language.translate,Power.atTerm,
      s.lang.translate_sub (matchesSub_plugSet B i)]
    apply c.introArrow
    apply c.specializeBound (c.right _ _)
    exact c.trans (c.left _ _) (s.lookup c.toCore i)
  | distAll =>
    simp only [Language.translate]
    exact c.introArrow (c.introArrow
      (c.distribute (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | vac t p =>
    rw [Language.translate,Language.translate,Power.wk,s.lang.translate_ren (matchesRen_wk B t)]
    exact c.introArrow (c.vacuous (c.right _ _) _)
  | generalize _ u =>
    simp only [Language.translate]
    exact c.generalizeBound u
  | eqRefl =>
    simp only [Language.translate]
    exact c.identity _ _
  | replace x y p =>
    simp only [Language.translate,Power.atTerm,s.lang.translate_sub (matchesSub_plugNum B x),
      s.lang.translate_sub (matchesSub_plugNum B y)]
    exact c.introArrow (c.introArrow
      (c.replaceIn (c.trans (c.left _ _) (c.right _ _)) (c.right _ _)))
  | disjoint x =>
    simp only [Power.neg,Language.translate,transNum]
    exact Machine.apart c.toLogic c.reads (numProof x)
  | injective x y =>
    simp only [Language.translate,transNum]
    exact Machine.cancel c.toLogic c.reads (numProof x) (numProof y)
  | addZ x =>
    have e := m.foldSeed I (comp K (B).inr) (transNum B x)
    rw [(B).left,← m.iter.first] at e
    simp only [Language.translate,transNum,Basis.addT,e]
    exact c.identity _ _
  | addS x y =>
    simp only [Language.translate,transNum]
    exact c.addNext (transNum B x) (numProof y)
  | mulZ x =>
    have e := m.foldSeed ((B).ap K (B).zero) (B).add (transNum B x)
    rw [← m.iter.second,(B).constant] at e
    simp only [Language.translate,transNum,Basis.mulT,e]
    exact c.identity _ _
  | mulS x y =>
    simp only [Language.translate,transNum]
    exact c.mulNext (transNum B x) (numProof y)
  | extra ax =>
    cases ax with
    | induct =>
      rw [s.lang.translate_induct,s.induct_eq]
      exact c.trans (c.truth _) (c.allQueries _)
    | collect =>
      rw [s.lang.translate_collect]
      exact c.trans (c.truth _) (collect _)

theorem sorted {s : Sorts U} (c : Logic r) (g : Growth r s.data) (a : Reads r s.data m)
    (i : s.Initial r) (w : ∀ q, Covers r (s.names q)) {Γ : Ctx} {p : Pred Γ}
    (u : Power.Deriv .full p) : r (s.env Γ) (s.lang.translate p) :=
  full (m := m) ⟨c,g,a,fun q => s.induction c g i (w q)⟩
    (fun q => (s.collect_iff c q).mpr (w q)) u

end Iteration

def unrestricted (d : Cell U) : Sorts U :=
  ⟨d,trivialQ U,(language d).membership⟩

theorem unrestricted_env (d : Cell U) (Γ : Power.Ctx) :
    (unrestricted d).env Γ = context d Γ := by
  induction Γ with
  | nil => rfl
  | cons t _ h => rw [Sorts.env,h]; cases t <;> rfl

namespace Rules
open Power (Ctx Pred)
variable {r : Cell U → Cell U → Prop} {d : Cell U} {m : Machine U}
variable (c : Rules r d m)
include c

theorem numeral {Γ : Ctx} (x : Power.Term Γ .num) :
    r (context d Γ) (d.pull (transNum B x)) := c.iteration.numeral x

theorem addNext {p : Q} (x : U) {y : U} (b : r p (d.pull y)) :
    r p (Cell.eq ((B).addT x ((B).succT y)) ((B).succT ((B).addT x y))) :=
  c.iteration.addNext x b

theorem mulNext {p : Q} (x : U) {y : U} (b : r p (d.pull y)) :
    r p (Cell.eq ((B).mulT x ((B).succT y)) ((B).addT ((B).mulT x y) x)) :=
  c.iteration.mulNext x b

theorem full {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    r (context d Γ) ((language d).translate p) := by
  rw [← unrestricted_env]
  exact Iteration.full (s := unrestricted d) c.iteration
    (fun q => (c.collect_iff _ _).mpr (c.collect q)) a

end Rules

end Hstar.Observation.Completion.Reflection.Sequent.Guarded
