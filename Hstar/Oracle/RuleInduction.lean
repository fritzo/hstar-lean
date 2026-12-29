module

public import Hstar.Oracle.ReflectedInduction
public import Hstar.Oracle.ModalOrder
import Hstar.Oracle.ModalExamples
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Countably many alternative rules by one comparison

Use two graphs with a shared rule index. One lists premises, the other
lists conclusions. The existential choice of a rule lives in the
adjunction for the conclusion graph. No new program operation is needed.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Reflection
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

variable {M : Completion → Prop} {a b : Completion} {A B : ℕ → ℕ → Prop}

/-- Forward relational image of a set of rules. -/
def imageOf (B : ℕ → ℕ → Prop) : Set ℕ →o Set ℕ :=
  ⟨fun X => {j | ∃ i, i ∈ X ∧ B i j}, by
    rintro _ _ h _ ⟨i,hi,e⟩
    exact ⟨i,h hi,e⟩⟩

theorem Box.adjunction (hb : Box b B) : GaloisConnection (imageOf B) (operator b) := by
  intro X Y
  constructor
  · intro h i hi
    exact (hb _ _).mpr fun j e => h ⟨i,hi,e⟩
  rintro h j ⟨i,hi,e⟩
  exact (hb _ _).mp (h hi) j e

/-- A rule fires when all its premises hold. Any firing rule suffices. -/
def infer (a : Completion) (B : ℕ → ℕ → Prop) := (imageOf B).comp (operator a)

theorem Box.infer_at (ha : Box a A) (B : ℕ → ℕ → Prop) (X : Set ℕ) (j : ℕ) :
    j ∈ infer a B X ↔ ∃ i, B i j ∧ ∀ k, A i k → k ∈ X := by
  change (∃ i, i ∈ operator a X ∧ B i j) ↔ _
  exact exists_congr fun i => and_comm.trans (and_congr_right fun _ => ha X i)

theorem Box.closed (hb : Box b B) (a : Completion) (X : Set ℕ) :
    X ∈ solutions (step b) (step a) ↔ infer a B X ⊆ X := by
  change app (step b) (reprSet X) ≤ app (step a) (reprSet X) ↔ _
  rw [step_at, step_at, extent_repr, repr_order]
  exact (hb.adjunction _ _).symm

theorem Box.least (hb : Box b B) (a : Completion) :
    IsLeast (solutions (step b) (step a)) (infer a B).lfp :=
  ⟨(hb.closed _ _).mpr (infer a B).map_lfp.le,
    fun _ hx => (infer a B).lfp_le ((hb.closed _ _).mp hx)⟩

theorem Box.reflected (hb : Box b B) (m : ClosedPrograms M) (r : ReflectsAt M 1)
    (ma : M a) (mb : M b) : M (reprSet (infer a B).lfp) := by
  obtain ⟨X,l,mX⟩ := reflected_minimum m r (step_mem m mb) (step_mem m ma)
    ⟨_,(hb.least a).1⟩
  rwa [(hb.least a).unique l]

/-- The target is contained in every closed set. -/
def Generates (a b p : Completion) :=
  NoRoot (counterexample (step b) (step a) project
    (app (embed (Algebra.denote Term.k)) (app project p)))

theorem generates_iff (a b p : Completion) :
    Generates a b p ↔ ∀ X ∈ solutions (step b) (step a), extent p ⊆ X := by
  rw [Generates, ← entails_iff]
  simp only [Entails, k_apply, project_order]
  constructor
  · intro h X hx
    simpa only [extent_repr] using h (reprSet X) hx
  intro h q hq
  apply h
  change app (step b) (reprSet (extent q)) ≤ app (step a) (reprSet (extent q))
  rw [step_at, step_at, extent_repr, ← step_at, ← step_at]
  exact hq

/-- Fewer required premises or more conclusions can only add derivations. -/
theorem Generates.weaken {a' b' p : Completion} (h : Generates a b p)
    (ha : step a' ≤ step a) (hb : step b ≤ step b') : Generates a' b' p := by
  apply (generates_iff _ _ _).mpr
  intro X hx
  apply (generates_iff _ _ _).mp h X
  change app (step b') (reprSet X) ≤ app (step a') (reprSet X) at hx
  exact (app_mono hb le_rfl).trans (hx.trans (app_mono ha le_rfl))

theorem Generates.restrict {p q : Completion} (h : Generates a b p)
    (le : app project p ≤ app project q) : Generates a b q :=
  (generates_iff _ _ _).mpr fun X hx =>
    ((project_order _ _).mp le).trans ((generates_iff _ _ _).mp h X hx)

theorem Box.generates (hb : Box b B) (a p : Completion) :
    Generates a b p ↔ extent p ⊆ (infer a B).lfp := by
  rw [generates_iff]
  exact ⟨fun h => h _ (hb.least a).1, fun h _ hx => h.trans ((hb.least a).2 hx)⟩

theorem generates_total (a : Completion) : Generates a I BOT ↔ Total a := by
  have img : imageOf Eq = OrderHom.id := by
    ext X j
    change (∃ i, i ∈ X ∧ i = j) ↔ j ∈ X
    simp
  rw [box_identity.generates, infer, img]
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  rw [full, Set.univ_subset_iff]
  rfl

theorem Total.generates (h : Total a) (le : step I ≤ step b) : Generates a b BOT :=
  ((generates_total a).mpr h).weaken le_rfl le

/-- An exact description with one countable list of alternatives per conclusion. -/
def Alternatives (F : Set ℕ →o Set ℕ) :=
  ∃ C : ℕ → ℕ → Prop, ∃ P : ℕ → ℕ → Set ℕ,
    ∀ X j, j ∈ F X ↔ ∃ i, C j i ∧ P j i ⊆ X

theorem alternatives_iff (F : Set ℕ →o Set ℕ) :
    Alternatives F ↔ ∃ a b A B, Box a A ∧ Box b B ∧ infer a B = F := by
  constructor
  · rintro ⟨C,P,h⟩
    let A := fun (n k : ℕ) => k ∈ P n.unpair.1 n.unpair.2
    let B := fun (n j : ℕ) => n.unpair.1 = j ∧ C j n.unpair.2
    obtain ⟨a,ha⟩ := exists_box A
    obtain ⟨b,hb⟩ := exists_box B
    refine ⟨a,b,A,B,ha,hb,?_⟩
    ext X j
    rw [ha.infer_at, h]
    constructor
    · rintro ⟨n,⟨rfl,c⟩,p⟩
      exact ⟨_,c,fun _ hk => p _ hk⟩
    rintro ⟨i,c,p⟩
    refine ⟨Nat.pair j i,?_⟩
    simp only [A,B,Nat.unpair_pair]
    exact ⟨⟨trivial,c⟩,fun _ hk => p hk⟩
  rintro ⟨a,b,A,B,ha,_,rfl⟩
  refine ⟨fun j i => B i j,fun _ i => {k | A i k},fun X j => ?_⟩
  rw [ha.infer_at]
  exact exists_congr fun i => and_congr_right fun _ =>
    ⟨fun h _ hk => h _ hk,fun h _ hk => h hk⟩

end Hstar.Observation.Completion.Kernel
