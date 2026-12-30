module

public import Hstar.Oracle.AbsorptionLaws
import Hstar.Oracle.ShortExchange
public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.LoopArithmetic
public import Hstar.Oracle.ShortQuotient
public import Hstar.Oracle.TripleClauses
import Hstar.Oracle.TripleGround

/-! # Replay arithmetic in any program algebra closed under fourteen unary rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed.Algebraic
open Hstar.Algebra UnaryHorn
variable {D : Type*} [CombinatoryAlgebra D] (h : D → Prop)
local notation "v(" t ")" => (Algebra.denote t : D)

def holds : Fact → Prop
  | .eq f g => v(f) = v(g)
  | .holds x => h v(x)

def admits (k : Rule) :=
  ∀ σ : ℕ → Term, (∀ p ∈ k.inputs, holds h (instanceAt σ p)) → holds h (instanceAt σ k.output)

def closed (s : List Rule) := ∀ k ∈ s, admits h k

variable {s : List Rule} {p : Fact}

theorem replay (m : closed h s) (d : Derives s p) : holds h p := by
  induction d with
  | refl => rfl
  | symm _ i => exact Eq.symm i
  | trans _ _ i j => exact Eq.trans i j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j
  | convert _ _ i j => exact Eq.mp (congrArg h j) i
  | fire i σ _ u => exact m _ i σ u

theorem computation : closed h base := by
  intro c i σ _
  obtain ⟨k,j,rfl⟩ := List.mem_map.mp i
  simp only [UnaryHorn.computation,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl | rfl
  · exact Algebra.s_apply v(σ 0) v(σ 1) v(σ 2)
  exact Algebra.k_apply v(σ 0) v(σ 1)

theorem six (vld : Audit.Short.Valid D) : closed h (given Audit.Short.law) := by
  intro c i σ _
  obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp j
  exact vld k

theorem append {l : List Rule} (u : closed h s) (w : closed h l) : closed h (s ++ l) :=
  fun k i => (List.mem_append.mp i).elim (u k) (w k)

open Flat.Pairs
open Loop.Ground (scott)
variable {Γ : Power.Ctx} {q : Power.Source.Formula Γ}

theorem realize {ks : List (Clause Unit)} {x : Term} (vld : Audit.Short.Valid D) (t : closed h (ks.map plain))
    (i : Library.Derives (⟨Loop.Ground.equations [], ks⟩ : Library Unit) () x) : h v(x) := by
  let lib : Library Unit := ⟨Loop.Ground.equations [], ks⟩
  have e := of_unary (l := lib) i
  let r := base ++ ks.map plain
  have j : Derives (given Audit.Basis.law ++ r) (.holds x) := by
    refine (permute (s := lift lib) ?_ _).mpr e
    intro k
    change k ∈ given Audit.Basis.law ++ r ↔
      k ∈ (base ++ given Audit.Basis.law) ++ ks.map plain
    simp only [r,List.mem_append]
    tauto
  have b : base ⊆ r := fun _ m => List.mem_append_left _ m
  exact replay h (append h (six h vld) (append h (computation h) t)) ((swap b _).mpr j)

theorem arithmetic (vld : Audit.Short.Valid D) (t : closed h (rules.map plain))
    (i : Power.Source.Proof [] q) : h v(Flat.Spell.target scott .j q.encode) :=
  realize h vld t (source i)

open Audit.Calculation
variable [PartialOrder D]

theorem source_of_order {lo hi : D} (b : Bounds D lo hi)
    (e : Exchange D) (a : Rearranges D) (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (t : closed h (rules.map plain)) (i : Power.Source.Proof [] q) :
    h v(Flat.Spell.target scott .j q.encode) :=
  arithmetic h (sufficient b e a l) t i

end Mixed.Algebraic

end Hstar.Observation.Completion.Reflection
