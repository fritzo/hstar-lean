module

public import Hstar.Oracle.WorkComputation
public import Hstar.Oracle.WorkConservation
import Hstar.Oracle.ChurchBackground
import Hstar.Oracle.AuditPrograms

/-! # Changing the arguments of a curried program -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Variance
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
variable {s : Bundle} {x y f g h : Term}

def pre (f : Term) := C ▹ B ▹ f
def post (f : Term) := B ▹ f

/-- Change argument number `n` (counting from zero). -/
def slot : Nat → Term → Term
  | 0, f => pre f
  | n + 1, f => post (slot n f)

open scoped Algebra
variable {A : Type} [CombinatoryAlgebra A]
local notation "V(" t ")" => (Algebra.denote t : A)

theorem pre_at (f : Term) (a b : A) : V(pre f) ⬝ a ⬝ b = a ⬝ (V(f) ⬝ b) := by
  rw [pre,Audit.act,Audit.act,Algebra.c_apply,Algebra.b_apply]

theorem post_at (f : Term) (a b : A) : V(post f) ⬝ a ⬝ b = V(f) ⬝ (a ⬝ b) := by
  rw [post,Audit.act,Algebra.b_apply]

theorem second_at (f : Term) (a b c : A) :
    V(slot 1 f) ⬝ a ⬝ b ⬝ c = a ⬝ b ⬝ (V(f) ⬝ c) := by
  rw [slot,slot,post_at,pre_at]

def laws : Bundle := [
  ground ⟨[],.eq (pre I) I⟩,
  ground ⟨[],.eq (post I) I⟩,
  two fun f g => ⟨[],.eq (pre f ◆ pre g) (pre (g ◆ f))⟩,
  two fun f g => ⟨[],.eq (post f ◆ post g) (post (f ◆ g))⟩,
  two fun f g => ⟨[],.eq (post f ◆ pre g) (pre g ◆ post f)⟩,
  ground ⟨[],.eq (C ◆ C) I⟩,
  one fun f => ⟨[],.eq (pre f ◆ K) K⟩]

theorem eliminate (d : Direct.equations ⊆ s) : Signed.Conservative s laws := by
  apply Signed.iff_local.mpr
  intro c i σ l a r
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases r with
  | reverse _ _ v => cases v
  | forward =>
    simp only [Signed.Local,ground,one,two,List.map_nil,List.append_nil]
    apply Direct.basic d
    apply Delta.red.beta
    apply Audit.open_base.ext
    intro u
    apply Audit.open_base.ext
    intro v
    simp only [Audit.compose,post_at,pre_at,Algebra.identity_apply,Algebra.k_apply]
    all_goals
      apply Audit.open_base.ext
      intro w
      rw [Algebra.c_apply,Algebra.c_apply]

theorem certified : Certified laws :=
  (eliminate (s := FirstOrder.Translation.Parametric.Fold.Background.rules)
    (fun _ i => List.mem_append_left _ i)).certified
    FirstOrder.Translation.Parametric.Fold.Background.certified

end Hstar.Observation.Completion.Reflection.Work.Variance
