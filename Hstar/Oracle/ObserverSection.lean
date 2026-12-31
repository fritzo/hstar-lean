module

public import Hstar.Oracle.ObserverType
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverMembership

/-! # Dependent sections in two comparisons with a type -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)

structure Family (r t : Completion) : Prop where
  base : Code r
  fiber : ∀ {x}, Has r x → Code (t ⋅ x)

def Section (r t f : Completion) := ∀ x, Has r x → Has (t ⋅ x) (f ⋅ x)

def field (t u f : Completion) := S ⋅ (C ⋅ t ⋅ u) ⋅ f

theorem field_at (t u f x : Completion) : field t u f ⋅ x = t ⋅ x ⋅ u ⋅ (f ⋅ x) := by
  rw [field,subs_apply,tran_apply]

theorem Family.section_iff (a : Family r t) :
    Section r t f ↔ field t BOT f ≤ r ⋅ BOT ∧ field t I f ≤ r ⋅ f := by
  rw [a.base.upper,a.base.upper]
  simp only [Section,Has,field_at,bot_apply]
  constructor
  · exact fun h => ⟨fun x i => (h x i).1.le,fun x i => (h x i).2.le⟩
  intro h x i
  have e := (identity_apply _).ge.trans (app_mono
    (extensive (a.fiber i).closed I) (le_refl (f ⋅ x)))
  exact ⟨le_antisymm (h.1 x i) (embed_bot_le _),le_antisymm (h.2 x i) e⟩

def normalize (r t : Completion) := r ◆ S ⋅ (C ⋅ t ⋅ I)

theorem normalize_at (r t f : Completion) : normalize r t ⋅ f = r ⋅ (field t I f) :=
  comp_apply ..

theorem Has.normalize (a : Code r) (i : Has r x) (t f : Completion) :
    Domain.normalize r t ⋅ f ⋅ x = t ⋅ x ⋅ I ⋅ (f ⋅ x) := by
  rw [normalize_at,i.eval a,field_at]

theorem Family.closed (a : Family r t) : V ⋅ (normalize r t) = normalize r t := by
  apply closure_of_extensive
  · intro f
    rw [normalize_at,a.base.upper]
    intro x i
    rw [field_at]
    exact extensive (a.fiber i).canonical.1 _
  intro f
  rw [normalize_at,normalize_at,a.base.order]
  intro x i
  rw [field_at,i.eval a.base,field_at,idempotent (a.fiber i).canonical.1]

theorem Family.agree (a : Family r t) :
    normalize r t ⋅ f = r ⋅ f ↔ ∀ x, Has r x → t ⋅ x ⋅ I ⋅ (f ⋅ x) = f ⋅ x := by
  rw [normalize_at,a.base.eq]
  simp only [field_at]

theorem Family.fix (a : Family r t) : normalize r t ⋅ f = f ↔
    r ⋅ f = f ∧ ∀ x, Has r x → t ⋅ x ⋅ I ⋅ (f ⋅ x) = f ⋅ x := by
  rw [← a.agree]
  constructor
  · intro k
    have i : r ⋅ f = f := by
      calc
        _ = r ⋅ (normalize r t ⋅ f) := congrArg (app r) k.symm
        _ = normalize r t ⋅ f := by rw [normalize_at,idempotent a.base.closed]
        _ = f := k
    exact ⟨i,k.trans i.symm⟩
  exact fun h => h.2.trans h.1

end Domain
end Dependent
end Hstar.Observation.Completion
