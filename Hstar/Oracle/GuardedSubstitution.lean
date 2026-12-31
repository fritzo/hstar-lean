module

public import Hstar.Oracle.SplitSource
public import Hstar.Oracle.SubstitutionLaws
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LaxTest

/-! # Partial substitutions with three possible outcomes on constants -/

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
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

/-- What a transformer of open programs does to constant programs. -/
def status (r : Completion) := C ⋅ (r ◆ K)

theorem status_at (r x g : Completion) : status r ⋅ x ⋅ g = r ⋅ (K ⋅ g) ⋅ x := by
  rw [status,tran_apply,comp_apply]

theorem status_row (r x : Completion) : status r ⋅ x = C ⋅ r ⋅ x ◆ K := by
  apply ext_app; intro g; rw [status_at,comp_apply,tran_apply]

def Guarded (r : Completion) := Test (status r) ∧ Preserves r

theorem read_at (a : Source) (g x : Completion) :
    a.observe ⋅ g ⋅ x = a.gate ⋅ x ⋅ (g ⋅ (a.read ⋅ x)) := by
  rw [a.observe_at,keep_apply,comp_apply]

theorem constants (a : Source) : status a.observe = a.gate := by
  apply ext_app; intro x; apply ext_app; intro g
  rw [status_at,read_at,k_apply]

theorem guarded_source (a : Source) : Guarded a.observe := by
  refine ⟨by rw [constants]; exact a.test,?_⟩
  intro g h
  apply ext_app; intro x
  rw [read_at,subs_apply,subs_apply,read_at,read_at]
  rcases test_iff.mp a.test x with i|i|i
  · simp only [i,bot_apply]
  · simp only [i,identity_apply]
  simp only [i,top_apply]

theorem Preserves.row (a : Preserves r) (g x : Completion) :
    r ⋅ g ⋅ x = status r ⋅ x ⋅ g ⋅ (r ⋅ I ⋅ x) := by
  have e : S ⋅ (K ⋅ g) ⋅ I = g := by
    apply ext_app; intro y; rw [subs_apply,k_apply,identity_apply]
  rw [status_at,← subs_apply,← a,e]

namespace Guarded
variable (a : Guarded r)

def source (a : Guarded r) : Source := ⟨status r,r ⋅ I,a.1⟩

include a

theorem recover : a.source.observe = r := by
  apply ext_app; intro g; apply ext_app; intro x
  rw [read_at,a.2.row g]
  change status r ⋅ x ⋅ (g ⋅ (r ⋅ I ⋅ x)) = _
  rcases test_iff.mp a.1 x with i|i|i
  · simp only [i,bot_apply]
  · simp only [i,identity_apply]
  simp only [i,top_apply]

theorem split : a.source.Split ↔ r ◆ r = r := by rw [Source.split_iff,a.recover]

theorem allowed (i : r ◆ r = r) : a.source.Has x ↔ ∀ f, r ⋅ f ⋅ x = f ⋅ x := by
  refine ⟨fun j f => a.recover ▸ (a.split.mpr i).at_member j f,fun h => ?_⟩
  have e : status r ⋅ x = I := by
    apply ext_app; intro y; rw [status_at,h,k_apply,identity_apply]
  exact ⟨x,e,(h I).trans (identity_apply _)⟩

theorem compare (i : r ◆ r = r) : r ⋅ f ≤ r ⋅ g ↔
    ∀ x, (∀ h, r ⋅ h ⋅ x = h ⋅ x) → f ⋅ x ≤ g ⋅ x := by
  have k := a.source.le_iff (f := f) (g := g)
  simp only [a.recover,a.allowed i] at k
  exact k

end Guarded

theorem guarded_iff : Guarded r ↔ ∃ a : Source, a.observe = r :=
  ⟨fun a => ⟨a.source,a.recover⟩,by rintro ⟨a,rfl⟩; exact guarded_source a⟩

theorem Lax.guard (a : Lax r) : Guarded r := by
  refine ⟨test_iff.mpr fun x => ?_,a.preserve⟩
  rcases dichotomy a.binary x with i|i
  · right; left; rw [status_row]
    apply le_antisymm (a.constants i)
    apply le_of_app_le; intro y
    rw [comp_apply,tran_apply,identity_apply]
    have j := app_mono (a.constants_le y) (le_refl x)
    rwa [k_apply] at j
  right; right
  apply ext_app; intro y
  rw [status_at,top_apply]
  exact le_antisymm (le_embed_top _) (i.ge.trans (app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl))

theorem guarded_code : U ⋅ r = r ↔ V ⋅ r = r ∧ Guarded r :=
  ⟨fun k => ⟨(nature.mp k).1,(nature.mp k).2.guard⟩,
    fun k => substitution_iff.mpr ⟨k.1,k.2.2⟩⟩

theorem guarded_order : Guarded r ↔ status r ≤ B ◆ status r ∧ Preserves r := by
  rw [Choice.rows]; rfl

end Domain
end Dependent
end Hstar.Observation.Completion
