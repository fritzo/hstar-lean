module

public import Hstar.Oracle.ChurchBinary
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Prefixing a choice of two words need not distribute -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
open scoped Algebra
open Work
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "P" => Term.pair
local notation "Z" => Term.bottom
local notation "T" => Term.top
variable {A : Type} [CombinatoryAlgebra A] {u v : List Bool}
local notation "V(" t ")" => (Algebra.denote t : A)
open DataTerms (value value_app value_comp)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {L M : Set (List Bool)}
local infixl:75 " ⋅ " => app
local notation "kc" => embed (Algebra.denote Term.k)
local notation "ic" => embed (Algebra.denote Term.identity)
local notation "sc" => embed (Algebra.denote Term.s)
local notation "rc" => (kc ⋅ ic)

def look (x : Completion) := app (app (embed (Algebra.denote Term.c)) ic) x

def detect := sc ⋅ comp (look BOT) (look ic) ⋅ comp (look TOP) (look BOT)

theorem look_at (x f : Completion) : look x ⋅ f = f ⋅ x := by
  rw [look,tran_apply,identity_apply]

theorem detect_at (x : Completion) :
    detect ⋅ x = x ⋅ ic ⋅ BOT ⋅ (x ⋅ BOT ⋅ TOP) := by
  simp only [detect,subs_apply,comp_apply,look_at]

theorem clash : detect ⋅ kc = BOT ∧ detect ⋅ rc = BOT ∧ detect ⋅ (kc ⊔ rc) = TOP := by
  simp only [detect_at,sup_app,k_apply,identity_apply,bot_apply]
  rw [sup_eq_left.mpr (embed_bot_le _),sup_eq_right.mpr (embed_bot_le _)]
  exact ⟨trivial,trivial,rfl⟩

def inspect (g : Completion) := g ⋅ (kc ⋅ (kc ⋅ kc)) ⋅ detect ⋅ (kc ⋅ rc)

theorem prepend (x : Completion) : inspect (comp (value (bit false)) x) = detect ⋅ inspect x := by
  rw [inspect,comp_apply,bit,value_app]
  change sc ⋅ (embed (Algebra.denote Term.b)) ⋅ _ ⋅ _ ⋅ _ = _
  rw [subs_apply]
  exact comp_apply ..

theorem empty : inspect (value (code [])) = kc := by
  change ic ⋅ _ ⋅ _ ⋅ _ = kc
  rw [identity_apply,k_apply,k_apply]

theorem last : inspect (value (code [true])) = rc := by
  rw [inspect,code,value_comp,comp_apply,bit,value_app]
  change comp (value (Term.s ▹ I)) _ ⋅ _ ⋅ _ = _
  rw [comp_apply,value_app]
  change sc ⋅ ic ⋅ _ ⋅ _ = _
  rw [subs_apply,identity_apply,k_apply]

theorem choice (x y : Completion) : inspect (x ⊔ y) = inspect x ⊔ inspect y := by
  simp only [inspect,sup_app]

theorem gap :
    ¬ comp (value (bit false)) (value (code []) ⊔ value (code [true])) ≤
      value (code [false]) ⊔ value (code [false,true]) := by
  intro h
  have l : Monotone inspect := fun _ _ i => app_mono (app_mono (app_mono i le_rfl) le_rfl) le_rfl
  have i := l h
  rw [prepend,choice,empty,last,clash.2.2,choice,code.eq_2,code.eq_2,value_comp,
    value_comp,prepend,prepend,empty,last,clash.1,clash.2.1,sup_idem] at i
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) i))

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
