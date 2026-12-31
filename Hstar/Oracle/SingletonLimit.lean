module

public import Hstar.Oracle.ObserverSingleton
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.DoubleName
import Hstar.Oracle.SingletonArguments
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.Transfer

/-! # Right adjoints act on singletons but unrestricted evaluation cannot -/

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

open Sparse TopChain

private theorem at_top (g : Completion)
    (k : ∀ y, y ≠ TOP → g ⋅ restrict (J ⋅ BOT) (box ⋅ y) = BOT) :
    g ⋅ single BOT = BOT := by
  let h := g ◆ (C ⋅ B ⋅ (L ⋅ (J ⋅ BOT)) ◆ (J ◆ box))
  have at_y (y : Completion) : h ⋅ y = g ⋅ restrict (J ⋅ BOT) (box ⋅ y) := by
    dsimp only [h]
    rw [comp_apply,comp_apply,comp_apply,tran_apply]
    rfl
  have z : h ⋅ TOP = BOT := by
    apply le_antisymm _ (embed_bot_le _)
    rw [← iSup_embed_chain]
    refine app_chain h _ (fun _ _ e => (embed_le_iff _ _).mpr (monotone_chain e)) _ ?_
    intro n
    rw [at_y,k]
    intro e
    exact chain_ne_top n (embedding.injective e)
  rw [at_y,double,← show BOT = annihilator TOP from name_top] at z
  exact z

theorem no_reverse_eval : ¬ ∃ g, ∀ f, Names (f ⋅ TOP) (g ⋅ single f) := by
  rintro ⟨g,h⟩
  have w := at_top g (by
    intro y n
    have e := h (annihilator y)
    rw [annihilator_apply_of_not_le (fun k => n (le_antisymm (le_embed_top _) k))] at e
    apply le_antisymm _ (embed_bot_le _)
    rw [double]
    apply (app_mono le_rfl _).trans_eq (e.right name_top)
    exact comp_mono le_rfl (app_mono le_rfl (app_mono le_rfl (embed_bot_le _))))
  have l := h BOT
  rw [bot_apply,w] at l
  exact Behavior.bot_ne_top (embedding.injective (l.left name_top))

theorem no_eval : ¬ ∃ g, ∀ f x, g ⋅ single f ⋅ single x = single (f ⋅ x) := by
  rintro ⟨g,h⟩
  refine no_reverse_eval ⟨C ⋅ (C ⋅ g ⋅ single TOP) ⋅ BOT,fun f => ?_⟩
  rw [tran_apply,tran_apply,h]
  exact dual_single _

end Domain
end Dependent
end Hstar.Observation.Completion
