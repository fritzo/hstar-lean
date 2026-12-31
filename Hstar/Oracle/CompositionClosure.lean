module

public import Hstar.Oracle.CompositionAdjoint
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompositionTest
import Hstar.Oracle.TestLimit

/-! # Factoring the three-valued closure with two commuting closures -/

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
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Z" => embed (Algebra.denote boundPairs)
namespace Choice

theorem fixed (p : Completion) : (B ⊔ L) ⋅ p ≤ p ↔ B ⋅ p = p := by
  rw [sup_app,sup_le_iff,adjoint,le_antisymm_iff]

theorem upper (p : Completion) : V ⋅ B ⋅ p = BOT ∨ I ≤ V ⋅ B ⋅ p :=
  above_B (map_closure_le ..)

theorem lower (p : Completion) : V ⋅ L ⋅ p = TOP ∨ V ⋅ L ⋅ p ≤ I :=
  below_B ((adjoint ..).mp (map_closure_le ..))

theorem semi (p : Completion) : B ⋅ (SEMI ⋅ p) = SEMI ⋅ p :=
  (composition_semi _).mpr (idempotent semi_closed _)

theorem ceiling (p : Completion) : V ⋅ (B ⊔ L) ⋅ p = SEMI ⋅ p := by
  apply le_antisymm (closure_le (extensive semi_closed _) ((fixed _).mpr (semi p)))
  have k := (composition_semi _).mp ((fixed _).mp (map_closure_le (B ⊔ L) p))
  exact (app_mono le_rfl (le_closure _ p)).trans_eq k

theorem factor : V ⋅ (B ⊔ L) = SEMI := ext_app ceiling

private theorem below {x y : Completion} (e : B ⋅ y = y) (h : x ≤ y) :
    V ⋅ B ⋅ x ≤ y ∧ V ⋅ L ⋅ x ≤ y :=
  ⟨closure_le h e.le,closure_le h ((adjoint ..).mpr e.ge)⟩

private theorem exact_at {x z : Completion} (a : x ≤ z) (b : z ≤ SEMI ⋅ x)
    (k : z = BOT ∨ z = I ∨ z = TOP) : z = SEMI ⋅ x :=
  le_antisymm b ((app_mono le_rfl a).trans_eq (completed_semi_fixed_iff.mpr k))

theorem both (p : Completion) :
    V ⋅ B ⋅ (V ⋅ L ⋅ p) = SEMI ⋅ p ∧ V ⋅ L ⋅ (V ⋅ B ⋅ p) = SEMI ⋅ p := by
  have k := below (semi p) (extensive semi_closed p)
  have i : B ⋅ I = I := composition_iff.mpr (.inr (.inl rfl))
  constructor
  · apply exact_at ((le_closure ..).trans (le_closure ..)) (below (semi p) k.2).1
    rcases lower p with r | r
    · exact .inr (.inr (le_antisymm (le_embed_top _) (r.ge.trans (le_closure ..))))
    exact (upper _).imp_right fun h => .inl (le_antisymm (below i r).1 h)
  apply exact_at ((le_closure ..).trans (le_closure ..)) (below (semi p) k.1).2
  rcases upper p with r | r
  · exact .inl (le_antisymm (below (composition_iff.mpr (.inl rfl)) r.le).2 (embed_bot_le _))
  exact .inr ((lower _).symm.imp_left fun h => le_antisymm h (r.trans (le_closure ..)))

theorem commute : (V ⋅ B) ◆ (V ⋅ L) = SEMI ∧ (V ⋅ L) ◆ (V ⋅ B) = SEMI :=
  ⟨ext_app fun p => (comp_apply ..).trans (both p).1,
   ext_app fun p => (comp_apply ..).trans (both p).2⟩

def implementation := Term.app .closure (Term.join .b term)

theorem implements : embed (Algebra.denote implementation) = SEMI := by
  rw [← factor,← j_apply]
  simp only [L,app_embed]
  rfl

end Choice
end Dependent
end Hstar.Observation.Completion
