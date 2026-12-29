module

public import Hstar.Oracle.UnaryTables
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TableRealization

/-! # Unary complementation characterizes arithmetic table witnesses

The equivalence is relative to a collection of programs. A single free
set parameter suffices to recover complementation in the reverse direction.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete hd_pair tl_pair)
open Power (Ctx)
local notation "BOT" => embed (⊥ : Behavior)

variable {M : Completion → Prop} {z s k e : Completion} {Γ : Ctx}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "R" => ranked z s k

def RelativeTables (M : Completion → Prop) (z s k : Completion) :=
  ∀ {Γ : Ctx} {p : Query}, ByTable (ranked z s k) (Splits.fold k) Γ p →
    ∀ e, M e → Fits z s Γ e →
      ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e))

theorem relative_tables_iff (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) :
    RelativeTables M z s k ↔ RelativeComplements M (Data z s) := by
  constructor
  · intro allT p mp
    let a := (L).dot (L).hd (L).tl
    have cert : ByTable R (Splits.fold k) [.sets] ((R).neg ((R).mem (L).hd a)) :=
      .flip (.refute (.test (.tail .hd) .here) (.flip .empty))
    obtain ⟨q,mq,hq⟩ := allT cert (pair p BOT) (m.pairing mp (m.finite _)) ⟨trivial,trivial⟩
    refine ⟨q,mq,fun x hx => ?_⟩
    rw [hq _ hx, neg_at, mem_at]
    change ¬ app (app (comp concrete.hd concrete.tl) (pair x (pair p BOT)))
      (app concrete.hd (pair x (pair p BOT))) = BOT ↔ _
    rw [comp_apply, tl_pair, hd_pair, hd_pair]
  intro hc _ _ d _ me he
  exact ByTable.witness h m hz hs hk (unary_tables h m hz hs hk hc) he me d

theorem arithmetic_witness (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (hc : RelativeComplements M (Data z s))
    (p : Power.Pred (.num :: Γ)) (a : Power.arith p = true) (me : M e) (he : Fits z s Γ e) :
    ∃ q, M q ∧ ∀ x, Data z s x →
      (app q x = BOT ↔ (lower z s k p).Accepts (pair x e)) := by
  have d : ByTable R (Splits.fold k) Γ ((R).translate p) :=
    (R).tabulate (iterations z s k) p rfl a
  rw [translate_eq_lower] at d
  exact (relative_tables_iff h m hz hs hk).mpr hc d e me he

end Hstar.Observation.Completion.Reflection
