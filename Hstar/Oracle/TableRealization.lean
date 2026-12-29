module

public import Hstar.Oracle.TupleTables
import Hstar.Oracle.ComplementExistence
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.RankedRules
import Hstar.Oracle.RankedSound

/-! # Arithmetical comprehension from non-uniform complementation

The realization is relative to any collection containing finite programs
and closed under application and complements on finite products. The
proof never asks for a name for an arbitrary subset of the product.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete push_at bin_at)
open Power (Ctx)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {M : Completion → Prop} {z s k e : Completion} {Γ : Ctx} {p : Query}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "R" => ranked z s k

def Signed : Bool → Prop → Prop
  | true, P => P
  | false, P => ¬ P

theorem signed_flip (v : Bool) (P : Prop) : Signed (!v) P ↔ ¬ Signed v P := by
  cases v <;> simp [Signed]

private theorem join_zero (p q t : Completion) :
    app (p ⊔ q) t = BOT ↔ app p t = BOT ∧ app q t = BOT := by
  rw [sup_app]
  exact ⟨fun h => ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
    le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩,
    fun ⟨a,b⟩ => by rw [a,b,sup_idem]⟩

theorem Table.realize (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (hc : TableComplements M z s)
    (he : Fits z s Γ e) (me : M e) {n : ℕ} {v : Bool}
    (d : Table R (Splits.fold k) Γ n p v) :
    ∃ q, M q ∧ ∀ t, Tuples z s n t →
      (app q t = BOT ↔ Signed v (p.Accepts (app (splice n e) t))) := by
  induction d with
  | @test n x a field data =>
    refine ⟨comp ((L).sub a x) (splice n e), m.compose
      (m.ap (m.ap (m.finite _) (m.field field)) (m.datum hz hs hk data))
      (m.splice_mem me n), fun t _ => ?_⟩
    rw [comp_apply, Signed, mem_at]
    exact iff_of_eq (congrArg (· = BOT) (subs_apply _ _ _))
  | empty =>
    refine ⟨TOP,m.finite _,fun t _ => ?_⟩
    rw [Signed, top_apply]
    exact iff_of_false (fun e => Behavior.bot_ne_top (embedding.injective e.symm)) (absurd_at _ _ _ _)
  | @compare n x y a b =>
    refine ⟨comp (concrete.bin (equalityTest k) x y) (splice n e),
      m.compose (m.ap (m.ap (m.finite _) (m.compose (m.test hk) (m.datum hz hs hk a)))
        (m.datum hz hs hk b)) (m.splice_mem me n), fun t ht => ?_⟩
    have fit := ht.fits he
    rw [comp_apply, bin_at, equalityTest_zero h (a.value h fit) (b.value h fit), Signed]
    exact not_congr (Query.eq_at _ _ _).symm
  | @flip n p v _ ih =>
    obtain ⟨a,ma,ha⟩ := ih
    obtain ⟨q,mq,hq⟩ := hc n a ma
    exact ⟨q,mq,fun t ht => (hq t ht).trans ((not_congr (ha t ht)).trans (signed_flip _ _).symm)⟩
  | both _ _ i j =>
    obtain ⟨a,ma,ha⟩ := i
    obtain ⟨b,mb,hb⟩ := j
    refine ⟨a ⊔ b,m.join ma mb,fun t ht => ?_⟩
    rw [join_zero, ha t ht, hb t ht, Signed, Signed, Signed, and_at]
  | refute _ _ i j =>
    obtain ⟨a,ma,ha⟩ := i
    obtain ⟨b,mb,hb⟩ := j
    refine ⟨a ⊔ b,m.join ma mb,fun t ht => ?_⟩
    rw [join_zero, ha t ht, hb t ht, Signed, Signed, Signed, arr_at, not_imp]
  | @scan n p _ ih =>
    obtain ⟨a,ma,ha⟩ := ih
    refine ⟨Reflection.scan z s a,m.scan_mem hz hs ma,fun t ht => ?_⟩
    rw [scan_at, Signed, bind_at h]
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [ha _ ⟨x,t,hx,ht,rfl⟩, splice_cons, Signed]

theorem ByTable.witness (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (hc : TableComplements M z s)
    (he : Fits z s Γ e) (me : M e) (d : ByTable R (Splits.fold k) Γ p) :
    ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e)) := by
  obtain ⟨a,ma,ha⟩ := Table.realize h m hz hs hk hc he me d
  refine ⟨comp a (concrete.push I (app K BOT)),
    m.compose ma (m.push (m.finite _) (m.ap (m.finite _) (m.finite _))), fun x hx => ?_⟩
  rw [comp_apply, push_at, identity_apply, k_apply, ha _ ⟨x,BOT,hx,rfl,rfl⟩, splice_cons,
    splice, k_apply, Signed]

theorem admits_tables (h : Splits z s k) (hc : TableComplements (fun _ => True) z s) :
    Admits z s (ByTable R (Splits.fold k)) := by
  intro Γ p d e he
  have m : ClosedPrograms (fun _ => True) := ⟨fun _ => trivial,fun _ _ => trivial⟩
  obtain ⟨q,_,hq⟩ := ByTable.witness h m trivial trivial trivial hc he trivial d
  exact ⟨q,hq⟩

theorem table_complements (h : Splits z s k) : TableComplements (fun _ => True) z s := by
  intro n a _
  have hc := complements_iff.mpr (hasKernels_iff.mpr (tuples_selectable h n).isolated)
  obtain ⟨q,hq⟩ := hc a
  exact ⟨q,trivial,hq⟩

theorem arithmetic_sound (h : Splits z s k)
    (d : Proof R (Splits.fold k) (ByTable R (Splits.fold k)) Γ p) (he : Fits z s Γ e) :
    p.Accepts e := d.sound h (admits_tables h (table_complements h)) he

end Hstar.Observation.Completion.Reflection
