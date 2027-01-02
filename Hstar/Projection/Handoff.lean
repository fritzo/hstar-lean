module

public import Hstar.Projection.Certificates
public import Hstar.Projection.Representation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Binary entailment for the unified rules

The five-tag semantics agrees exactly on the original formula domain.
Changing the representation of a formula preserves mutual entailment.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Handoff
open Reflection Work Schema Unified
open Shallow.Basis (concrete)
open Hstar.Pomagma.CompletedWorkZ2Ext
open DataTerms (value)

def seq (p q : Completion) := Flat.Form p ∧ Flat.Form q ∧ Z2SEQ p q

theorem seq_iff (p q : Completion) : seq p q ↔ Flat.Seq p q := by
  refine ⟨fun ⟨a,b,h⟩ => ⟨a,b,fun e i => ?_⟩,fun i => ⟨i.1,i.2.1,flat_seq_to_ext i⟩⟩
  exact (flat_holds_iff_ext b).mpr (h.2.2 e ((flat_holds_iff_ext a).mp i))

def packed (z : Completion) := ∃ p q, z = concrete.push p q ∧ seq p q

theorem packed_iff (z : Completion) : packed z ↔ Flat.Exchange.meaning z := by
  simp only [packed,seq_iff,Flat.Exchange.meaning]

theorem binary (p q : Completion) : packed (concrete.push p q) ↔ seq p q := by
  rw [packed_iff,Flat.Exchange.push_iff,seq_iff]

def reads (σ : ℕ → Completion) : Literal → Prop
  | .proof x => packed (read σ x)
  | .valid x => Flat.Form (read σ x) ∧ Z2VALID (read σ x)
  | l => l.holds σ

theorem agrees (σ : ℕ → Completion) (l : Literal) : reads σ l ↔ l.holds σ := by
  cases l with
  | proof _ => exact packed_iff _
  | valid _ => exact ⟨fun h => (compatible h.1).mpr h.2,fun h => ⟨h.1,(compatible h.1).mp h⟩⟩
  | _ => rfl

def accepts (σ : ℕ → Completion) (r : Clause) :=
  r.premises.Forall (reads σ) → reads σ r.conclusion

theorem equivalent (σ : ℕ → Completion) (r : Clause) : accepts σ r ↔ r.holds σ := by
  simp only [accepts,Clause.holds,List.forall_iff_forall_mem,agrees]

theorem sound (σ : ℕ → Completion) : Representation.draft.Forall (accepts σ) := by
  simpa only [List.forall_iff_forall_mem,equivalent] using Representation.holds_all σ

/-- Mutual entailment permits replacement in either slot of a sequent. -/
def Same (p q : Completion) := Z2SEQ p q ∧ Z2SEQ q p

theorem replace {p q r s : Completion} (a : Same p q) (b : Same r s) :
    Z2SEQ p r ↔ Z2SEQ q s :=
  ⟨fun h => z2_seq_trans a.2 (z2_seq_trans h b.1),
   fun h => z2_seq_trans a.1 (z2_seq_trans h b.2)⟩

theorem validity {p q : Completion} (h : Same p q) : Z2VALID p ↔ Z2VALID q :=
  ⟨z2_seq_mp h.1,z2_seq_mp h.2⟩

theorem zero (f : Completion) :
    Same (concrete.atom f (app concrete.k concrete.bot)) (comp (value .inr) f) :=
  ⟨z2_seq_legacy_to_inr f,z2_seq_inr_to_legacy f⟩

theorem neg {p : Completion} (h : Z2FORM p) :
    Same (app Pomagma.CompletedWorkZ2.ZNEG p) (comp (value .inl) p) :=
  ⟨z2_seq_neg_to_inl h,z2_seq_inl_to_neg h⟩

theorem exact_rules : Representation.draft.map Clause.family = Representation.bundle :=
  Representation.exact_rules

def closed := closedTraces Representation.levels

theorem certified : Certified closed :=
  closedTraces_ok ((FirstOrder.Key.sound true _).mpr Representation.levels_true)

theorem migrate {p : Claim} (d : Proves Representation.bundle p) : Proves closed p :=
  migrateTraces Representation.levels d

def levelsTerm := FirstOrder.Key.term Representation.levels

theorem from_query (p : FirstOrder.Form 0) (h : (FirstOrder.Key.query p).True) :
    Z2VALID (value (FirstOrder.Key.term p)) := by
  rw [FirstOrder.Key.query,proof_iff] at h
  exact flat_valid_to_ext ((Projection.validity _).mp h)

theorem named : Z2VALID (value levelsTerm) :=
  from_query Representation.levels ((FirstOrder.Key.valid _).mpr Representation.levels_true)

theorem valid_applied {p : Completion} (i : Z2VALID p) (x : Completion) : Separated (app p x) := by
  constructor
  · exact fun h => z2_outer_nle_top i.1 (h.trans (app_mono le_rfl (le_embed_top _)))
  intro h
  exact z2_form_nstrict i.1 (le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans h)
    (embed_bot_le _))

theorem applied (x : Completion) : Separated (app (value levelsTerm) x) :=
  valid_applied named x

theorem bounds : Separated (value levelsTerm) := (applied (value .k)).before


/-- Dropping the reconstruction equation would accept arbitrary programs
whose two projections happen to form a sequent. -/
theorem unpack (z : Completion) : Flat.Exchange.meaning z ↔
    z = concrete.push (comp concrete.hd z) (comp concrete.tl z) ∧
      seq (comp concrete.hd z) (comp concrete.tl z) := by
  rw [← packed_iff]
  constructor
  · rintro ⟨p,q,rfl,i⟩
    change _ = concrete.push (concrete.dot concrete.hd _) (concrete.dot concrete.tl _) ∧
      seq (concrete.dot concrete.hd _) (concrete.dot concrete.tl _)
    rw [concrete.hd_push,concrete.tl_push]
    exact ⟨rfl,i⟩
  exact fun ⟨h,i⟩ => ⟨_,_,h,i⟩

theorem extended (p q : Completion) : Z2PROOF (concrete.push p q) ↔ Z2SEQ p q :=
  ⟨z2_seq_of_push,z2_push_of_seq⟩

/-- The only joins with a third variable use two positive sequents or
test both target formulas before substitution. -/
theorem sparse (p q r : Completion) :
    (Z2SEQ p q → Z2SEQ q r → Z2SEQ p r) ∧
    (Z2SEQ p q → Z2SEQ p r → Z2SEQ p (concrete.push q r)) ∧
    (Z2SEQ p q → Z2FORM (comp p r) → Z2FORM (comp q r) → Z2SEQ (comp p r) (comp q r)) :=
  ⟨z2_seq_trans,z2_seq_pair,fun h _ _ => z2_seq_pull h⟩

theorem guarded (p q r : Completion) :
    seq p q ↔ seq p q ∧ Flat.Form (comp p r) ∧ Flat.Form (comp q r) :=
  ⟨fun h => ⟨h,h.1.pull r,h.2.1.pull r⟩,And.left⟩

theorem shortNeg {p : Completion} (h : Z2FORM p) :
    Same (Flat.Semantic.neg p) (comp (value .inl) p) := by
  have k := neg h
  rw [Pomagma.CompletedWorkZ2.zneg_eq] at k
  exact k


/-! ## Compact keys on the extended formula domain -/

open Hstar.Pomagma.CompletedWorkZ2 (ZHD ZTL ZLEFT ZRIGHT ZPRE ZPOST ZREQUEST ZNEG
  zpre_apply zhd_push ztl_push zrequest_apply)

/-- Only the two projections of a key are used as sequent arguments. -/
def fields (z : Completion) := Z2SEQ (comp ZHD z) (comp ZTL z)

theorem fixed {p b : Completion} (h : fields (app (app ZPRE p) b)) :
    fields (app (app ZPOST p) b) := by
  apply z2_seq_of_proof
  apply z2_fixed
  rw [fields,zpre_apply,zhd_push,ztl_push] at h
  rw [zpre_apply]
  exact z2_push_of_seq h

theorem request {q : Completion} (h : Z2FORM q) : fields (app ZREQUEST q) := by
  rw [zrequest_apply]
  exact z2_seq_of_proof (z2_collect h)

theorem transport {p : Completion} (h : Z2FORM p) :
    Z2SEQ (concrete.push (concrete.atom ZLEFT ZRIGHT)
      (app ZNEG (app ZNEG (comp p (concrete.push ZRIGHT ZTL)))))
      (comp p (concrete.push ZLEFT ZTL)) := by
  have k := z2_seq_of_push (z2_dne (z2_form_comp (x := concrete.push ZRIGHT ZTL) h))
  have a := z2_form_atom ZLEFT ZRIGHT
  exact z2_seq_trans (z2_seq_pair (z2_seq_left a k.1)
    (z2_seq_trans (z2_seq_right a k.1) k)) (z2_seq_of_push (z2_replace h))

theorem congruence :
    Z2SEQ (concrete.atom ZLEFT ZRIGHT)
      (concrete.atom (concrete.sub ZTL ZLEFT) (concrete.sub ZTL ZRIGHT)) := by
  apply flat_seq_to_ext
  refine ⟨Flat.Form.atom _ _,Flat.Form.atom _ _,fun e h => ?_⟩
  rw [Flat.holds_atom,Flat.Double.sub_at,Flat.Double.sub_at,(Flat.holds_atom ..).mp h]

/-- Two boundary instances suffice for all third arguments by monotonicity. -/
theorem endpoints (d f : Completion) :
    let u := app (app (value TraceTest.machine) d) f
    (¬ embed (Top.top : Behavior) ≤ app u (embed (Top.top : Behavior))) ∧
    ¬ app u (embed ⊥) ≤ embed ⊥ :=
  ⟨(three ..).1,(three ..).2⟩

end Hstar.Observation.Completion.Projection.Handoff
