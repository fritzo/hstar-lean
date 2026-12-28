module

public import Hstar.Oracle.OpenRules
public import Hstar.Oracle.PowerArithmetic
import Hstar.Oracle.CutCompiler

/-! # Compiling full arithmetic into the unary Horn rules -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Frame

variable {U : Type} (m : Frame U)

theorem enc_collect (p : Raw) : m.enc p.collect = m.collect (m.enc p) := by
  change m.enc (.bind (Raw.allNat ((ins p).imp ((Raw.var 1).ap (.var 0))))) = _
  simp only [Raw.allNat, Raw.all, Raw.imp, Raw.neg, Raw.num, Raw.eq, Raw.le, Raw.ann,
    Raw.both, enc, m.enc_shift, m.enc_ins, proj]
  rfl

theorem enc_quant (b : Bool) (p : Raw) :
    m.enc (Raw.quant b p) = m.quant b (m.enc p) := by
  cases b <;> simp only [Raw.quant, ↓reduceIte, Bool.false_eq_true, Raw.allNat, Raw.all,
    Raw.imp, Raw.neg, Raw.num, Raw.eq, Raw.le, Raw.ann, Raw.both, enc, m.enc_shift, proj] <;> rfl

theorem enc_progress (a : Raw) : m.enc (Cut.progress a) = m.progress (m.enc a) := by
  simp only [Cut.progress, Cut.ext, Raw.succ, Raw.zero, Raw.allNat, Raw.all, Raw.imp,
    Raw.neg, Raw.num, Raw.eq, Raw.le, Raw.ann, Raw.both, enc, m.enc_shift, proj]
  rfl

theorem enc_imp (a b : Raw) : m.enc (a.imp b) = m.imp (m.enc a) (m.enc b) := by
  simp only [Raw.imp, Raw.both, Raw.neg, enc, m.enc_shift]
  rfl

theorem enc_eq (a b : Raw) : m.enc (a.eq b) = m.eq (m.enc a) (m.enc b) := by
  simp only [Raw.eq, Raw.le, Raw.ann, Raw.both, enc, m.enc_shift, proj]
  rfl

theorem enc_unit : m.enc Raw.unit = m.unit := m.enc_imp _ _
theorem enc_deny (p : Raw) : m.enc (Cut.deny p) = m.deny (m.enc p) := m.enc_imp _ _

variable {m} {db : U → Prop} (h : m.Rules db)
include h

theorem Rules.proj (n : ℕ) : m.raw db (m.proj n) := by
  induction n with
  | zero => exact h.first
  | succ _ ih => exact h.shift _ ih

theorem Rules.raw (p : Raw) : m.raw db (m.enc p) := by
  induction p with
  | var n => exact h.proj n
  | lit a => exact h.lit a
  | ap _ _ a b => exact h.node _ _ a b
  | bind _ d => exact h.wrap _ d

theorem Rules.ctx (g : Context) : m.ctx db (m.context g) := by
  induction g with
  | nil => exact h.empty
  | cons b _ ih => exact h.extend b _ ih

theorem Rules.lookup (g : Context) (n : ℕ) (b : Bool) (hn : g[n]? = some b) :
    m.lookup db b (m.context g) (m.proj n) := by
  induction g generalizing n with
  | nil => simp at hn
  | cons c g ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst c
      exact h.head b _ (h.ctx g)
    | succ n => exact h.tail b c _ _ (ih n hn)

theorem Rules.fit {g : Context} {b : Bool} {a : Raw} (d : Fits g b a) :
    m.fits db b (m.context g) (m.enc a) := by
  induction d with
  | var n c hn => exact h.var c _ _ (h.lookup g n c hn)
  | zero => exact h.zero _ (h.ctx g)
  | @succ a _ ha => exact h.succ _ _ (h.ctx g) (h.raw a) ha
  | @add a b _ _ ha hb => exact (m.three_iff _).mp h.add _ _ _ (h.ctx g) (h.raw a) (h.raw b) ha hb
  | @mul a b _ _ ha hb => exact (m.three_iff _).mp h.mul _ _ _ (h.ctx g) (h.raw a) (h.raw b) ha hb
  | collect p =>
    rw [m.enc_collect]
    exact h.collect _ _ (h.ctx g) (h.raw p)
  | @row a _ ha => exact h.row _ _ (h.ctx g) (h.raw a) ha

theorem Rules.prove {g : Context} {a b : Raw} (d : Seq g a b) :
    m.seq db (m.context g) (m.enc a) (m.enc b) := by
  induction d with
  | @refl g p =>
    exact h.refl _ _ (h.ctx g) (h.raw p)
  | @trans g p q r _ _ h0 h1 =>
    exact (m.four_iff _).mp h.trans _ _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.raw r) h0 h1
  | @high g p =>
    rw [m.enc_unit]
    exact h.high _ _ (h.ctx g) (h.raw p)
  | @low g p =>
    exact h.low _ _ (h.ctx g) (h.raw p)
  | @left g p q =>
    exact (m.three_iff _).mp h.left _ _ _ (h.ctx g) (h.raw p) (h.raw q)
  | @right g p q =>
    exact (m.three_iff _).mp h.right _ _ _ (h.ctx g) (h.raw p) (h.raw q)
  | @join g p q r _ _ h0 h1 =>
    exact (m.four_iff _).mp h.join _ _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.raw r) h0 h1
  | @curry g p q r _ h0 =>
    rw [m.enc_imp]
    exact (m.four_iff _).mp h.curry _ _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.raw r) h0
  | @uncurry g p q r _ h0 =>
    rw [m.enc_imp] at h0
    exact (m.four_iff _).mp h.uncurry _ _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.raw r) h0
  | @classical g p =>
    rw [m.enc_deny, m.enc_deny]
    exact h.classical _ _ (h.ctx g) (h.raw p)
  | @lift g p q b _ h0 =>
    rw [m.enc_shift, m.enc_shift]
    exact (m.three_iff _).mp (h.lift b) _ _ _ (h.ctx g) (h.raw p) (h.raw q) h0
  | @adj g b p q _ h0 =>
    rw [m.enc_shift] at h0
    rw [m.enc_quant]
    exact (m.three_iff _).mp (h.adj b) _ _ _ (h.ctx g) (h.raw p) (h.raw q) h0
  | @inst g b a p d0 =>
    rw [m.enc_quant, m.enc_inst]
    exact (m.three_iff _).mp (h.inst b) _ _ _ (h.ctx g) (h.raw a) (h.raw p) (h.fit d0)
  | @counit g b p =>
    rw [m.enc_shift, m.enc_quant]
    exact (h.counit b) _ _ (h.ctx g) (h.raw p)
  | @probe g r a p =>
    rw [m.enc_imp, m.enc_inst]
    exact (m.four_iff _).mp h.probe _ _ _ _ (h.ctx g) (h.raw a) (h.raw p) (h.raw r)
  | @bound g p q a _ h0 =>
    simp only [m.enc_shift, Raw.both, enc] at h0
    exact (m.four_iff _).mp h.bound _ _ _ _ (h.ctx g) (h.raw a) (h.raw p) (h.raw q) h0
  | @apart g p =>
    simp only [m.enc_deny, m.enc_ins, m.enc_shift, Raw.both, enc]
    exact h.apart _ _ (h.ctx g) (h.raw p)
  | @diagonal g =>
    exact h.diagonal _ (h.ctx g)
  | @eqRefl g a =>
    rw [m.enc_unit, m.enc_eq]
    exact h.eqRefl _ _ (h.ctx g) (h.raw a)
  | @replace g a b p =>
    rw [Raw.both, enc, enc, m.enc_eq, m.enc_inst, m.enc_inst]
    exact (m.four_iff _).mp h.replace _ _ _ _ (h.ctx g) (h.raw a) (h.raw b) (h.raw p)
  | @disjoint g a d0 =>
    rw [m.enc_eq]
    exact h.disjoint _ _ (h.ctx g) (h.raw a) (h.fit d0)
  | @injective g p q d0 d1 =>
    rw [m.enc_eq, m.enc_eq]
    exact (m.three_iff _).mp h.injective _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.fit d0) (h.fit d1)
  | @addZ g a d0 =>
    rw [m.enc_unit, m.enc_eq]
    exact h.addZ _ _ (h.ctx g) (h.raw a) (h.fit d0)
  | @addS g p q d0 d1 =>
    rw [m.enc_unit, m.enc_eq]
    exact (m.three_iff _).mp h.addS _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.fit d0) (h.fit d1)
  | @mulZ g a d0 =>
    rw [m.enc_unit, m.enc_eq]
    exact h.mulZ _ _ (h.ctx g) (h.raw a) (h.fit d0)
  | @mulS g p q d0 d1 =>
    rw [m.enc_unit, m.enc_eq]
    exact (m.three_iff _).mp h.mulS _ _ _ (h.ctx g) (h.raw p) (h.raw q) (h.fit d0) (h.fit d1)
  | @induct g a =>
    rw [m.enc_unit, m.enc_progress]
    exact h.induct _ _ (h.ctx g) (h.raw a)

end Hstar.Observation.Completion.Cut.Frame

namespace Hstar.Power
open Observation Completion Cut

theorem open_translation {U : Type} (m : Frame U) (db : U → Prop) (h : m.Rules db)
    {p : Pred []} (d : Deriv .full p) : m.seq db m.empty m.unit (m.enc (lower p)) := by
  rw [← m.enc_unit]
  exact h.prove (lowerProof d)

end Hstar.Power
