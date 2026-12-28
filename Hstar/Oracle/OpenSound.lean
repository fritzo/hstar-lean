module

public import Hstar.Oracle.OpenModel
public import Hstar.Oracle.OpenRules
import Hstar.Oracle.OpenTranslate

/-! # An exact model of the unary Horn theory in the completion -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut.OpenModel
open Frame

theorem lit_inj {a b : Atom} : frame.lit a = frame.lit b ↔ a = b :=
  ⟨fun h => Raw.lit.inj (enc_injective (a₁ := .lit a) (a₂ := .lit b) h),
    fun h => congrArg frame.lit h⟩

theorem bit_inj {a b : Bool} : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> simp [bit]

theorem ctx_injective : Function.Injective frame.context := by
  intro g
  induction g with
  | nil =>
    rintro (_ | ⟨b,g⟩) h
    · rfl
    cases b <;> simp only [context, empty, extend, bit, Bool.false_eq_true,
      ↓reduceIte, show frame.pair = pair from rfl, pair_eq, lit_inj] at h <;> cases h.1
  | cons b g ih =>
    rintro (_ | ⟨c,w⟩) h
    · cases b <;> simp only [context, empty, extend, bit, Bool.false_eq_true,
        ↓reduceIte, show frame.pair = pair from rfl, pair_eq, lit_inj] at h <;> cases h.1
    simp only [context, extend, show frame.pair = pair from rfl, pair_eq, lit_inj, bit_inj] at h
    exact congrArg₂ List.cons h.1 (ih h.2)

def payload : Atom → Completion → Prop
  | .ident, v => ∃ p, frame.enc p = v
  | .join, v => ∃ g, frame.context g = v
  | .zero, v => ∃ b g n, (g : Context)[n]? = some b ∧
      pair (frame.lit (bit b)) (pair (frame.context g) (frame.proj n)) = v
  | .succ, v => ∃ b g p, Nonempty (Fits g b p) ∧
      pair (frame.lit (bit b)) (pair (frame.context g) (frame.enc p)) = v
  | .add, v => ∃ g p q, Nonempty (Seq g p q) ∧
      pair (frame.context g) (pair (frame.enc p) (frame.enc q)) = v
  | _, _ => False

def db (x : Completion) := ∃ a y, pair (frame.lit a) y = x ∧ payload a y

theorem decode (a : Atom) (y : Completion) : db (frame.pair (frame.lit a) y) ↔ payload a y := by
  simp [db, show frame.pair = pair from rfl, pair_eq, lit_inj]

theorem raw_iff (x : Completion) : frame.raw db x ↔ ∃ p, frame.enc p = x := decode _ _
theorem ctx_iff (x : Completion) : frame.ctx db x ↔ ∃ g, frame.context g = x := decode _ _

theorem lookup_iff (b : Bool) (x y : Completion) : frame.lookup db b x y ↔
    ∃ g n, (g : Context)[n]? = some b ∧ frame.context g = x ∧ frame.proj n = y := by
  rw [lookup, decode, payload]
  simp [show frame.pair = pair from rfl, pair_eq, lit_inj, bit_inj, and_assoc,
    and_comm]

theorem fits_iff (b : Bool) (g : Context) (p : Raw) :
    frame.fits db b (frame.context g) (frame.enc p) ↔ Nonempty (Fits g b p) := by
  rw [fits, decode, payload]
  simp [show frame.pair = pair from rfl, pair_eq, lit_inj, bit_inj, ctx_injective.eq_iff,
    enc_injective.eq_iff, and_assoc, and_comm]

theorem seq_iff (g : Context) (p q : Raw) :
    frame.seq db (frame.context g) (frame.enc p) (frame.enc q) ↔ Nonempty (Seq g p q) := by
  rw [seq, decode, payload]
  simp [show frame.pair = pair from rfl, pair_eq, ctx_injective.eq_iff, enc_injective.eq_iff,
    and_assoc, and_comm]

theorem model : frame.Rules db := by
  constructor
  case first => exact (raw_iff _).mpr ⟨.var 0,rfl⟩
  case shift =>
    intro x h
    obtain ⟨p,rfl⟩ := (raw_iff _).mp h
    exact (raw_iff _).mpr ⟨p.shift,frame.enc_shift p⟩
  case lit => exact fun a => (raw_iff _).mpr ⟨.lit a,rfl⟩
  case node =>
    intro x y hx hy
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hx
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hy
    exact (raw_iff _).mpr ⟨.ap p q,rfl⟩
  case wrap =>
    intro x hx
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hx
    exact (raw_iff _).mpr ⟨.bind p,rfl⟩
  case empty => exact (ctx_iff _).mpr ⟨[],rfl⟩
  case extend =>
    intro b x hx
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hx
    exact (ctx_iff _).mpr ⟨b :: g,rfl⟩
  case head =>
    intro b x hx
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hx
    exact (lookup_iff _ _ _).mpr ⟨b :: g,0,rfl,rfl,rfl⟩
  case tail =>
    intro b c x y h
    obtain ⟨g,n,hn,rfl,rfl⟩ := (lookup_iff _ _ _).mp h
    exact (lookup_iff _ _ _).mpr ⟨c :: g,n + 1,hn,rfl,rfl⟩
  case var =>
    intro b x y h
    obtain ⟨g,n,hn,rfl,rfl⟩ := (lookup_iff _ _ _).mp h
    exact (fits_iff b g (.var n)).mpr ⟨.var n b hn⟩
  case zero =>
    intro xg hg
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    exact (fits_iff true g .zero).mpr ⟨.zero⟩
  case succ =>
    intro xg xa hg ha e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    exact (fits_iff true g a.succ).mpr ⟨.succ d0⟩
  case add =>
    rw [frame.three_iff]
    intro xg xa xb hg ha hb e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨b,rfl⟩ := (raw_iff _).mp hb
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    obtain ⟨d1⟩ := (fits_iff true g b).mp e1
    exact (fits_iff true g (a.add b)).mpr ⟨.add d0 d1⟩
  case mul =>
    rw [frame.three_iff]
    intro xg xa xb hg ha hb e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨b,rfl⟩ := (raw_iff _).mp hb
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    obtain ⟨d1⟩ := (fits_iff true g b).mp e1
    exact (fits_iff true g (a.mul b)).mpr ⟨.mul d0 d1⟩
  case collect =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (fits_iff false g p.collect).mpr ⟨.collect p⟩
    rw [frame.enc_collect] at ok
    exact ok
  case row =>
    intro xg xa hg ha e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    exact (fits_iff false g (Cut.row a)).mpr ⟨.row d0⟩
  case refl =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    exact (seq_iff g p p).mpr ⟨.refl p⟩
  case trans =>
    rw [frame.four_iff]
    intro xg xp xq xr hg hp hq hr e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨r,rfl⟩ := (raw_iff _).mp hr
    obtain ⟨d0⟩ := (seq_iff g p q).mp e0
    obtain ⟨d1⟩ := (seq_iff g q r).mp e1
    exact (seq_iff g p r).mpr ⟨.trans d0 d1⟩
  case high =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (seq_iff g p .unit).mpr ⟨.high p⟩
    rw [frame.enc_unit] at ok
    exact ok
  case low =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    exact (seq_iff g .absurd p).mpr ⟨.low p⟩
  case left =>
    rw [frame.three_iff]
    intro xg xp xq hg hp hq
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    exact (seq_iff g (p.both q) p).mpr ⟨.left p q⟩
  case right =>
    rw [frame.three_iff]
    intro xg xp xq hg hp hq
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    exact (seq_iff g (p.both q) q).mpr ⟨.right p q⟩
  case join =>
    rw [frame.four_iff]
    intro xg xp xq xr hg hp hq hr e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨r,rfl⟩ := (raw_iff _).mp hr
    obtain ⟨d0⟩ := (seq_iff g p q).mp e0
    obtain ⟨d1⟩ := (seq_iff g p r).mp e1
    exact (seq_iff g p (q.both r)).mpr ⟨.join d0 d1⟩
  case curry =>
    rw [frame.four_iff]
    intro xg xp xq xr hg hp hq hr e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨r,rfl⟩ := (raw_iff _).mp hr
    obtain ⟨d0⟩ := (seq_iff g (p.both q) r).mp e0
    have ok := (seq_iff g p (q.imp r)).mpr ⟨.curry d0⟩
    rw [frame.enc_imp] at ok
    exact ok
  case uncurry =>
    rw [frame.four_iff]
    intro xg xp xq xr hg hp hq hr e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨r,rfl⟩ := (raw_iff _).mp hr
    have inv0 := (seq_iff g p (q.imp r)).mp
    rw [frame.enc_imp] at inv0
    obtain ⟨d0⟩ := inv0 e0
    exact (seq_iff g (p.both q) r).mpr ⟨.uncurry d0⟩
  case classical =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (seq_iff g (Cut.deny (Cut.deny p)) p).mpr ⟨.classical p⟩
    rw [frame.enc_deny, frame.enc_deny] at ok
    exact ok
  case lift =>
    intro b
    rw [frame.three_iff]
    intro xg xp xq hg hp hq e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨d0⟩ := (seq_iff g p q).mp e0
    have ok := (seq_iff (b :: g) p.shift q.shift).mpr ⟨.lift b d0⟩
    rw [frame.enc_shift, frame.enc_shift] at ok
    exact ok
  case adj =>
    intro b
    rw [frame.three_iff]
    intro xg xp xq hg hp hq e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    have inv0 := (seq_iff (b :: g) p.shift q).mp
    rw [frame.enc_shift] at inv0
    obtain ⟨d0⟩ := inv0 e0
    have ok := (seq_iff g p (Raw.quant b q)).mpr ⟨.adj d0⟩
    rw [frame.enc_quant] at ok
    exact ok
  case inst =>
    intro b
    rw [frame.three_iff]
    intro xg xa xp hg ha hp e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨d0⟩ := (fits_iff b g a).mp e0
    have ok := (seq_iff g (Raw.quant b p) (p.inst a)).mpr ⟨.inst p d0⟩
    rw [frame.enc_quant, frame.enc_inst] at ok
    exact ok
  case counit =>
    intro b xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (seq_iff (b :: g) (Raw.quant b p).shift p).mpr ⟨.counit p⟩
    rw [frame.enc_shift, frame.enc_quant] at ok
    exact ok
  case probe =>
    rw [frame.four_iff]
    intro xg xa xp xr hg ha hp hr
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨r,rfl⟩ := (raw_iff _).mp hr
    have ok := (seq_iff g (p.bind.ap a) ((p.inst r).imp (r.ap a))).mpr ⟨.probe a p⟩
    rw [frame.enc_imp, frame.enc_inst] at ok
    exact ok
  case bound =>
    rw [frame.four_iff]
    intro xg xa xp xq hg ha hp hq e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    have inv0 := (seq_iff (false :: g) (q.shift.both p) ((Raw.var 0).ap a.shift)).mp
    simp only [Raw.both, enc, frame.enc_shift] at inv0
    obtain ⟨d0⟩ := inv0 e0
    exact (seq_iff g q (p.bind.ap a)).mpr ⟨.bound a d0⟩
  case apart =>
    intro xg xp hg hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (seq_iff (true :: true :: g) ((Cut.deny p).shift.both (ins p))
      (diff (.var 1) (.var 0))).mpr ⟨.apart p⟩
    rw [Raw.both, enc, enc, frame.enc_shift, frame.enc_deny, frame.enc_ins] at ok
    exact ok
  case diagonal =>
    intro xg hg
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    exact (seq_iff (true :: g) (diff (.var 0) (.var 0)) .absurd).mpr ⟨.diagonal⟩
  case eqRefl =>
    intro xg xa hg ha
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    have ok := (seq_iff g .unit (a.eq a)).mpr ⟨.eqRefl a⟩
    rw [frame.enc_unit, frame.enc_eq] at ok
    exact ok
  case replace =>
    rw [frame.four_iff]
    intro xg xa xb xp hg ha hb hp
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨b,rfl⟩ := (raw_iff _).mp hb
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    have ok := (seq_iff g ((a.eq b).both (p.inst b)) (p.inst a)).mpr ⟨.replace a b p⟩
    rw [Raw.both, enc, enc, frame.enc_eq, frame.enc_inst, frame.enc_inst] at ok
    exact ok
  case disjoint =>
    intro xg xa hg ha e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    have ok := (seq_iff g (a.succ.eq .zero) .absurd).mpr ⟨.disjoint d0⟩
    rw [frame.enc_eq] at ok
    exact ok
  case injective =>
    rw [frame.three_iff]
    intro xg xp xq hg hp hq e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨d0⟩ := (fits_iff true g p).mp e0
    obtain ⟨d1⟩ := (fits_iff true g q).mp e1
    have ok := (seq_iff g (p.succ.eq q.succ) (p.eq q)).mpr ⟨.injective d0 d1⟩
    rw [frame.enc_eq, frame.enc_eq] at ok
    exact ok
  case addZ =>
    intro xg xa hg ha e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    have ok := (seq_iff g .unit ((a.add .zero).eq a)).mpr ⟨.addZ d0⟩
    rw [frame.enc_unit, frame.enc_eq] at ok
    exact ok
  case addS =>
    rw [frame.three_iff]
    intro xg xp xq hg hp hq e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨d0⟩ := (fits_iff true g p).mp e0
    obtain ⟨d1⟩ := (fits_iff true g q).mp e1
    have ok := (seq_iff g .unit ((p.add q.succ).eq (p.add q).succ)).mpr ⟨.addS d0 d1⟩
    rw [frame.enc_unit, frame.enc_eq] at ok
    exact ok
  case mulZ =>
    intro xg xa hg ha e0
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    obtain ⟨d0⟩ := (fits_iff true g a).mp e0
    have ok := (seq_iff g .unit ((a.mul .zero).eq .zero)).mpr ⟨.mulZ d0⟩
    rw [frame.enc_unit, frame.enc_eq] at ok
    exact ok
  case mulS =>
    rw [frame.three_iff]
    intro xg xp xq hg hp hq e0 e1
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨p,rfl⟩ := (raw_iff _).mp hp
    obtain ⟨q,rfl⟩ := (raw_iff _).mp hq
    obtain ⟨d0⟩ := (fits_iff true g p).mp e0
    obtain ⟨d1⟩ := (fits_iff true g q).mp e1
    have ok := (seq_iff g .unit ((p.mul q.succ).eq ((p.mul q).add p))).mpr ⟨.mulS d0 d1⟩
    rw [frame.enc_unit, frame.enc_eq] at ok
    exact ok
  case induct =>
    intro xg xa hg ha
    obtain ⟨g,rfl⟩ := (ctx_iff _).mp hg
    obtain ⟨a,rfl⟩ := (raw_iff _).mp ha
    have ok := (seq_iff g .unit (Cut.progress a)).mpr ⟨.induct a⟩
    rw [frame.enc_unit, frame.enc_progress] at ok
    exact ok

end Hstar.Observation.Completion.Cut.OpenModel

namespace Hstar.Power
open Observation Completion Cut Cut.OpenModel

theorem open_sound (p : Pred []) (h : frame.seq db frame.empty frame.unit (frame.enc (lower p))) :
    Holds (Γ := []) (fun v => nomatch v) p := by
  rw [← frame.enc_unit] at h
  obtain ⟨d⟩ := (seq_iff [] _ _).mp h
  let ρ : Store := fun _ => embed (⊥ : Behavior)
  exact (lower_sentence p ρ).mp (Seq.sound d ρ (by intro i b hi; simp at hi)
    ((Raw.imp_iff _ _ _).mpr id))

end Hstar.Power
