module

public import Hstar.Oracle.HornClosure
public import Hstar.Oracle.CutCompiler

/-! # A single Scott closure for arithmetic consequence -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut
open Horn Raw

inductive Fact where
  | unit
  | fits (g : Context) (b : Bool) (a : Raw)
  | seq (g : Context) (p q : Raw)

def Atom.tag : Atom → ℕ
  | .ident => 0
  | .join => 1
  | .zero => 2
  | .succ => 3
  | .add => 4
  | .mul => 5
  | .cast => 6
  | .test => 7
  | .row => 8

theorem Atom.tag_inj {a b : Atom} : a.tag = b.tag ↔ a = b := by
  cases a <;> cases b <;> simp [tag]

def Raw.code : Raw → ℕ
  | .var i => Nat.pair 0 i
  | .lit a => Nat.pair 1 a.tag
  | .ap f x => Nat.pair 2 (Nat.pair f.code x.code)
  | .bind p => Nat.pair 3 p.code

theorem Raw.code_inj (p q : Raw) : p.code = q.code ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [code, Nat.pair_eq_pair, Atom.tag_inj]

def idx : Fact → ℕ
  | .unit => Nat.pair 0 0
  | .fits g b a => Nat.pair 1 (Nat.pair (Encodable.encode (b :: g)) a.code)
  | .seq g p q => Nat.pair 2 (Nat.pair (Encodable.encode g) (Nat.pair p.code q.code))

theorem idx_inj (p q : Fact) : idx p = idx q ↔ p = q := by
  cases p <;> cases q <;> simp [idx, Nat.pair_eq_pair, Raw.code_inj,
    Encodable.encode_injective.eq_iff, and_assoc, and_left_comm, and_comm]

def rule (c : Fact) (a b : Fact) : Edge := ⟨idx a, idx b, idx c⟩

def check : Fact → Type
  | .unit => Unit
  | .fits g b a => Fits g b a
  | .seq g p q => Seq g p q

inductive Local : Fact → Fact → Fact → Prop where
  | fvar {Γ : Context} (n : ℕ) (b : Bool) : Γ[n]? = some b → Local (.fits Γ b (.var n)) .unit .unit
  | fzero {Γ : Context} : Local (.fits Γ true .zero) .unit .unit
  | fsucc {Γ : Context} {a : Raw} : Local (.fits Γ true a.succ) (.fits Γ true a) .unit
  | fadd {Γ : Context} {a b : Raw} :
      Local (.fits Γ true (a.add b)) (.fits Γ true a) (.fits Γ true b)
  | fmul {Γ : Context} {a b : Raw} :
      Local (.fits Γ true (a.mul b)) (.fits Γ true a) (.fits Γ true b)
  | fcollect {Γ : Context} (p : Raw) : Local (.fits Γ false p.collect) .unit .unit
  | frow {Γ : Context} {a : Raw} : Local (.fits Γ false (Cut.row a)) (.fits Γ true a) .unit
  | refl {Γ : Context} (p : Raw) : Local (.seq Γ p p) .unit .unit
  | trans {Γ : Context} {p q r : Raw} : Local (.seq Γ p r) (.seq Γ p q) (.seq Γ q r)
  | high {Γ : Context} (p : Raw) : Local (.seq Γ p .unit) .unit .unit
  | low {Γ : Context} (p : Raw) : Local (.seq Γ .absurd p) .unit .unit
  | left {Γ : Context} (p q : Raw) : Local (.seq Γ (p.both q) p) .unit .unit
  | right {Γ : Context} (p q : Raw) : Local (.seq Γ (p.both q) q) .unit .unit
  | join {Γ : Context} {p q r : Raw} : Local (.seq Γ p (q.both r)) (.seq Γ p q) (.seq Γ p r)
  | curry {Γ : Context} {p q r : Raw} : Local (.seq Γ p (q.imp r)) (.seq Γ (p.both q) r) .unit
  | uncurry {Γ : Context} {p q r : Raw} : Local (.seq Γ (p.both q) r) (.seq Γ p (q.imp r)) .unit
  | classical {Γ : Context} (p : Raw) : Local (.seq Γ (deny (deny p)) p) .unit .unit
  | lift {Γ : Context} {p q : Raw} (b : Bool) :
      Local (.seq (b :: Γ) p.shift q.shift) (.seq Γ p q) .unit
  | adj {Γ : Context} {b : Bool} {p q : Raw} :
      Local (.seq Γ p (quant b q)) (.seq (b :: Γ) p.shift q) .unit
  | inst {Γ : Context} {b : Bool} {a : Raw} (p : Raw) :
      Local (.seq Γ (quant b p) (p.inst a)) (.fits Γ b a) .unit
  | counit {Γ : Context} {b : Bool} (p : Raw) :
      Local (.seq (b :: Γ) (quant b p).shift p) .unit .unit
  | probe {Γ : Context} {r : Raw} (a p : Raw) :
      Local (.seq Γ (p.bind.ap a) ((p.inst r).imp (r.ap a))) .unit .unit
  | bound {Γ : Context} {p q : Raw} (a : Raw) :
      Local (.seq Γ q (p.bind.ap a)) (.seq (false :: Γ) (q.shift.both p) ((var 0).ap a.shift)) .unit
  | apart {Γ : Context} (p : Raw) :
      Local (.seq (true :: true :: Γ) ((deny p).shift.both (ins p)) (diff (var 1) (var 0))) .unit .unit
  | diagonal {Γ : Context} : Local (.seq (true :: Γ) (diff (var 0) (var 0)) .absurd) .unit .unit
  | eqRefl {Γ : Context} (a : Raw) : Local (.seq Γ .unit (a.eq a)) .unit .unit
  | replace {Γ : Context} (a b p : Raw) :
      Local (.seq Γ ((a.eq b).both (p.inst b)) (p.inst a)) .unit .unit
  | disjoint {Γ : Context} {a : Raw} :
      Local (.seq Γ (a.succ.eq .zero) .absurd) (.fits Γ true a) .unit
  | injective {Γ : Context} {p q : Raw} :
      Local (.seq Γ (p.succ.eq q.succ) (p.eq q)) (.fits Γ true p) (.fits Γ true q)
  | addZ {Γ : Context} {a : Raw} : Local (.seq Γ .unit ((a.add .zero).eq a)) (.fits Γ true a) .unit
  | addS {Γ : Context} {p q : Raw} :
      Local (.seq Γ .unit ((p.add q.succ).eq (p.add q).succ)) (.fits Γ true p) (.fits Γ true q)
  | mulZ {Γ : Context} {a : Raw} :
      Local (.seq Γ .unit ((a.mul .zero).eq .zero)) (.fits Γ true a) .unit
  | mulS {Γ : Context} {p q : Raw} :
      Local (.seq Γ .unit ((p.mul q.succ).eq ((p.mul q).add p))) (.fits Γ true p) (.fits Γ true q)
  | induct {Γ : Context} (a : Raw) : Local (.seq Γ .unit (progress a)) .unit .unit

def edges (e : Edge) := ∃ c a b, Local c a b ∧ e = rule c a b

abbrev Derives (c : Fact) := Horn.Proof edges (idx .unit) (idx c)

def applyLocal {c a b : Fact} (h : Local c a b) (i : Derives a) (j : Derives b) :
    Derives c := .fire (rule c a b) ⟨c,a,b,h,rfl⟩ i j

def Fits.forward {Γ : Context} {b : Bool} {p : Raw} (d : Fits Γ b p) : Derives (.fits Γ b p) :=
  match d with
  | .var n b h => applyLocal (.fvar n b h) .start .start
  | .zero => applyLocal (.fzero) .start .start
  | .succ i => applyLocal (.fsucc) (Fits.forward i) .start
  | .add i j => applyLocal (.fadd) (Fits.forward i) (Fits.forward j)
  | .mul i j => applyLocal (.fmul) (Fits.forward i) (Fits.forward j)
  | .collect p => applyLocal (.fcollect p) .start .start
  | .row i => applyLocal (.frow) (Fits.forward i) .start

def Seq.forward {Γ : Context} {p q : Raw} (d : Seq Γ p q) : Derives (.seq Γ p q) :=
  match d with
  | .refl p => applyLocal (.refl p) .start .start
  | .trans i j => applyLocal (.trans) (Seq.forward i) (Seq.forward j)
  | .high p => applyLocal (.high p) .start .start
  | .low p => applyLocal (.low p) .start .start
  | .left p q => applyLocal (.left p q) .start .start
  | .right p q => applyLocal (.right p q) .start .start
  | .join i j => applyLocal (.join) (Seq.forward i) (Seq.forward j)
  | .curry i => applyLocal (.curry) (Seq.forward i) .start
  | .uncurry i => applyLocal (.uncurry) (Seq.forward i) .start
  | .classical p => applyLocal (.classical p) .start .start
  | .lift b i => applyLocal (.lift b) (Seq.forward i) .start
  | .adj i => applyLocal (.adj) (Seq.forward i) .start
  | .inst p i => applyLocal (.inst p) (Fits.forward i) .start
  | .counit p => applyLocal (.counit p) .start .start
  | .probe a p => applyLocal (.probe a p) .start .start
  | .bound a i => applyLocal (.bound a) (Seq.forward i) .start
  | .apart p => applyLocal (.apart p) .start .start
  | .diagonal => applyLocal (.diagonal) .start .start
  | .eqRefl a => applyLocal (.eqRefl a) .start .start
  | .replace a b p => applyLocal (.replace a b p) .start .start
  | .disjoint i => applyLocal (.disjoint) (Fits.forward i) .start
  | .injective i j => applyLocal (.injective) (Fits.forward i) (Fits.forward j)
  | .addZ i => applyLocal (.addZ) (Fits.forward i) .start
  | .addS i j => applyLocal (.addS) (Fits.forward i) (Fits.forward j)
  | .mulZ i => applyLocal (.mulZ) (Fits.forward i) .start
  | .mulS i j => applyLocal (.mulS) (Fits.forward i) (Fits.forward j)
  | .induct a => applyLocal (.induct a) .start .start

theorem Local.admissible {c a b : Fact} (h : Local c a b) (i : check a) (j : check b) :
    Nonempty (check c) := by
  cases h with
  | fvar n b h => exact ⟨Fits.var n b h⟩
  | fzero => exact ⟨Fits.zero⟩
  | fsucc => exact ⟨Fits.succ i⟩
  | fadd => exact ⟨Fits.add i j⟩
  | fmul => exact ⟨Fits.mul i j⟩
  | fcollect p => exact ⟨Fits.collect p⟩
  | frow => exact ⟨Fits.row i⟩
  | refl p => exact ⟨Seq.refl p⟩
  | trans => exact ⟨Seq.trans i j⟩
  | high p => exact ⟨Seq.high p⟩
  | low p => exact ⟨Seq.low p⟩
  | left p q => exact ⟨Seq.left p q⟩
  | right p q => exact ⟨Seq.right p q⟩
  | join => exact ⟨Seq.join i j⟩
  | curry => exact ⟨Seq.curry i⟩
  | uncurry => exact ⟨Seq.uncurry i⟩
  | classical p => exact ⟨Seq.classical p⟩
  | lift b => exact ⟨Seq.lift b i⟩
  | adj => exact ⟨Seq.adj i⟩
  | inst p => exact ⟨Seq.inst p i⟩
  | counit p => exact ⟨Seq.counit p⟩
  | probe a p => exact ⟨Seq.probe a p⟩
  | bound a => exact ⟨Seq.bound a i⟩
  | apart p => exact ⟨Seq.apart p⟩
  | diagonal => exact ⟨Seq.diagonal⟩
  | eqRefl a => exact ⟨Seq.eqRefl a⟩
  | replace a b p => exact ⟨Seq.replace a b p⟩
  | disjoint => exact ⟨Seq.disjoint i⟩
  | injective => exact ⟨Seq.injective i j⟩
  | addZ => exact ⟨Seq.addZ i⟩
  | addS => exact ⟨Seq.addS i j⟩
  | mulZ => exact ⟨Seq.mulZ i⟩
  | mulS => exact ⟨Seq.mulS i j⟩
  | induct a => exact ⟨Seq.induct a⟩

def valid (n : ℕ) := ∃ s : Fact, idx s = n ∧ Nonempty (check s)

theorem valid_idx (s : Fact) : valid (idx s) ↔ Nonempty (check s) := by
  simp [valid, idx_inj]

theorem valid_closed : Horn.Closed edges valid := by
  rintro _ ⟨c,a,b,h,rfl⟩
  change valid (idx a) → valid (idx b) → valid (idx c)
  rw [valid_idx, valid_idx, valid_idx]
  exact fun ⟨i⟩ ⟨j⟩ => h.admissible i j

theorem arithmetic_iff (s : Fact) :
    Horn.row (idx s) ≤ hull edges (idx .unit) ↔ Nonempty (check s) := by
  constructor
  · intro h
    have hu : valid (idx .unit) := (valid_idx _).mpr ⟨()⟩
    exact (valid_idx _).mp (row_le_table.mp (h.trans ((hull_le_iff _ valid_closed).mpr hu)))
  rintro ⟨d⟩
  apply hull_iff.mpr
  cases s with
  | unit => exact ⟨.start⟩
  | fits _ _ _ => exact ⟨Fits.forward d⟩
  | seq _ _ _ => exact ⟨Seq.forward d⟩

end Hstar.Observation.Completion.Cut

namespace Hstar.Power
open Observation Completion Cut

def hornProof {p : Pred []} (d : Deriv .full p) :
    Derives (.seq [] .unit (lower p)) := Seq.forward (lowerProof d)

theorem hornProof_sound (p : Pred [])
    (h : Horn.row (idx (.seq [] .unit (lower p))) ≤ Horn.hull edges (idx .unit)) :
    Holds (Γ := []) (fun v => nomatch v) p := by
  obtain ⟨d⟩ := (arithmetic_iff _).mp h
  let ρ : Store := fun _ => embed (⊥ : Behavior)
  exact (lower_sentence p ρ).mp (Seq.sound d ρ (by intro i b hi; simp at hi)
    ((Raw.imp_iff _ _ _).mpr id))

end Hstar.Power
