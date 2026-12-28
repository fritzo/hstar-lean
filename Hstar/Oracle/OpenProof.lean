module

public import Hstar.Oracle.OpenBook
public import Hstar.Oracle.OpenGround
public import Hstar.Oracle.PowerArithmetic
import Hstar.Oracle.OpenSound
import Hstar.Oracle.OpenTranslate

/-! # A ground proof interpretation of full second-order arithmetic -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Ground
variable {U : Type} (m : Frame U)

/-- The only move is firing a rule on two ground terms with previously proved inputs. -/
inductive Proof : Term → Prop where
  | fire (l : Label) (x y : Term) :
      (∀ a ∈ (rule free x y l).inputs, Proof a) → Proof (rule free x y l).output

theorem closed : free.Rules Proof :=
  (rules_iff _ _).mpr fun l x y => Proof.fire l x y

theorem eval_lit (a : Atom) : eval m (free.lit a) = m.lit a := rfl
theorem eval_first : eval m free.first = m.first := rfl
theorem eval_rest : eval m free.rest = m.rest := rfl
theorem eval_id : eval m free.ident = m.ident := rfl

theorem eval_enc (p : Raw) : eval m (free.enc p) = m.enc p := by
  induction p with
  | var n =>
    rw [Frame.enc, Frame.enc]
    induction n with
    | zero => rfl
    | succ n ih => rw [Frame.proj, Frame.proj, eval_dot, ih, eval_rest]
  | lit => rfl
  | ap a b i j => rw [Frame.enc, Frame.enc, eval_node, i, j]
  | bind _ i => rw [Frame.enc, Frame.enc, eval_wrap, i]

theorem eval_quant (b : Bool) (x : Term) :
    eval m (free.quant b x) = m.quant b (eval m x) := by
  cases b <;> simp only [Frame.quant, Bool.false_eq_true, ↓reduceIte, Frame.allNat,
    Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.imp, Frame.neg, Frame.both, Frame.bot,
    Frame.shift, eval_wrap, eval_dot, eval_node, eval_lit, eval_first, eval_rest]

def Clause.map {W : Type} (f : U → W) (c : Clause U) : Clause W :=
  ⟨c.inputs.map f, f c.output⟩

theorem rule_map (l : Label) (x y : Term) :
    (rule free x y l).map (eval m) = rule m (eval m x) (eval m y) l := by
  cases l <;> simp only [rule, Clause.map, List.map_cons, List.map_nil, raw, ctx, lookup, fits,
    seq, Frame.empty, Frame.extend, Frame.collect, Frame.progress, Frame.suc, Frame.mul, Frame.add,
    Frame.row, Frame.zero, Frame.allNat, Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.unit,
    Frame.deny, Frame.imp, Frame.neg, Frame.both, Frame.bot, Frame.inst, Frame.insert,
    Frame.liftEnv, Frame.shift, eval_pair, eval_lit, eval_push, eval_dot, eval_hd, eval_tl,
    eval_wrap, eval_node, eval_first, eval_rest, eval_id, eval_quant]

theorem Proof.sound {db : U → Prop} (h : m.Rules db) {a : Term} (d : Proof a) :
    db (eval m a) := by
  induction d with
  | fire l x y _ ih =>
    have ok := (rules_iff _ _).mp h l (eval m x) (eval m y)
    rw [← rule_map] at ok
    apply ok
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ih a ha

end Hstar.Observation.Completion.Cut.Ground

namespace Hstar.Power
open Observation Completion Cut Ground

def statement (p : Pred []) :=
  Ground.seq free free.empty free.unit (free.enc (lower p))

theorem ground_translation {p : Pred []} (d : Deriv .full p) : Proof (statement p) :=
  open_translation free Proof Ground.closed d

theorem ground_sound (p : Pred []) (d : Proof (statement p)) :
    Holds (Γ := []) (fun v => nomatch v) p := by
  have h := d.sound OpenModel.frame OpenModel.model
  rw [statement, Ground.seq, ← free.enc_unit, eval_pair, eval_lit, eval_pair, Frame.empty,
    eval_pair, eval_lit, eval_pair, eval_enc, eval_enc, OpenModel.frame.enc_unit] at h
  exact open_sound p h

end Hstar.Power
